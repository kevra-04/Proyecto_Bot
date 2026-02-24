import os
import time
import csv
import math
import json
from dataclasses import dataclass, field
from datetime import datetime, timedelta, timezone
from zoneinfo import ZoneInfo
from typing import Dict, Optional, Tuple, Any, List

import requests

try:
    from dotenv import load_dotenv
    load_dotenv()
except Exception:
    pass

import ccxt

NY_TZ = ZoneInfo("America/New_York")
UTC = timezone.utc


# =========================
# CONFIG
# =========================
@dataclass
class Config:
    # Exchange
    exchange_id: str = "binance"
    default_type: str = "future"  # Binance USDT-M futures

    # Symbols
    symbols: List[str] = field(default_factory=lambda: [
        "BTC/USDT", "DOGE/USDT", "ETH/USDT", "XRP/USDT", "BNB/USDT", "ADA/USDT", "SOL/USDT"
    ])

    # Timeframes
    tf_range: str = "4h"   # daily range candle
    tf_signal: str = "5m"  # execution logic candle
    tf_trend: str = "1h"   # trend filter

    # Session NY
    session_start_h: int = 3
    session_end_h: int = 23

    # Strategy
    min_rr: float = 2.0        # TP2 at 2R
    partial_rr: float = 1.0    # TP1 at 1R
    require_reentry_close_inside: bool = True

    # Grading / filters
    send_grades: Tuple[str, ...] = ("A", "B")
    trend_filter_on: bool = True

    # Risk / targets
    leverage: int = 5
    risk_usdt_per_trade: float = 5.50
    target_usdt_per_trade: float = 16.50

    # Loop timing
    scan_every_sec: int = 15
    telegram_poll_sec: int = 1

    # Terminal output
    verbose_terminal: bool = True
    heartbeat_every_scans: int = 1

    # Telegram
    telegram_token: str = os.getenv("TELEGRAM_BOT_TOKEN", "")
    telegram_chat_id: str = os.getenv("TELEGRAM_CHAT_ID", "")
    telegram_name: str = "Trading Bot Kevin Rivera"

    # Logging
    trades_csv_path: str = "trades_live.csv"

    # Inamovibles de tu lógica actual
    global_signal_gap_sec: int = 3600  # 1 hora global


# =========================
# TELEGRAM (RAW BOT API)
# =========================
class TelegramClient:
    def __init__(self, token: str, chat_id: str):
        self.token = token
        self.chat_id = chat_id
        self.base = f"https://api.telegram.org/bot{token}"
        self.offset = 0

    def _post(self, method: str, data: dict = None, files=None, timeout: int = 20):
        url = f"{self.base}/{method}"
        r = requests.post(url, data=data, files=files, timeout=timeout)
        r.raise_for_status()
        return r.json()

    def send_message(self, text: str, reply_markup: dict = None) -> Optional[int]:
        data = {
            "chat_id": self.chat_id,
            "text": text,
            "parse_mode": "HTML",
            "disable_web_page_preview": True
        }
        if reply_markup:
            data["reply_markup"] = json.dumps(reply_markup)
        resp = self._post("sendMessage", data=data)
        if resp.get("ok"):
            return resp["result"]["message_id"]
        return None

    def edit_reply_markup(self, message_id: int, reply_markup: dict):
        data = {"chat_id": self.chat_id, "message_id": message_id, "reply_markup": json.dumps(reply_markup)}
        self._post("editMessageReplyMarkup", data=data)

    def answer_callback(self, callback_query_id: str, text: str = ""):
        data = {"callback_query_id": callback_query_id}
        if text:
            data["text"] = text
        self._post("answerCallbackQuery", data=data)

    def send_document(self, file_path: str, caption: str = ""):
        with open(file_path, "rb") as f:
            files = {"document": f}
            data = {"chat_id": self.chat_id, "caption": caption}
            self._post("sendDocument", data=data, files=files)

    def get_updates(self) -> list:
        data = {"timeout": 0, "offset": self.offset}
        resp = self._post("getUpdates", data=data, timeout=25)
        if not resp.get("ok"):
            return []
        updates = resp["result"]
        if updates:
            self.offset = updates[-1]["update_id"] + 1
        return updates


# =========================
# BOT
# =========================
class TradingBotKevinRivera:
    def __init__(self, cfg: Config):
        self.cfg = cfg

        if not cfg.telegram_token or not cfg.telegram_chat_id:
            raise RuntimeError("Faltan TELEGRAM_BOT_TOKEN o TELEGRAM_CHAT_ID en .env")

        self.tg = TelegramClient(cfg.telegram_token, cfg.telegram_chat_id)

        # Exchange
        api_key = os.getenv("BINANCE_API_KEY", "")
        api_secret = os.getenv("BINANCE_API_SECRET", "")

        klass = getattr(ccxt, cfg.exchange_id)
        self.ex = klass({
            "apiKey": api_key,
            "secret": api_secret,
            "enableRateLimit": True,
            "options": {"defaultType": cfg.default_type},
        })

        # State per symbol
        self.state: Dict[str, dict] = {}
        for s in cfg.symbols:
            self.state[s] = {
                "range_date": None,
                "range_high": None,
                "range_low": None,
                "range_open_ms": None,
                "phase": "WAIT_BREAK",
                "broken_side": None,
                "sweep_extreme": None,
                "rsi_extreme": None,
            }

        # Trade tracking
        # trade_id -> info
        self.trade_map: Dict[str, dict] = {}

        # Daily counters
        self.day_key = self.ny_date_str(self.now_ny())
        self.daily_symbol_count: Dict[str, int] = {s: 0 for s in cfg.symbols}

        # Global gap
        self.last_global_signal_ts = 0.0

        # CSV init
        self._ensure_csv()

        self.last_scan_ts = 0.0
        self.scan_count = 0

    # -------- Time helpers --------
    def now_ny(self) -> datetime:
        return datetime.now(tz=NY_TZ)

    def in_session(self, ny_dt: datetime) -> bool:
        start = ny_dt.replace(hour=self.cfg.session_start_h, minute=0, second=0, microsecond=0)
        end = ny_dt.replace(hour=self.cfg.session_end_h, minute=0, second=0, microsecond=0)
        return start <= ny_dt <= end

    def ny_date_str(self, ny_dt: datetime) -> str:
        return ny_dt.date().isoformat()

    def _roll_day_if_needed(self):
        cur = self.ny_date_str(self.now_ny())
        if cur != self.day_key:
            self.day_key = cur
            self.daily_symbol_count = {s: 0 for s in self.cfg.symbols}

    def range_open_utc_ms_for_today(self, ny_dt: datetime) -> int:
        d = ny_dt.date()
        open_ny = datetime(d.year, d.month, d.day, self.cfg.session_start_h, 0, 0, tzinfo=NY_TZ)
        open_utc = open_ny.astimezone(UTC)
        return int(open_utc.timestamp() * 1000)

    # -------- Indicators --------
    def ema(self, values: List[float], period: int) -> float:
        if len(values) < period:
            return float("nan")
        k = 2 / (period + 1)
        ema_val = values[0]
        for v in values[1:]:
            ema_val = v * k + ema_val * (1 - k)
        return ema_val

    def rsi(self, closes: List[float], period: int = 14) -> float:
        if len(closes) < period + 1:
            return float("nan")
        gains = 0.0
        losses = 0.0
        for i in range(-period, 0):
            diff = closes[i] - closes[i - 1]
            if diff >= 0:
                gains += diff
            else:
                losses -= diff
        if losses == 0:
            return 100.0
        rs = gains / losses
        return 100 - (100 / (1 + rs))

    # -------- CSV logging --------
    def _ensure_csv(self):
        if not os.path.exists(self.cfg.trades_csv_path):
            with open(self.cfg.trades_csv_path, "w", newline="", encoding="utf-8") as f:
                w = csv.writer(f)
                w.writerow([
                    "ts_signal_utc", "trade_id", "symbol", "side", "grade",
                    "range_date_ny", "range_high", "range_low",
                    "entry", "sl", "tp1", "tp2", "be",
                    "outcome", "points", "ts_outcome_utc"
                ])

    def log_trade(self, row: dict):
        with open(self.cfg.trades_csv_path, "a", newline="", encoding="utf-8") as f:
            w = csv.writer(f)
            w.writerow([
                row.get("ts_signal_utc", ""),
                row.get("trade_id", ""),
                row.get("symbol", ""),
                row.get("side", ""),
                row.get("grade", ""),
                row.get("range_date_ny", ""),
                row.get("range_high", ""),
                row.get("range_low", ""),
                row.get("entry", ""),
                row.get("sl", ""),
                row.get("tp1", ""),
                row.get("tp2", ""),
                row.get("be", ""),
                row.get("outcome", ""),
                row.get("points", ""),
                row.get("ts_outcome_utc", ""),
            ])

    # -------- Points mapping (INAMOVIBLE) --------
    def _calc_points(self, outcome: str) -> float:
        o = (outcome or "").strip().upper()
        if o == "TP2":
            return 2.0
        if o == "TP1":
            return 1.0
        if o == "BE":
            return 0.0
        if o == "SL":
            return -1.0
        return 0.0

    # -------- Stats from CSV --------
    def _stats_from_csv(self) -> dict:
        path = self.cfg.trades_csv_path
        if not os.path.exists(path):
            return {
                "closed": 0, "tp1": 0, "tp2": 0, "be": 0, "sl": 0,
                "winrate": 0.0, "avg_points": 0.0, "pf": 0.0
            }

        latest: Dict[str, dict] = {}
        with open(path, "r", encoding="utf-8", errors="replace", newline="") as f:
            r = csv.DictReader(f)
            for row in r:
                tid = (row.get("trade_id") or "").strip()
                if not tid:
                    continue
                latest[tid] = row

        tp1 = tp2 = be = sl = 0
        pts_pos = 0.0
        pts_neg = 0.0
        pts_sum = 0.0
        closed = 0

        for tid, row in latest.items():
            outcome = (row.get("outcome") or "").strip().upper()
            if outcome not in {"TP1", "TP2", "BE", "SL"}:
                continue

            closed += 1
            if outcome == "TP2":
                tp2 += 1
            elif outcome == "TP1":
                tp1 += 1
            elif outcome == "BE":
                be += 1
            elif outcome == "SL":
                sl += 1

            pts = float(self._calc_points(outcome))
            pts_sum += pts
            if pts > 0:
                pts_pos += pts
            elif pts < 0:
                pts_neg += abs(pts)

        winrate = round(((tp1 + tp2) / closed) * 100.0, 2) if closed > 0 else 0.0
        avg_points = round(pts_sum / closed, 4) if closed > 0 else 0.0
        pf = round(pts_pos / pts_neg, 4) if pts_neg > 0 else (9999.0 if pts_pos > 0 else 0.0)

        return {
            "closed": closed,
            "tp1": tp1,
            "tp2": tp2,
            "be": be,
            "sl": sl,
            "winrate": winrate,
            "avg_points": avg_points,
            "pf": pf,
        }

    # -------- Range (CRITICAL FIX) --------
    def ensure_daily_range(self, sym: str) -> bool:
        st = self.state[sym]
        ny_now = self.now_ny()
        today = self.ny_date_str(ny_now)
        desired_open_ms = self.range_open_utc_ms_for_today(ny_now)

        if st["range_date"] == today and st["range_open_ms"] == desired_open_ms and st["range_high"] and st["range_low"]:
            return True

        since = desired_open_ms - int(timedelta(days=3).total_seconds() * 1000)
        ohlcv = self.ex.fetch_ohlcv(sym, timeframe=self.cfg.tf_range, since=since, limit=200)

        target = None
        for c in ohlcv:
            ts = c[0]
            if ts == desired_open_ms:
                target = c
                break

        if not target:
            st["range_date"] = today
            st["range_high"] = None
            st["range_low"] = None
            st["range_open_ms"] = desired_open_ms
            return False

        ts, o, h, l, close, vol = target
        st["range_date"] = today
        st["range_high"] = float(h)
        st["range_low"] = float(l)
        st["range_open_ms"] = ts

        st["phase"] = "WAIT_BREAK"
        st["broken_side"] = None
        st["sweep_extreme"] = None
        st["rsi_extreme"] = None
        return True

    # -------- Trend filter (1H) --------
    def trend_1h(self, sym: str) -> str:
        ohlcv = self.ex.fetch_ohlcv(sym, timeframe=self.cfg.tf_trend, limit=120)
        closes = [x[4] for x in ohlcv]
        ema20 = self.ema(closes[-60:], 20)
        last = closes[-1]
        if math.isnan(ema20):
            return "NEUTRAL"
        return "UP" if last > ema20 else "DOWN"

    # -------- Signal logic --------
    def fetch_5m(self, sym: str, limit: int = 200):
        return self.ex.fetch_ohlcv(sym, timeframe=self.cfg.tf_signal, limit=limit)

    def grade_trade(self, sym: str, side: str, trend: str) -> str:
        if not self.cfg.trend_filter_on:
            return "B"
        if side == "LONG":
            if trend == "UP":
                return "A"
            if trend == "NEUTRAL":
                return "B"
            return "C"
        else:
            if trend == "DOWN":
                return "A"
            if trend == "NEUTRAL":
                return "B"
            return "C"

    def detect_and_signal(self, sym: str):
        st = self.state[sym]
        self._roll_day_if_needed()

        if not self.ensure_daily_range(sym):
            return

        ny_now = self.now_ny()
        if not self.in_session(ny_now):
            return

        rh = st["range_high"]
        rl = st["range_low"]
        if rh is None or rl is None:
            return

        data = self.fetch_5m(sym, limit=200)
        closes = [x[4] for x in data]
        last = data[-1]  # last CLOSED candle
        ts, o, h, l, close, vol = last
        rsi14 = self.rsi(closes, 14)

        phase = st["phase"]

        if phase == "WAIT_BREAK":
            if close > rh:
                st["phase"] = "WAIT_REENTRY"
                st["broken_side"] = "up"
                st["sweep_extreme"] = float(h)
                st["rsi_extreme"] = float(rsi14)
                return
            if close < rl:
                st["phase"] = "WAIT_REENTRY"
                st["broken_side"] = "down"
                st["sweep_extreme"] = float(l)
                st["rsi_extreme"] = float(rsi14)
                return
            return

        if phase == "WAIT_REENTRY":
            if st["broken_side"] == "up":
                st["sweep_extreme"] = max(st["sweep_extreme"], float(h))
                st["rsi_extreme"] = max(st["rsi_extreme"], float(rsi14))
                if rl <= close <= rh:
                    st["phase"] = "WAIT_CHOCH"
                return

            if st["broken_side"] == "down":
                st["sweep_extreme"] = min(st["sweep_extreme"], float(l))
                st["rsi_extreme"] = min(st["rsi_extreme"], float(rsi14))
                if rl <= close <= rh:
                    st["phase"] = "WAIT_CHOCH"
                return

            st["phase"] = "WAIT_BREAK"
            st["broken_side"] = None
            st["sweep_extreme"] = None
            st["rsi_extreme"] = None
            return

        if phase == "WAIT_CHOCH":
            window = 10
            if len(data) < window + 5:
                return

            recent = data[-(window + 1):]
            recent_high = max(x[2] for x in recent[:-1])
            recent_low = min(x[3] for x in recent[:-1])

            if st["broken_side"] == "down":
                if close > recent_high:
                    side = "LONG"
                    entry = close
                    sl = st["sweep_extreme"]
                    if sl >= entry:
                        self._reset_after_attempt(sym)
                        return
                    self._emit_signal(sym, side, entry, sl, rh, rl)
                    self._reset_after_attempt(sym)
                return

            if st["broken_side"] == "up":
                if close < recent_low:
                    side = "SHORT"
                    entry = close
                    sl = st["sweep_extreme"]
                    if sl <= entry:
                        self._reset_after_attempt(sym)
                        return
                    self._emit_signal(sym, side, entry, sl, rh, rl)
                    self._reset_after_attempt(sym)
                return

    def _reset_after_attempt(self, sym: str):
        st = self.state[sym]
        st["phase"] = "WAIT_BREAK"
        st["broken_side"] = None
        st["sweep_extreme"] = None
        st["rsi_extreme"] = None

    # -------- Trade ID --------
    def _mk_trade_id(self, sym: str, side: str) -> str:
        # SYMBOL-S/L-YYMMDD-###
        base = sym.split("/")[0].upper()
        ny_now = self.now_ny()
        yymmdd = ny_now.strftime("%y%m%d")
        sflag = "L" if side == "LONG" else "S"
        prefix = f"{base}-{sflag}-{yymmdd}-"

        # count existing trades today with same prefix
        n = 1
        for tid in self.trade_map.keys():
            if tid.startswith(prefix):
                n += 1
        return f"{prefix}{n:03d}"

    # -------- Emit signal --------
    def _emit_signal(self, sym: str, side: str, entry: float, sl: float, rh: float, rl: float):
        # Global gap 1h
        now_ts = time.time()
        if (now_ts - self.last_global_signal_ts) < self.cfg.global_signal_gap_sec:
            return

        # cap 2 trades/day per symbol
        if self.daily_symbol_count.get(sym, 0) >= 2:
            return

        ny_now = self.now_ny()
        if not self.in_session(ny_now):
            return

        trend = self.trend_1h(sym) if self.cfg.trend_filter_on else "NEUTRAL"
        grade = self.grade_trade(sym, side, trend)
        if grade not in self.cfg.send_grades:
            return

        risk = abs(entry - sl)
        if risk <= 0:
            return

        if side == "LONG":
            tp1 = entry + risk * self.cfg.partial_rr
            tp2 = entry + risk * self.cfg.min_rr
            be = entry
        else:
            tp1 = entry - risk * self.cfg.partial_rr
            tp2 = entry - risk * self.cfg.min_rr
            be = entry

        trade_id = self._mk_trade_id(sym, side)
        range_date = self.ny_date_str(ny_now)

        title = f"🤖 <b>{self.cfg.telegram_name}</b>\n<b>NY RANGE SWEEP SIGNAL</b>"
        msg = (
            f"{title}\n"
            f"{'🔴📉' if side=='SHORT' else '🟢📈'} <b>{side}</b> | <b>{sym.replace('/', '')}</b>\n"
            f"Grade: <b>{grade}</b>\n"
            f"ID: <b>{trade_id}</b>\n\n"
            f"📦 Daily Range (H4 03:00→07:00 NY)\n"
            f"High: <b>{rh:.4f}</b> | Low: <b>{rl:.4f}</b>\n"
            f"🌊 Sweep extreme (SL): <b>{sl:.4f}</b>\n\n"
            f"🎯 Levels\n"
            f"Entry: <b>{entry:.4f}</b>\n"
            f"TP1 (1R, close 50%): <b>{tp1:.4f}</b>\n"
            f"TP2 (2R, close 50%): <b>{tp2:.4f}</b>\n"
            f"🟦 BE price: <b>{be:.4f}</b>\n"
            f"🛑 SL (only if TP1 not hit): <b>{sl:.4f}</b>\n"
        )

        keyboard = {
            "inline_keyboard": [
                [
                    {"text": "✅ TP1", "callback_data": f"OUTCOME|TP1|{trade_id}"},
                    {"text": "✅ TP2", "callback_data": f"OUTCOME|TP2|{trade_id}"},
                ],
                [
                    {"text": "🟦 BE", "callback_data": f"OUTCOME|BE|{trade_id}"},
                    {"text": "❌ SL", "callback_data": f"OUTCOME|SL|{trade_id}"},
                ],
            ]
        }

        message_id = self.tg.send_message(msg, reply_markup=keyboard)
        if message_id is None:
            return

        self.last_global_signal_ts = now_ts
        self.daily_symbol_count[sym] = self.daily_symbol_count.get(sym, 0) + 1

        ts_signal_utc = datetime.now(tz=UTC).isoformat()

        info = {
            "message_id": message_id,
            "trade_id": trade_id,
            "symbol": sym,
            "side": side,
            "grade": grade,
            "range_date_ny": range_date,
            "range_high": rh,
            "range_low": rl,
            "entry": float(entry),
            "sl": float(sl),
            "tp1": float(tp1),
            "tp2": float(tp2),
            "be": float(be),
            "outcome": "",
            "points": "",
            "ts_signal_utc": ts_signal_utc,
            "ts_outcome_utc": "",
            # auto-monitor flags
            "tp1_hit": False,
            "tp1_hit_ts_utc": "",
        }

        self.trade_map[trade_id] = info
        self.log_trade(info)

    # -------- Telegram handling --------
    def poll_telegram(self):
        updates = self.tg.get_updates()
        for up in updates:
            if "callback_query" in up:
                cq = up["callback_query"]
                data = cq.get("data", "")
                cq_id = cq.get("id", "")
                if data.startswith("OUTCOME|"):
                    _, outcome, trade_id = data.split("|", 2)
                    ok = self._finalize_trade(trade_id, outcome, closed_by="MANUAL")
                    self.tg.answer_callback(cq_id, "Registrado" if ok else "Ignorado")
                continue

            msg = up.get("message", {})
            text = (msg.get("text") or "").strip()
            if not text:
                continue

            if text == "/help":
                self.tg.send_message(
                    f"🤖 <b>{self.cfg.telegram_name}</b>\n"
                    "Comandos:\n"
                    "/stats  -> ver estadísticas\n"
                    "/export -> descargar trades_live.csv\n"
                )

            elif text == "/stats":
                st = self._stats_from_csv()
                self.tg.send_message(
                    f"📊 <b>{self.cfg.telegram_name}</b>\n"
                    f"Trades cerrados: <b>{st['closed']}</b>\n"
                    f"Winrate: <b>{st['winrate']}%</b> (TP1+TP2)\n"
                    f"TP2: <b>{st['tp2']}</b> | TP1: <b>{st['tp1']}</b> | BE: <b>{st['be']}</b> | SL: <b>{st['sl']}</b>\n"
                    f"Avg points: <b>{st['avg_points']}</b> (TP2=2, TP1=1, BE=0, SL=-1)\n"
                    f"Profit Factor (PF): <b>{st['pf']}</b>\n"
                    f"Gap global señales: <b>{self.cfg.global_signal_gap_sec}s</b>"
                )

            elif text == "/export":
                if os.path.exists(self.cfg.trades_csv_path):
                    self.tg.send_document(self.cfg.trades_csv_path, caption=f"{self.cfg.telegram_name} - trades_live.csv")
                else:
                    self.tg.send_message("No existe trades_live.csv todavía.")

    # -------- Finalize + disable buttons --------
    def _finalize_trade(self, trade_id: str, outcome: str, closed_by: str = "AUTO") -> bool:
        info = self.trade_map.get(trade_id)
        if not info:
            return False

        if info.get("outcome"):
            return False

        outcome = (outcome or "").strip().upper()
        if outcome not in {"TP1", "TP2", "BE", "SL"}:
            return False

        pts = self._calc_points(outcome)
        info["outcome"] = outcome
        info["points"] = pts
        info["ts_outcome_utc"] = datetime.now(tz=UTC).isoformat()

        # append final row (latest row per trade_id = final)
        self.log_trade(info)

        # disable buttons
        try:
            self.tg.edit_reply_markup(info["message_id"], {"inline_keyboard": []})
        except Exception:
            pass

        # smaller confirmation message
        self.tg.send_message(
            f"✅ <b>{self.cfg.telegram_name}</b>\n"
            f"ID: <b>{trade_id}</b>\n"
            f"Resultado: <b>{outcome}</b>\n"
            f"Outcome registrado. ({closed_by})"
        )
        return True

    # -------- Auto-monitor open trades (IMPORTANT) --------
    def monitor_open_trades(self):
        # For accuracy: check as often as scan loop runs (every scan tick)
        for trade_id, info in list(self.trade_map.items()):
            if info.get("outcome"):
                continue  # already closed

            sym = info["symbol"]
            side = info["side"]
            entry = float(info["entry"])
            sl = float(info["sl"])
            tp1 = float(info["tp1"])
            tp2 = float(info["tp2"])

            # fetch last price
            try:
                tick = self.ex.fetch_ticker(sym)
                px = tick.get("last")
                if px is None:
                    continue
                px = float(px)
            except Exception:
                continue

            # If TP1 not hit yet:
            if not info.get("tp1_hit", False):
                # SL is ONLY valid if TP1 not hit
                if side == "LONG":
                    if px <= sl:
                        self._finalize_trade(trade_id, "SL", closed_by="AUTO")
                        continue
                    if px >= tp1:
                        info["tp1_hit"] = True
                        info["tp1_hit_ts_utc"] = datetime.now(tz=UTC).isoformat()
                        # notify only (do NOT register TP1)
                        self.tg.send_message(
                            f"🟡 <b>{self.cfg.telegram_name}</b>\n"
                            f"TP1 alcanzado (parcial 50%): <b>{trade_id}</b>\n"
                            f"Nota: resultado FINAL será TP2 o TP1 (si vuelve a entry)."
                        )
                        continue
                    # no event
                else:  # SHORT
                    if px >= sl:
                        self._finalize_trade(trade_id, "SL", closed_by="AUTO")
                        continue
                    if px <= tp1:
                        info["tp1_hit"] = True
                        info["tp1_hit_ts_utc"] = datetime.now(tz=UTC).isoformat()
                        self.tg.send_message(
                            f"🟡 <b>{self.cfg.telegram_name}</b>\n"
                            f"TP1 alcanzado (parcial 50%): <b>{trade_id}</b>\n"
                            f"Nota: resultado FINAL será TP2 o TP1 (si vuelve a entry)."
                        )
                        continue

            # If TP1 already hit:
            else:
                if side == "LONG":
                    # TP2 final
                    if px >= tp2:
                        self._finalize_trade(trade_id, "TP2", closed_by="AUTO")
                        continue
                    # returns to entry => TP1 final (NOT BE)
                    if px <= entry:
                        self._finalize_trade(trade_id, "TP1", closed_by="AUTO")
                        continue
                else:  # SHORT
                    if px <= tp2:
                        self._finalize_trade(trade_id, "TP2", closed_by="AUTO")
                        continue
                    if px >= entry:
                        self._finalize_trade(trade_id, "TP1", closed_by="AUTO")
                        continue

    # -------- Main loop --------
    def loop(self):
        self.tg.send_message(
            f"🤖 <b>{self.cfg.telegram_name}</b>\n"
            f"Bot online. Sesión válida: 03:00–23:00 NY.\n"
            f"Rango: H4 que abre 03:00 NY y cierra 07:00 NY.\n"
            f"Gap global señales: {self.cfg.global_signal_gap_sec}s.\n"
            f"CSV: <b>{self.cfg.trades_csv_path}</b>"
        )
        print("[RUN] Bot online.")

        while True:
            # Poll telegram
            try:
                self.poll_telegram()
            except Exception as e:
                print("[WARN] Telegram poll error:", e)

            time.sleep(self.cfg.telegram_poll_sec)

            now = time.time()
            if (now - self.last_scan_ts) < self.cfg.scan_every_sec:
                continue
            self.last_scan_ts = now

            ny_now = self.now_ny()
            if not self.in_session(ny_now):
                continue

            # Auto-monitor open trades first (important)
            try:
                self.monitor_open_trades()
            except Exception as e:
                print("[WARN] monitor_open_trades error:", e)

            self.scan_count += 1
            if self.cfg.verbose_terminal and (self.scan_count % self.cfg.heartbeat_every_scans == 0):
                print(f"[SCAN] {ny_now.strftime('%Y-%m-%d %H:%M:%S %Z')} | symbols={len(self.cfg.symbols)}")

            for sym in self.cfg.symbols:
                try:
                    self.detect_and_signal(sym)
                    if self.cfg.verbose_terminal and (self.scan_count % self.cfg.heartbeat_every_scans == 0):
                        st = self.state[sym]
                        rh = st["range_high"]
                        rl = st["range_low"]
                        rng = "NO_RANGE" if (rh is None or rl is None) else f"R[{rh:.4f}/{rl:.4f}]"
                        print(f"  - {sym}: {rng} phase={st['phase']}")
                except Exception as e:
                    print(f"[WARN] {sym} error:", e)


if __name__ == "__main__":
    cfg = Config(
        leverage=5,
        risk_usdt_per_trade=5.50,
        target_usdt_per_trade=16.50,
        trades_csv_path="trades_live.csv",
    )
    bot = TradingBotKevinRivera(cfg)
    bot.loop()