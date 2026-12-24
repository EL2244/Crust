"""Data for the figures rime-frontier and rime-session. Run: python3 rime-frontier.py

A point is measured if benchmarks/rows has its row, and is else computed as in code/calc/rime/bytes.py.
"""
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "code/calc/rime"))
from _table import row

BENCH = [json.loads(x) for f in sorted((HERE.parents[2] / "benchmarks/rows").glob("rime*.jsonl")) for x in f.open()]
CELLS = [(2, 3), (3, 5), (4, 5), (4, 7), (5, 7), (6, 9), (7, 10)]


def measured(design, level, t, n):
    for x in BENCH:
        s = x["setting"]
        if (x["design"], x["what"], s.get("t"), s.get("n")) == (design, "bytes-later", t, n) and str(level) in str(s.get("set")) and "form" not in s and "option" not in s:
            return x["value"]


# label, line, design in the benchmark, table, form, cells, and the place of the label
SERIES = [("Rime", "65", "rime", "STOCK_65", "masked", CELLS[:3], ("4 of 5", 12, -4, "start")),
          ("Rime on 87", "87", "rime", "STOCK_87", "masked", CELLS[:3], ("4 of 5", 12, -2, "start")),
          ("accept bits first", "65", "rime-flags", "STOCK_65", "flags", CELLS[:3], ("4 of 5", 12, -7, "start")),
          ("the same on 87", "87", "rime-flags", "STOCK_87", "flags", CELLS[:3], ("4 of 5", 12, -15, "start")),
          ("share estimates, accept bits first", "estimates", None, "ESTIMATES_65", "flags", CELLS[1:], ("4 of 7", 10, 18, "start"))]
# Mithril, ePrint 2026/013, Appendix A: 38.1 and 472.2 kB for a run that succeeds with chance 1/2, so twice that for a signature.
series = [{"label": "Mithril", "line": "published", "points": {"2 of 3": [76200, "cited"], "3 of 5": [944400, "cited"]}, "place": ["3 of 5", -12, -4, "end"]}]
for label, line, design, table, form, cells, place in SERIES:
    points = {}
    for t, n in cells:
        m = measured(design, int(table[-2:]), t, n)
        points[f"{t} of {n}"] = [round(m), "measured"] if m else [round(row(table, t, n).session(form)[2], -2), "computed"]
    series.append({"label": label, "line": line, "points": points, "place": place})
r = row("STOCK_65", 3, 5)
kB = lambda x: f"{round(x / 1000)} kB"
session = {"commit": kB(128 + 1920 * r.K), "sum": kB(259 + 1920 * r.K), "respond": kB((r.K + 7) // 8 + 3680 * r.K / r.M)}
json.dump({"cells": [f"{t} of {n}" for t, n in CELLS], "series": series, "session": session}, open(HERE / "rime-frontier.json", "w"), indent=1)
