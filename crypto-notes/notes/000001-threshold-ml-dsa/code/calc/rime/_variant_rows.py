"""The rows of the suites, read as text from the reference program, so that each row stands in one place."""
import re
from pathlib import Path

TEXT = (Path(__file__).resolve().parents[2] / "rime" / "reference" / "suites.py").read_text()
FIELDS = "T N vp1 vp2 K V hid lnMZ nom tilt off nb".split()
SETS = {65: dict(k=6, l=5, tau=49, beta=196, hash=48, width=1183, filter=2048, spread=112896, cap=4, lanes=44),
        87: dict(k=8, l=7, tau=60, beta=120, hash=64, width=941, filter=3042, spread=208860, cap=5, lanes=60)}
for s in SETS.values():
    s["n1"], s["n2"] = 256 * s["l"], 256 * s["k"]
TABLES = {1: (65, "STOCK_65"), 2: (65, "STOCK_FLAGS_65"), 3: (87, "STOCK_87"), 4: (87, "STOCK_FLAGS_87"), 5: (65, "GAUSSIAN_65"),
          6: (87, "GAUSSIAN_87"), 7: (65, "ESTIMATES_65"), 8: (87, "ESTIMATES_87"), 9: (65, "OPEN_65"), 10: (87, "STAMPED_87"),
          11: (65, "STOCK_FLAGS_65"), 12: (87, "STOCK_FLAGS_87")}


def lines(suite):
    """Each line of a suite's table, as its groups of integers."""
    body = re.search(TABLES[suite][1] + r' = """\n(.*?)"""', TEXT, re.S).group(1)
    return [[[int(x) for x in part.split()] for part in line.split("|")] for line in body.splitlines()]


def rows(suite):
    """The rows of a suite with one nonce width. The field more holds the second group, if any.
    Rows on stock pieces above five parties have figures of their own, which larger_groups.py checks."""
    found = [dict(zip(FIELDS, v), more=more[0] if more else []) for v, *more in lines(suite)]
    return [r for r in found if (suite < 11 or r["N"] > r["T"]) and (r["N"] <= 5 or not TABLES[suite][1].startswith("STOCK"))]


def bare(r, part):
    """The weight and the noise variance of each estimate that holds the hidden piece."""
    holders, e, scale = r["N"] - r["T"] + 1, r["more"], (1, 4)[part]
    return [(scale, e[part])] * (holders * (holders - 1) // 2) * (e[0] > 0) + ([(scale, e[4 + part])] * holders if len(e) > 4 else [])
