"""Controls for the parameter tool. Each check prints pass or fail, and a planted fault must fail.

Run: python3 controls.py   (about a minute)
"""
import json
import sys

import numpy as np

from _keycheck import draw, exact_statistic, spectra, statistic, weights
from _mldsa import SETS
from _renyi import Row, cost, log2_dual_mean

PS = SETS[65]
# Rows of the masked form with Gaussian pieces (T N, 256 times the two variances, K V hidden L nom nu off nb),
# and their stated Lambda.
GAUSSIAN = {"2 3 13998 552 10 213400000 20928 20830000000 43120000 34 -40361934214 7": 1641,
            "3 5 16377 599 37 161800000 22409 230200000000 733300000 34 -40936507709 9": 1636,
            "5 5 14306 581 81 101200000 23108 3289000000 8972000 36 -40619952429 6": 1600}
results = []


def report(name, ok, detail=""):
    results.append(ok)
    print("%s  %s  %s" % ("pass" if ok else "FAIL", name, detail))


def row_of(line, ratio=32):
    v = [int(x) for x in line.split()]
    return Row(PS, v[0], v[1], (v[2] / 256, v[3] / 256) if v[2] else None, *v[4:], ratio)


for line, printed in GAUSSIAN.items():
    lam = cost(row_of(line))["lam"]
    report("Lambda of the Gaussian row %s" % line[:3], abs(lam / printed - 1) < 0.005, "%.1f against %d" % (lam, printed))
    planted = row_of(line)
    planted.ell = int(planted.ell * 0.99)  # ln M one percent smaller
    report("  control: ln M less 1% raises Lambda", cost(planted)["lam"] > 1.5 * printed)

dual = log2_dual_mean(PS, 1183)
report("smoothing sum at width 1,183", abs(dual + 353.86) < 0.01, "log2 %.2f against -353.86" % dual)
report("  control: width 1,100 misses 2^-330", log2_dual_mean(PS, 1100) > -330)

rng, w = np.random.default_rng(5), weights(3, 5)
pieces = draw(PS, None, 10, rng)
nom, nu = 1503000000, 30
fast = statistic(PS, spectra(PS, pieces, w) / nom, nu)
gap = 0
for i in range(0, len(w), 3):
    share = np.tensordot(w[i], pieces, axes=1)
    share[PS.l:] *= 4
    exact = exact_statistic(PS, share.ravel(), nom, nu)
    gap = max(gap, abs(exact / 2**30 - fast[i]))
report("float and exact key checks agree", gap < 1e-4, "largest gap %.2g" % gap)
share = np.tensordot(w[0], pieces, axes=1)
share[:PS.l] *= 2  # a planted share twice as long in block 1
share[PS.l:] *= 4
report("  control: a longer share raises the statistic", exact_statistic(PS, share.ravel(), nom, nu) / 2**30 > fast[0] + 1)

try:
    rows = json.load(open("_rows.json"))
except FileNotFoundError:
    rows = []
for r in rows:
    row = Row(SETS[r["set"]], *[int(x) for x in r["line"].split()][:2], None, *[int(x) for x in r["line"].split()][4:],
              r["ratio"])
    report("row %d %s: Lambda within the budget" % (r["set"], r["line"][:3]), cost(row)["lam"] <= 1640)
sys.exit(0 if all(results) else 1)
