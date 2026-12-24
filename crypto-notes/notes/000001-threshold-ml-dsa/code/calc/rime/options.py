"""Prints the figures of the three options on paper in proofs/rime-variants.md.

Run: python3 options.py
Rates of combining come from the measured curve of _curves.json. Controls: half the gap breaks the factor of the grid,
a row of one generation used for two leaves too narrow a piece, and a second noise on each sum does the same.
"""
import sys
from math import ceil, comb, exp, log2, sqrt

import numpy as np
from scipy.stats import binom

from _fit import MARGIN, hint_curve, price
from _options import PS, ROWS, grid_cost, parse, widths
from _renyi import cost
from _steer import z_rate

curve, ok = hint_curve(65)[0], True
rate = lambda row: curve(row.hidden) * z_rate(PS, sqrt(32 * row.v * row.t)) - MARGIN


def decoys(row, c, p, cap):
    """Failure of a session and mean bytes sent for a signature when rejected attempts are flagged with chance p."""
    m, k = exp(row.ln_m), row.k
    flag = 1 / m + (1 - 1 / m) * p
    j = np.arange(k + 1)
    pmf, asked = binom.pmf(j, k, flag**row.t), np.minimum(j, cap)
    fail = float(pmf @ (1 - c * (1 / m / flag) ** row.t) ** asked)
    return fail, (128 + 1920 * k + 48 + ceil(k / 8) + ceil(cap / 8) + 3680 / m / flag * float(pmf @ asked)) / (1 - fail)


print("decoy flags at 1/8, eight wanted: row | failure without, with | kB without, with | bits on SelfTargetMSIS without, with")
for line in ("3 5 47899 1990 10 150200000 21618 172340000000 456400000 34 -41025384416 9 213 144 133067 50051",
             "4 7 44065 1852 25 123700000 22741 679210000000 2078000000 32 -38770903018 10 440 296 163119 48241",
             "5 9 38449 1617 90 106800000 23705 17469000000000 59520000000 30 -36780326544 12 782 526 559622 122797",
             "7 10 40010 1685 480 83200000 24931 624740000000 2350000000 30 -36937000000 10 592 398 126882 31682",
             "6 9 43013 1796 274 93100000 24334 652380000000 2312000000 30 -36579223665 10 461 306 158927 55407",
             "2 3 0 0 6 225500000 21498 30320000000 98850000 32 -31857919919 6 1 1 0 0",
             "3 5 0 0 28 170700000 22997 321900000000 1503000000 30 -30623116821 9 1 1 0 0",
             "4 7 0 0 628 144400000 24494 1773000000000 12790000000 30 -30091614618 11 1 1 0 0"):
    row = parse(line)
    c, m = rate(row), exp(row.ln_m)
    plain, (fail, up) = price("flags", row, row.k, c), decoys(row, c, 1 / 8, 8)
    ok &= abs(decoys(row, c, 0, 4)[0] - plain["fail"]) < 1e-9
    print(f"  {row.t} of {row.n}, {'estimates' if row.w_in else 'stock'} | {plain['fail']:.3f} {fail:.3f} | {plain['up'] / 1e3:.0f} {up / 1e3:.0f} | "
          f"{log2(1 + 1 / (m - 1)):.2f} {log2(1 + 8 / (m - 1)):.2f}")

print("rows: name, T of N, generations, runs | sigma_0 at the last generation | log2 of the grid's cost, worst generation | M | Lambda | kB up, down, rounds")
for name, generations, runs, line in ROWS:
    row = parse(line)
    p, base = price("flags", row, row.k, rate(row)), [widths(row, generations, part)[2] for part in (0, 1)]
    worst, lam = max(grid_cost(row, seen) for seen in range(1, generations + 1)), cost(row)
    print(f"  {name}, {row.t} of {row.n}, {generations}, {runs} | {base[0]:.3f} {base[1]:.4f} | {log2(worst):.2f} | {lam['m']:.3f} | "
          f"{lam['lam']:.0f} | {p['up'] / 1e3:.0f} {p['down'] / 1e3:.0f} {p['rounds']:.2f}")
    ok &= base[0] >= 7.169 and base[1] >= 1.4699 and worst <= 2**-15.8 < grid_cost(row, generations, 0.5) and lam["cond"] <= 6
    ok &= widths(row, generations + 1, 1)[2] < 0.9 * base[1] and widths(row, generations, 1, 1, 2)[2] < 0.9 * base[1]

print("a move: T of N | bytes of a helper's message | kB of public values of the old committee | of the new one")
for t, n in ((3, 5), (4, 7)):
    sets, held = comb(n, t - 1), comb(n - 1, t - 1)
    print(f"  {t} of {n} | {1570 + 32 * held**2} | {sets * (64 * sets + 3680) / 1e3:.0f} | {sets * (128 + 3680) / 1e3:.0f}")
print("one matrix: bits lost to (1 - p)^-runs at p = 2^-12, and at p = 0.01")
for runs in (32, 1024, 2**16):
    print(f"  {runs}: {-runs * log2(1 - 2**-12):.2f} {-runs * log2(0.99):.1f}")
print("bound of SelfTargetMSIS at boxes 4000 and 4:", 724481 + 49 * 4, "; first part", 2**19 - 196 - 1 + 49 * 4000,
      "; the box 4000 is the box 4 plus nine times the box", (4000 - 4) / 9)
print("controls pass" if ok else "a control FAILED")
sys.exit(not ok)
