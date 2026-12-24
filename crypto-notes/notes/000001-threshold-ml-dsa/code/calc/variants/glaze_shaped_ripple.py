#!/usr/bin/env python3
"""Lemma W2 of proofs/glaze-shaped.md on the twelve rows of its Table 1: omega^2, the ripple, the event B and the room.
Run: python3 glaze_shaped_ripple.py   (from code/calc/variants; needs numpy, mpmath)

omega^2 is exact, from the rows of code/glaze/core/src/params.rs, and is printed rounded down. The coefficients c_k of
the comb are summed at 50 digits. The slope m and the factor u of part (b) are read on a grid, and the smoothing factor
is taken as 1. eps[s] takes the best k* that meets the condition of (b), and B has chance min_s (2^22 eps[s])^s.
The room is the largest relative fall of omega^2 under which eps[2] <= 2^-40.5 and B < 2^-195 still hold.
Controls: the four-digit value 0.0188 at 5 of 7 and D_0 = 0.016 there each break the bound on B.
"""
import math
import os
from fractions import Fraction

import mpmath as mp
import numpy as np

from _glaze_rows import table_3

HERE = os.path.dirname(os.path.abspath(__file__))
LN2 = math.log(2)
UNIT = LN2 / (3 * 2 ** 37)
KMAX = 400
M1 = [397, 406, 400, 403, 394, 382, 389, 383, 299, 277, 258, 243]
B = [0.09123, 0.10308, 0.11008, 0.11909, 0.12509, 0.13610, 0.15211, 0.15711, 0.08905, 0.10406, 0.11606, 0.12606]
D0 = [0.0169] + [0.016] * 11

mp.mp.dps = 50
comb = [int(x) for x in open(os.path.join(HERE, "comb-128.txt")).read().split()]
weight = [mp.exp(j * mp.log(2) / (3 * 2 ** 37)) for j in comb]
LOG_C = np.array([float(mp.log(abs(mp.fsum(w * mp.expjpi(-mp.mpf(2 * k * j) / (3 * 2 ** 37)) for w, j in zip(weight, comb)))
                               / mp.fsum(weight))) for k in range(1, KMAX + 1)])
PHI = 2 * math.pi * np.arange(1, KMAX + 1) / LN2
STEPS = np.concatenate([np.geomspace(1e-9, 1e-2, 60, endpoint=False), np.linspace(1e-2, 1, 400)])


def log_eps(s, om, t, b_row, d0):
    """ln eps[s] of Lemma W2 (c), at the best k*."""
    b = (PHI * t / (1 + t)) ** 2
    ok = 1 + s * (1 + t) * np.sqrt(b) / 2 <= 1 / om
    if not ok[0]:
        return math.inf
    n = int(ok.sum())
    b, phi = b[:n, None], PHI[:n]
    x = om + (1 - om) * STEPS[None, :]
    f = lambda y: y / (1 + b * y * y + s * (1 + t) * b * y * (1 - y))
    f0 = f(np.full((1, 1), om))
    slope = ((f(x) - f0) / (x - om)).min(1)
    y = np.concatenate([np.full((1, 1), om), x], 1)
    log_u = (-np.log1p(b * y * y) / 4 - np.log1p(s * b * y * (1 - y) / (1 + b * y * y)) / (2 * s)).max(1)
    log_x = -phi ** 2 / (2 * (1 + t) ** 3) * (b_row ** 2 * f0[:, 0] + slope * max(d0 ** 2 - om * b_row ** 2, 0))
    terms = math.log(2) + LOG_C[:n] + 256 * log_u - np.log1p(b[:, 0]) / 4 + log_x
    return float(np.logaddexp(np.logaddexp.accumulate(terms), math.log(2 * 2266) + log_x).min())


def event(om, t, b_row, d0):
    """log2 of min_s (2^22 eps[s])^s, over a grid of s refined round its best point."""
    value = lambda s: s * (22 + log_eps(s, om, t, b_row, d0) / LN2)
    grid = list(np.geomspace(2, 200, 41))
    i = min(range(len(grid)), key=lambda j: value(grid[j]))
    lo, hi = grid[max(i - 1, 0)], grid[min(i + 1, len(grid) - 1)]
    return min(value(s) for s in np.linspace(lo, hi, 41))


def holds(om, t, b_row, d0):
    return log_eps(2, om, t, b_row, d0) / LN2 <= -40.5 and event(om, t, b_row, d0) < -195


print("row       omega^2, down  log2 eps[2]  log2 B   room, %")
rows = table_3()
for row, m1, b_row, d0 in zip(rows, M1, B, D0):
    om, t = float(row.omega2), 2 ** 21 * UNIT * m1
    lo, hi = 0.0, 0.1
    assert holds(om, t, b_row, d0)
    if holds(om * (1 - hi), t, b_row, d0):
        room = "over 10"
    else:
        for _ in range(10):
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if holds(om * (1 - mid), t, b_row, d0) else (lo, mid)
        room = "%.1f" % (math.floor(1000 * lo) / 10)
    print("%2d of %-2d  %.5f        %.2f       %7.1f  %s"
          % (row.t, row.n, (row.omega2 * 10 ** 5 // 1) / 10 ** 5, log_eps(2, om, t, b_row, d0) / LN2, event(om, t, b_row, d0), room))
ok = all(holds(float(Fraction(r.omega2 * 10 ** 5 // 1, 10 ** 5)), 2 ** 21 * UNIT * m, b, d) for r, m, b, d in zip(rows, M1, B, D0))
print("both constants hold at the printed values of omega^2: %s" % ("yes" if ok else "no"))
ok = all(holds(float(r.omega2), 2 ** 21 * UNIT * m, b, math.sqrt(d * d - 2 ** -22)) for r, m, b, d in zip(rows, M1, B, D0))
print("both constants hold with D_0^2 lower by 2^-22: %s" % ("yes" if ok else "no"))
t = 2 ** 21 * UNIT * M1[0]
print("control, omega^2 = 0.0188 at 5 of 7: log2 B = %.1f" % event(0.0188, t, B[0], D0[0]))
print("control, D_0 = 0.016 at 5 of 7: log2 B = %.1f" % event(float(rows[0].omega2), t, B[0], 0.016))
