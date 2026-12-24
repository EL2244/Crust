"""Exact small checks of Lemmas 2 to 4 and of the rules of proofs/glaze-pooled-pick.md, each with a control that drops one rule.
Run: python3 pooled_pick_lemmas.py   (half a minute)
Steps, the guard and the search run in plain integers on a circle modulo the prime 1,153 = 2^6 18 + 1, where a unit has 9 points and R has 32 units. Masks are listed in full, and all openings are true.
No share, MAC, cover or character test runs: a verdict is formed from the bits of the mask. Part 6 runs at the prime of 72 bits.
1 Hermite means. 2 A step. 3 The exact test on a coarse grid. 4 The far edge of boundary K. 5 The foot of the first interval. 6 The windows of the guard. 7 The search. 8 A mask that does not fill the circle."""
import itertools
import random
from collections import Counter

import numpy as np
from numpy.polynomial.hermite_e import hermegauss
from numpy.polynomial.legendre import leggauss

good = []


def check(text, holds):
    good.append(bool(holds))
    print("ok  " if holds else "FAIL", text)


# 1. One honest normal part and one uniform rounding of side d, beside a fixed part of the cheaters
(x, w), (u, wu) = hermegauss(40), leggauss(8)
mean = lambda f, vh: float((w[:, None] * wu * f(XC + np.sqrt(vh) * x[:, None] + D * u / 2)).sum() / (w.sum() * wu.sum()))
a, XC, VC, D = (1.07, 1.0, .5, .17, .06), .4, .15, .05
He = lambda z, v: a[0] + a[1] * z + a[2] * (z * z - v) + a[3] * (z ** 3 - 3 * v * z) + a[4] * (z ** 4 - 6 * v * z * z + 3 * v * v)
two = lambda z, v: a[0] + a[1] * z + a[2] * (z * z - v) + a[4] * (z * z - 3 * v + a[3] / (2 * a[4]) * z) ** 2 - a[3] ** 2 / (4 * a[4]) * z * z - 6 * a[4] * v * v
h, t, c = ([mean(lambda z: f(z, VC + (fixed or vh)), vh) for vh in (.008, .012)] for f, fixed in ((He, 0), (two, 0), (He, .01)))
free = He(XC, VC - D * D / 12) - a[4] * D ** 4 / 120
check("1 the mean of the envelope at two honest variances: %.12f and %.12f, by two squares %.12f, by Lemma 2 %.12f" % (*h, t[0], free), max(abs(y - free) for y in h + t) < 1e-12)
check("  control, a fixed variance in the envelope: %.6f and %.6f" % tuple(c), abs(c[0] - c[1]) > 1e-3)

# 2. One step. s and su are the low inputs of the cheaters in the mask and in the point.
n, U = 6, 18
P, UNIT, HALF = 2 ** n * U + 1, U // 2, 2 ** (n - 1)
R = HALF * UNIT


def masses(S, s, su, fine=True):
    """For each opened value, the count of points at each quotient."""
    out = {}
    for uh, uf, hi, lo in itertools.product(range(HALF), range(UNIT if fine else 1), range(2 ** n), range(U)):
        v = (2 * (uh * UNIT + uf + su - S) + U * hi + lo + s) % P
        out.setdefault(v, Counter())[(v // U - hi) % 2 ** n] += 1
    return out


def moved(fine):
    """The change in the count of points above the boundary, given the opened value, when the boundary falls by five points."""
    m1, m2 = masses(61, 9, 5, fine), masses(66, 9, 5, fine)
    return sorted({sum(y for j, y in m1[v].items() if j < HALF) - sum(y for j, y in m2[v].items() if j < HALF) for v in m1 if v in m2})


cells = {m[v][j] for m in (masses(61, 9, 5), masses(66, 9, 5)) for v in m if v < P - 1 for j in range(12)}
check("2 points in each of the cells 0 to 11, for each opened value and two boundaries: %s of %d" % (sorted(cells), UNIT), min(cells) >= UNIT - 1 and max(cells) <= UNIT)
check("  five points on the boundary move the count above it by %s; control, no fine part of the point, by %s units, as the opened value says" % (moved(True), moved(False)), min(moved(True)) >= 4 and moved(False) == [0, 1])
gaps = lambda low: {(((2 * (p - 61) + U * h1 + l1) % P) - ((2 * (p - 100) + U * h2 + l2) % P)) % U for p in range(0, R, 7) for h1 in range(20, 40, 3) for h2 in range(20, 40, 3) for l1 in range(low) for l2 in range(low)}
check("  two openings on one point differ modulo two units by %d of %d values; control, no low part of the mask, by %s, which is twice the weight between them" % (len(gaps(U)), U, sorted(gaps(1))),
      len(gaps(U)) == U and gaps(1) == {2 * 39 % U})


# 3. The exact test in cells of G points, with half a cell taken off. low is the opened low part.
def accepted(W, low, G): return sum((W - o - G // 2 + r) % G == low and (W - o - G // 2 + r) // G >= 0 for o in range(1000) for r in range(G))


const = lambda G, lows, spread=(0,): sorted({sum(accepted(W + e, low, G) for e in spread) / len(spread) - W for W in (300, 600) for low in lows})
check("3 accepted offsets less W at W = 300 and 600, in cells of 64 points, for three low parts: %s; with a dither on W %s; control, cells of one point %s" % (const(64, (0, 20, 63)), const(64, (0, 20, 63), (-50, -7, 7, 50)), const(1, (0,))),
      const(64, (0, 20, 63)) == const(64, (0, 20, 63), (-50, -7, 7, 50)) == [-31, 12, 32] and const(1, (0,)) == [1])

# 4. Boundary K says not above while an earlier boundary wraps
above = lambda v: v // U % 2 ** n < HALF
wraps = lambda eps: sum(not above((lk - 2 * gap) % P) and above((li - 2 * gap + 2 * int(eps * UNIT)) % P) for gap in range(R - 8 * UNIT, R + 12 * UNIT) for lk in range(2 * U - 1) for li in range(2 * U - 1))
check("4 wraps at K - 1 after not above at K: %d at a margin of 4.1 units; control, one unit: %d" % (wraps(4.1), wraps(1)), wraps(4.1) == 0 < wraps(1))

# 5. Sixteen cheaters start the point just under 16 units and put the mask at the top
foot = lambda units: min(d[0] for v, d in masses(units * UNIT, U - 1, 16 * UNIT - 1).items() if v < P - 1)
check("5 least count in cell 0 of the first interval: %d of %d at S_0 = 19 units and %d at 18; control, 17 units: %d" % (foot(19), UNIT, foot(18), foot(17)), foot(19) >= UNIT - 1 and foot(17) < UNIT // 2)

# 6. The guard at the true prime: a circle of 4R in 128 cells, and low inputs under 17 cells
BIG = 524243 * 2 ** 53 + 1
CELL = (BIG - 1) // 128


def guard(x, low, hi, off=24): return (((x - off * CELL + hi * CELL + low) % BIG) // CELL - hi) % 128 >= 64


span = lambda lo, hi: [lo + 1, hi - 1] + list(range(lo + 1, hi, CELL // 3))
tries = lambda lo, hi, off: {guard(x, low, m, off) for x in span(int(lo * 32 * 10) * CELL // 10, int(hi * 32 * 10) * CELL // 10) for low in (0, 5 * CELL + 1, 17 * CELL - 1) for m in (0, 1, 63, 64, 127)}
windows = lambda off: tries(-1.25, .2, off) == {True} and tries(-3.2, -1.8, off) == {False}
edge = [y for y in range(32) if guard(y * CELL, 0, 5) != guard(y * CELL, 17 * CELL - 1, 5)]
check("6 the guard passes all of (-1.25R, 0.2R) and none of (-3.2R, -1.8R): %s at 3R/4; control at R/2, %s; above S_K low inputs move its edge between cells %d and %d of 32" % (windows(24), windows(16), edge[0], edge[-1] + 1),
      windows(24) and not windows(16) and len(edge) == 16)


# 7. The search by halving at T = 2, on fixed opened values, over all points. The guard is a cut at 1.5R, between its two windows.
def verdict(D, v, s, strict):
    """The quotient and the verdict for a value D under the opened value v, or None if no mask gives v. The borrow runs over digits of 3 and 2 bits."""
    rho = (v - D - s) % P
    if rho == P - 1:
        return None
    t, b = v // U, rho // U
    first = b % 8 > t % 8 or not strict and b % 8 == t % 8
    second = b // 8 % 4 > t // 8 % 4 or b // 8 % 4 == t // 8 % 4 and first
    return (t - b) % 2 ** n, (t >> 5) ^ (b >> 5) ^ second == 0


def search(lengths, rnd, strict=True, guarded=True):
    """Counts of (k, quotient) and of the other ends, the shifted lengths, and the points that end in an interval that does not hold them."""
    K, S = len(lengths), list(itertools.accumulate(lengths, initial=4 * UNIT))
    v, s, start = [rnd.randrange(P - 1) for _ in S], [rnd.choice((0, U - 1, rnd.randrange(U))) for _ in S], rnd.choice((0, UNIT - 1))
    shift, out, stray = [(a % U - b - U) / 2 for a, b in zip(v, s)], Counter(), 0
    for p in range(start, start + R):
        said = [verdict(2 * (p - y), a, b, strict) for y, a, b in zip(S, v, s)]
        if None in said:
            continue
        low, high = 1, K
        while low < high:
            mid = (low + high) // 2
            low, high = (mid + 1, high) if said[mid][1] else (low, mid)
        end = "high" if said[K][1] else "guarded" if guarded and S[K] - p > 1.5 * R else "low" if not said[low - 1][1] else (low, said[low - 1][0])
        out[end] += 1
        stray += isinstance(end, tuple) and p < S[low - 1] - 2.1 * UNIT
    return out, [y + b - a for y, a, b in zip(lengths, shift, shift[1:])], stray, S[0] + shift[0] - start, S[K] + shift[K] - start


def sweep(total, K=4, **how):
    """Over 300 lines of this length in units: the largest excess of a count over its bound, the least count of a cell that Lemma 4 fills, the largest count in a cell 0, and points astray."""
    rnd, over, least, first, astray = random.Random(3), -99, 99, 0, 0
    for _ in range(300):
        cut = [rnd.random() ** 3 for _ in range(K)]
        L = [37 + int((total * UNIT - K * 37) * y / sum(cut)) for y in cut]
        out, room, stray, low, top = search(L, rnd, **how)
        found = [e for e in out if isinstance(e, tuple)]
        ends = [sum(out[e] for e in found if e[0] == k + 1) for k in range(K)]
        over = max([over, out["low"] - low, out["high"] - abs(R - top)] + [a - b for a, b in zip(ends, room)] + [out[e] - UNIT for e in found] + [e[1] * UNIT - room[e[0] - 1] for e in found])
        least = min([least] + [out[k + 1, j] for k in range(K) for j in range(HALF) if (j + 3.1) * UNIT <= L[k]])
        first, astray = max([first] + [out[k + 1, 0] for k in range(K)]), astray + stray
    return over, least, first, astray


short, loose = sweep(26), sweep(26, strict=False)
check("7 lines under R: counts pass their masses by %.1f points at most, and each cell of Lemma 4 holds %d or more of %d" % (*short[:2], UNIT), short[0] <= 1.5 and short[1] >= UNIT - 5 and short[3] == 0)
check("  control, the borrow b >= tau: cell 0 holds at most %d points in any interval" % loose[2], loose[2] == 0)
kept, gone = ([sweep(y, K, guarded=g) for y in (45, 70, 84, 100, 120) for K in (4, 8)] for g in (True, False))
check("  lines of four and eight intervals, from 1.5R to 3.9R: %d points end in an interval that does not hold them; control, no guard: %d" % (sum(y[3] for y in kept), sum(y[3] for y in gone)), sum(y[3] for y in kept) == 0 < sum(y[3] for y in gone))
check("  with no guard the counts of intervals, cells, low and high still pass their bounds by %.1f points at most" % max(y[0] for y in gone), max(y[0] for y in gone) <= 1.5)
steps = lambda fresh: [sum(UNIT * j + f < W for j in range(12) for f in (range(UNIT) if fresh else [4] * UNIT)) for W in range(40, 52)]
check("  accepted points at W = 40 to 51: %s; control, a known fraction: %s" % (steps(True), steps(False)), steps(True) == list(range(40, 52)) and set(steps(False)) == {36, 45, 54})


# 8. A mask of five top bits over a low part of the nearest whole size, added to two values
def apart(p):
    cell = (p - 1 + 16) // 32
    seen = [Counter((D + cell * hi + lo) % p for hi in range(32) for lo in range(cell)) for D in (0, p // 3)]
    return sum(abs(seen[0][y] - seen[1][y]) for y in range(p)) // 2, 32 * cell


check("8 openings of two values differ on %d of %d masks modulo 1,153; control, modulo 1,201, where 32 does not divide p - 1, on %d of %d" % (*apart(P), *apart(1201)), apart(P)[0] == 1 and apart(1201)[0] > 8)
print("%d of %d checks hold" % (sum(good), len(good)))
raise SystemExit(0 if all(good) else 1)
