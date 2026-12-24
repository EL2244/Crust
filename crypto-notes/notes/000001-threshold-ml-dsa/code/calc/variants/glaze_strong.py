#!/usr/bin/env python3
"""The figures of proofs/glaze-strong.md: the loop with one write, the share of attempts in reach, and the price of each reading.
Run: python3 glaze_strong.py   (from code/calc/variants; needs numpy, scipy; about two minutes)

Rows come from code/glaze/core/src/params.rs and Table 1 of specs/glaze-centred.md, and the ends of the shells and the
comb from code/glaze/core/src/tables.rs. A cheater's largest score is -B^2/2 + 0.004 + Y(beta B u) + Y(G), as in Lemma 3
of proofs/glaze.md with the margin of the range. Its distribution is put on a grid by splitting each mass between the two
neighbouring points, which keeps the mean and is larger in convex order.
Controls: with no cheater the share in reach is C' exp(-Lambda), the grid gives the closed mean of the exponential, and
the best of one block gives the mean.
"""
import math
import os
import re

import numpy as np
from scipy.special import betainc, erfc, ndtr

import _glaze_rows as gr

HERE = os.path.dirname(os.path.abspath(__file__))
read = lambda *p: open(os.path.join(HERE, "..", "..", *p)).read()
table = lambda name: np.array([int(x) for x in re.search(r"pub const %s: \[\w+; \d+\] = \[(.*?)\];" % name, read("glaze", "core", "src", "tables.rs"), re.S).group(1).replace(",", " ").split()])
LN2, Q, W, BETA, STEP, SMOOTH = math.log(2), gr.Q, 3.5, 1 + 5 / 2 ** 12, 0.002, 2.0 ** -109
LOW, HIGH, EPS = table("LOW") / 1024, table("HIGH") / 1024, np.sort(table("COMB") * LN2 / (3 * 2 ** 37))
CHANCE = np.array([1 / 32] * 31 + [1 / 1024] * 32)
assert len(LOW) == len(HIGH) == len(CHANCE)
C_SUP = 1.0041  # C' of proofs/glaze.md, which bounds the value on the comb
assert float(np.max(np.exp(EPS) * np.array([(128 - j) / 256 + 0.5 for j in range(128)]))) < C_SUP
lg = math.log2
up = lambda x, d=2: math.ceil(x * 10 ** d) / 10 ** d


def rows():
    """(name, format, T, N, signers, dev1, B, level, chain, attempts in a block)"""
    out, num = [], lambda s: [int(x.replace("_", "")) for x in s.split(",")]
    for s in re.findall(r"\n    row65\(([^)]*)\)", gr.PARAMS):
        t, n, d1, _, b, lv, ch, kb = num(s)
        out.append(("65, %d of %d" % (t, n), 65, t, n, t, d1, 10 * b, 10 * lv, ch, kb))
    for s in re.findall(r"\n    row65_cells11\(([^)]*)\)", gr.PARAMS):
        t, n, a, d1, _, b, lv, ch, kb = num(s)
        out.append(("65, %d of %d, %d sign, 11 bits" % (t, n, a), 65, t, n, a, d1, b, lv, ch, kb))
    for w, s in re.findall(r"\n    row87\((\w+), ([^)]*)\)", gr.PARAMS):
        t, n, a, d1, _, b, lv, ch, kb = num(s)
        out.append(("87 %s, %d of %d, %d sign" % ("(1, 1)" if "ONE" in w else "(1, 0.663)", t, n, a), 87, t, n, a, d1, b, lv, ch, kb))
    fmt = None
    for line in read("..", "specs", "glaze-centred.md").split("\n"):
        c = [x.strip() for x in line.split("|")[1:-1]]
        if len(c) == 12 and c[0].isdigit() and int(c[0]) < 100:
            fmt = int(c[1][:2]) if c[1] else fmt
            t, n = map(int, c[2].split(" of "))
            a, d1, _, _, b, lv, ch, kb, _ = [int(x.replace(",", "")) for x in c[3:]]
            out.append(("centred row %s, %d of %d, %d sign" % (c[0], t, n, a), fmt, t, n, a, d1, b, lv, ch, kb))
    return out


ROWS = rows()
assert len(ROWS) == 31 + 28
big_b = lambda b: gr.Row(gr.F65, gr.WIDE, 2, 2, 2, 1, 1, b, 0, 0, 10).big_b

print("1. The loops, at Q_a = 2^72")
g0 = min((1 - 1 / Q) ** n for n in (1536, 2048))
kept, p0 = g0 / 65 * (1 - SMOOTH), g0 / 1024
rounds = 2.0 ** 83 + 2.0 ** 18
print("   a round of the plain loop is kept with chance 2^%.3f or more, over the 2^%.3f of the pick loop" % (lg(kept), lg(p0)))
assert kept > p0 and 128 * 2 ** 18 + 32 * 128 <= 2 ** 26 and 128 * 2 ** 11 == 2 ** 18
print("   rounds 2^%.3f; discarded rounds 2^%.1f; equal marks 2^%d on ML-DSA-65 and 2^%d on ML-DSA-87" % (lg(rounds), lg(rounds) - 5000, 2 * 78 - 385, 2 * 78 - 513))
mass = lg(rounds + 81 * 2.0 ** 72) - 5000 + 1e-9
roots = (1 + (512 + lg(rounds) - 5000 + 1e-9) / 2, (257 + mass) / 2, (258 + mass) / 2)
print("   roots of the two quantum steps and of their added parts: 2^%.1f, 2^%.1f, 2^%.1f" % roots)
assert lg(rounds) - 5000 < -4900 and roots[0] < -2201 and max(roots[1:]) < -2300
move = max(HIGH[-1] * BETA * big_b(r[6]) * (2 ** -17.1 + 2 ** -16.2) for r in ROWS)
print("   the rounded rotation in place of the Haar matrix moves a largest or least score by %.2e nat at most" % move)
assert move < 1e-4


def on_grid(x, w, lo, size):
    j = (x - lo) / STEP
    i = np.floor(j).astype(int)
    return np.bincount(i, w * (i + 1 - j), size) + np.bincount(i + 1, w * (j - i), size)


EDGE = np.linspace(0, 0.75, 30001)
TAIL = 0.5 * betainc(128, 0.5, 1 - EDGE ** 2)  # the chance that u passes an edge
MASS = TAIL[:-1] - TAIL[1:]


def cheater(b):
    """The least point and the masses of one cheater's largest score, for |u| <= 0.75; a cell counts at its larger end."""
    n = int(HIGH[-1] * BETA * b * 0.75 / STEP) + 3
    y = sum(c * (on_grid(qh * BETA * b * EDGE[1:], MASS, -n * STEP, 2 * n + 1) + on_grid(-ql * BETA * b * EDGE[:-1], MASS, -n * STEP, 2 * n + 1)) for c, ql, qh in zip(CHANCE, LOW, HIGH))
    z = np.linspace(0, 40, 4001)
    m, sg = ndtr(-z[:-1]) - ndtr(-z[1:]), math.sqrt(math.pi / 2) * BETA * b * 2.0 ** -14
    g = on_grid(HIGH[-1] * sg * z[1:], m, -8 * STEP, 17) + on_grid(-LOW[0] * sg * z[:-1], m, -8 * STEP, 17)
    return -(n + 8) * STEP - b * b / 2 + 0.004, np.convolve(y, g)


def sums(row):
    """For each count c of cheaters that a set can hold, the points and masses of the sum of their largest scores."""
    _, _, t, n, a, _, b, *_ = row
    lo1, one = cheater(big_b(b))
    lo, dist, out = 0.0, np.ones(1), {}
    for c in range(t):
        if a - c <= min(a, n - t + 1):
            out[c] = (lo + STEP * np.arange(len(dist)), dist)
        lo, dist = lo + lo1, np.convolve(dist, one)
        keep = np.nonzero(dist > 2.0 ** -400)[0]
        lo, dist = lo + STEP * keep[0], dist[keep[0]:keep[-1] + 1]
    return out


WIDE = (1 + 1e-5) * (1 + 25 * 2.0 ** -67)
reach = lambda x, dist, level: WIDE * C_SUP * float((dist * np.exp(x - level)).sum())


def best(x, dist, level, size, blocks, c, tries=np.geomspace(0.02, 60, 200)):
    """A bound on the mean number in reach in the best of so many blocks, by the convex majorant of exp(t min(1, g))."""
    x0, out = level - math.log(WIDE * C_SUP), []
    for t in tries:
        f = np.where(x < x0, np.expm1(t * np.exp(np.minimum(x - x0, 0))), math.exp(t) * (1 + t * (x - x0)) - 1)
        far = c * 2 * TAIL[-1] * math.exp(t) * (1 + 100 * t)
        out.append((math.log(blocks) + size * math.log1p(WIDE * (float((dist * f).sum()) + far))) / t)
    return min(min(out), size)


print("2. C' = %.4f. Row | share that passes if all follow the steps | share in reach, at most | ratio | K_b | mean in reach: a block named before the toss; the best of 2^20; of 2^60 | bits of S" % C_SUP)
SHOWN = ("65, 5 of 7", "65, 7 of 10", "65, 11 of 15", "65, 14 of 20", "65, 8 of 8", "65, 20 of 20", "87 (1, 0.663), 17 of 25, 17 sign", "centred row 12, 17 of 25, 17 sign")
ratios, means, picked = [], [], []
for row in ROWS:
    name, _, t, n, a, _, b, level, chain, kb = row
    level, s = level / 1000, sums(row)
    p = max(reach(x, dist, level) for x, dist in s.values())
    passes = math.exp(-level) * (1 - math.exp(-W))
    ratios.append(p / passes)
    means.append(p * kb)
    picked.append(max(best(x, dist, level, kb, 2.0 ** 60, c, np.geomspace(1, 60, 30)) for c, (x, dist) in s.items()))
    assert a > n - t + 1
    if name in SHOWN:
        many = [max(best(x, dist, level, kb, m, c) for c, (x, dist) in s.items()) for m in (1, 2.0 ** 20, 2.0 ** 60)]
        print("   %s | %.4f | %.4f | %.3f | %d | %.2f; %.2f; %.2f | %d" % (name, passes, up(p, 4), p / passes, kb, up(p * kb), up(many[1]), up(many[2]), chain))
        assert 0.99 * p * kb < many[0] < 1.03 * p * kb < many[1] < many[2] <= kb
print("   over all %d rows: ratio %.3f to %.3f; mean in reach %.2f to %.2f, and at most %.2f in the best of 2^60 blocks; K_b %d to %d; chains %d to %d; each set has more than N - T + 1 members" % (
    len(ROWS), min(ratios), max(ratios), min(means), up(max(means)), up(max(picked)), min(r[9] for r in ROWS), max(r[9] for r in ROWS), min(r[8] for r in ROWS), max(r[8] for r in ROWS)))
x, w = np.polynomial.legendre.leggauss(400)
u, b = 0.5 * (x + 1), big_b(1570)
dens = 0.5 * w * np.exp(math.lgamma(128.5) - math.lgamma(128) - 0.5 * math.log(math.pi) + 127 * np.log1p(-u * u))
closed = sum(c * float(dens @ (np.exp(qh * BETA * b * u) + np.exp(-ql * BETA * b * u))) for c, ql, qh in zip(CHANCE, LOW, HIGH)) * math.exp(0.004 - b * b / 2)
lo, dist = cheater(b)
grid = float((dist * np.exp(lo + STEP * np.arange(len(dist)))).sum())
print("   controls: the mean of exp of one score at B = 0.157 is %.5f on the grid and %.5f by quadrature with no rounding term; no cheater gives the ratio %.4f" % (grid, closed, WIDE * C_SUP / (1 - math.exp(-W))))
assert closed < grid < closed * 1.0003

print("3. Bits of reading A at Q_s = 2^20, 2^30, 2^64: %s; exp(2 Q_a ln e_s) = 1 + 2^%.0f" % (", ".join("%.1f" % up(lg(2.72 * (2.0 ** k + 1)), 1) for k in (20, 30, 64)), lg(2 * 2.0 ** 72 * SMOOTH)))
assert all((1 - 1 / (m + 1)) ** m > 1 / 2.72 for m in (1, 2, 10, 1000, 10 ** 6)) and 2.72 > math.e
print("4. Factors for level 4, static with nobody corrupt; adaptive, in bits: " + "; ".join(
    "%d of %d: %.1f; %.1f" % (t, n, lg(math.comb(n, 2) / math.comb(n - t + 1, 2) if n > t else n), lg(math.comb(n, t - 1))) for t, n in ((5, 7), (7, 10), (14, 20), (17, 25), (8, 8), (20, 20))))
print("5. The chance that a shifted response passes 724,481, with normal entries of deviation dev1, 6,692 and 7 times that of the key")
KEY = {(5, 7): 82, (6, 9): 178, (7, 10): 234, (8, 12): 525, (9, 13): 671, (11, 15): 1031, (13, 19): 72, (14, 20): 72, (8, 8): 20, (12, 12): 25, (16, 16): 29, (20, 20): 32}
stop = {r[0]: lg(1280 * erfc(724481 / math.sqrt(2 * (r[5] ** 2 + 6692 ** 2 + 49 * KEY[r[2], r[3]] ** 2)))) for r in ROWS[:12]}
print("   " + "; ".join("%s: 2^%.1f" % kv for kv in stop.items()))
loss = lambda n, m: lg(-math.expm1(n * math.log1p(-m)) / m)
print("   bits lost at n = 2^12: %.1f to %.1f, where reading A pays %.1f" % (loss(2 ** 12, 2 ** max(stop.values())), loss(2 ** 12, 2 ** min(stop.values())), up(lg(2.72 * 4097), 1)))
