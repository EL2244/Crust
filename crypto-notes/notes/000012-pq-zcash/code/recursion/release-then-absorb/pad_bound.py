#!/usr/bin/env python3
"""The constants in the proof of Lemma (a pad is found), in Appendix B. The output is in pad_bound.out.

A triple (t, f, l) holds a block's mean trace, mean squared Frobenius norm and largest operator norm.
The caps of hypothesis (iii) are inputs, as are the failure probabilities allowed to the five events."""

from cmath import exp
from math import ceil, log, pi, sqrt

n, N = 2**11, 2**17
U = 5461 * N
BETA2 = 2**42 - 1 + 5 * 2**37
CHILD, SET, SMALL = (7, 6.02, 6.45, 1.84), (2, 1.97, 1.98, 1.17), (5, 4, 4, 1)  # columns, then the triple
ALLOWED = 0.1295, 0.0199, 0.2698, 0.0699, 0.0099
assert sum(ALLOWED) + 2**-110 < 0.5


def moment(cells, k):
    return sum(c**k for c in cells) / len(cells)


# A uniform element has 31 byte cells and a top cell.
cells = 31 * [range(-128, 128)] + [range(64)]
V = sum(moment(c, 2) - moment(c, 1) ** 2 for c in cells) / (32 * 5461)
var_square = sum(moment(c, 4) - moment(c, 2) ** 2 for c in cells)
roots = [exp(1j * pi * (2 * k + 1) / 64) for k in range(32)]
g = [n * abs(sum(moment(c, 1) * w**j for j, c in enumerate(2 * cells))) ** 2 / U for w in roots]
MEAN = sum(g) / 32, sqrt(sum(x * x for x in g) / 32), max(g)
print('V %.5f, variance of a squared element %.4g' % (V, var_square))
print('mean of one column: t %.6f, sqrt f %.6f, l %.6f' % MEAN)


def all_columns(blocks, m, show=False):
    """The triple of all columns, outside the five events, for m padded columns beside the given blocks."""
    ty = sum(1.001 * b[1] for b in blocks)
    fy = sum(sqrt(1.001 * b[2]) for b in blocks)
    ly = sum(1.001 * b[3] for b in blocks)
    rms = sum(sqrt(b[0] * 1.001 * b[2]) for b in blocks)
    tm, fm, lm = (m * x for x in MEAN)
    s1 = 32 * ((2 * m**3 + m) / n**2 + (105 * m**4 + m) / n**3) / ALLOWED[0]
    s2 = 32 * V**2 * (m * m + m) * fm**2 / n**2 / ALLOWED[1]
    s3 = 32 * V**2 * (m * m * fy**2 + m * rms**2) / n**2 / ALLOWED[2]
    t0 = m * V + tm + sqrt(4096 * m * var_square / ALLOWED[3]) / U
    mu = 8192 * m / 255
    nu = ceil(mu + ((3 * mu * mu + mu) / ALLOWED[4]) ** 0.25) - 1
    e = sqrt(4096 * nu / U)
    lz = V * (1 + s1**0.25) + 2 * s2**0.25 + lm
    fz = 2 * V * t0 - m * V * V + (V * (m * s1 / 32) ** 0.25 + 2 * (s2 / 32) ** 0.25 + fm) ** 2
    tp, fp, lp = t0 + e * e, (fz**0.25 + e) ** 4, (sqrt(lz) + e) ** 2
    op = s3**0.25 + sqrt(ly) * (sqrt(lm) + e)
    fro = (m * s3 / 32) ** 0.25 + sqrt(ly) * (sqrt(tm) + e)
    if show:
        print('Y: t %.3f, sqrt f %.3f, l %.3f, root mean square trace %.3f' % (ty, fy, ly, rms))
        print('s1 %.4f, s2 %.3e, s3 %.4f, t0 %.4f, nu %d, e %.5f' % (s1, s2, s3, t0, nu, e))
        print('Z + M: f %.3f, l %.4f' % (fz, lz))
        print('padded block: t %.3f, f %.3f, l %.3f' % (tp, fp, lp))
        print('cross block: operator norm %.3f, Frobenius norm %.3f' % (op, fro))
    return ty + tp, fy**2 + fp + 2 * fro**2, (ly + lp) / 2 + sqrt((ly - lp) ** 2 / 4 + op**2)


def test_ratio(t, f, l, steps=2000):
    """The largest squared left side of the test, over beta_z^2, on intervals of the computed value l'."""
    x, top, worst = 140 * log(2), max(4, 1.001 * 24 ** (1 / 256) * l), 0
    grid = [(i / 200, (-log(1 - i / 200) - i / 200) / (2 * (i / 200) ** 2)) for i in range(1, 200)]
    for j in range(steps):
        lo, hi = top * j / steps, top * (j + 1) / steps
        T = 64 * 1.001 * min(t, 24 * hi) + 0.14
        F = 8 * 1.001 * sqrt(min(f, 24 * hi * hi)) + 0.1
        tail = min(2 * x * (hi + 0.07) / u + 2 * u * F * F * psi / (lo + 0.07) for u, psi in grid)
        worst = max(worst, (sqrt(2 * U * (T + tail)) + 6 * sqrt(N)) ** 2 / BETA2)
    return worst


all_columns([CHILD, SET, CHILD], 10, show=True)
for blocks, most in ([CHILD, SET, CHILD], 10), ([CHILD, SET, SMALL], 11), ([SMALL, SET, SMALL], 12):
    t, f, l = map(max, zip(*(all_columns(blocks, m) for m in range(1, most + 1))))
    print('all columns, m <= %d: t %.3f, sqrt f %.3f, l %.3f' % (most, t, sqrt(f), l))
print('squared left side of the test over beta_z^2: %.4f' % test_ratio(23.83, 7.47**2, 5.40))
