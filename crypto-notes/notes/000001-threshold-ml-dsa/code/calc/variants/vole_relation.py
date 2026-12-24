#!/usr/bin/env python3
# The relation at degree 19 in proofs/glaze-vole.md: no wrap (Lemma P1), the margin of Glaze's Lemma 3, the chance that an honest witness fails,
# and what free places in a tree of leaves would give. The bound on the slack is that of "Fixed point" in proofs/glaze.md, run on both scales.
# Run: python3 vole_relation.py   (needs mpmath, numpy, scipy; about a minute)
import math
from fractions import Fraction
import numpy as np
from mpmath import mp, mpf, exp, gammainc, log, loggamma
from scipy.stats import chi, norm

mp.dps = 30
P, U, D, NORM, TOP = 240 * 8380417 * 2 ** 13 + 1, math.log(2) / (3 * 2 ** 37), 19 ** 5, 4101, 56000
half = lambda x: (x - 1) // 2
lo, hi = chi.ppf(2.0 ** -78, 257), chi.isf(2.0 ** -78, 257)
HI, OP = math.ceil(hi * 1024), Fraction(1016, 1000) * 2 ** 14
m0 = lambda B: math.ceil(6 * D * B / (TOP * math.log(2)))

print("1. No wrap, as shares of P")
print("   ends of the radius %.3f and %.3f; lowest shell %d wide, highest %d; three digits hold %d; control, a lower end of zero: %d"
      % (lo, hi, math.ceil(chi.ppf(1 / 32, 257) * 1024) - math.floor(lo * 1024), HI - math.floor(chi.isf(1 / 1024, 257) * 1024), 19 ** 3 - 1, math.ceil(chi.ppf(1 / 32, 257) * 1024)))
k0, k1 = 2 * 19 ** 3 - 1, half(11 * 11 * 9)
print("   norm of a %.4f; norm of k %.4f (tau 49), %.4f (tau 60)" % ((257 * half(19 ** 3) ** 2 + NORM ** 2 + 19 ** 4) / P,
      *[(256 * (k0 + t * k1) ** 2 + 19 ** 8 + 19 ** 4 + TOP ** 2) / P for t in (49, 60)]))
cut = lambda d: float(TOP * OP * NORM + D * half(19 ** d) + half(D)) / P
print("   operator norm %.4f 2^14; cut %.4f; m0 r n1 %.4f at B = 0.16; control, six digits on n1: %.2f, so a wrap is possible"
      % (1 + 2.0 ** -16 + 257 / 2 ** 14, cut(5), m0(0.16) * HI * half(D) / P, cut(6)))
SLACK = half(19 ** 7) + 2 * 847257545
move, haar = m0(0.16) * HI * U / 2, HI / 1024 * 0.16 * NORM / 4096 * (2 ** -17.1 + 2 ** -16.2)
print("2. The margin: slack %d units, %.6f nat; remainder %.2e; rotation %.2e at B = 0.16; sum %.6f against 0.0038: %s; control, a slack of 0.00375: %s"
      % (SLACK, SLACK * U, move, haar, SLACK * U + move + haar, *["holds" if s + move + haar <= 0.0038 else "fails" for s in (SLACK * U, 0.00375)]))

edges = [mpf(lo)] + [mpf(x) / 64 for x in range(int(lo * 64) + 1, int(hi * 64) + 1)] + [mpf(hi)]
upper = [gammainc(mpf(257) / 2, r * r / 2, mp.inf, regularized=True) for r in edges]
bins = [(float(edges[i + 1]), upper[i] - upper[i + 1]) for i in range(len(edges) - 1)]
A_MAX, BIAS, Y = 4096 + math.sqrt(257) / 2, 0.227, 160     # the means of the rounded matrix lie within BIAS of 2^14 times the rotation (Lemma R gives 0.218)


def fail(B, s, m, slack):
    """log2 of Chernoff's bound on the chance that the gap between the sent and the proved score passes the slack."""
    t, acc = slack - m * HI * U / 2 - 2.0 ** -29 - U, mpf(0)
    for r, mass in bins:
        r2 = r + 2.0 ** -11
        se = r2 * B * 2.0 ** -12 * (1 + BIAS * 2.0 ** -14) / math.sqrt(12)          # the rounding of the direction
        sa = (B * 2.0 ** -11 + r / s + BIAS * r2 * B * 2.0 ** -14) / math.sqrt(257)   # terms linear in the direction
        rest = (r2 * B * A_MAX * 2.0 ** -26) ** 2 / 4 + 2.0 ** -28                   # the rounding of the rotation, the dither
        best = 0.0
        for step in range(1, 81):
            y = Y * step / 80
            lam, x = y / ((se + sa) * math.sqrt(12)), y / (2 * math.sqrt(257))
            best = min(best, se / (se + sa) * 257 * math.log(math.sinh(x) / x) + lam * lam * (sa * (se + sa) + rest) / 2 - lam * t)
        acc += mass * exp(best)
    return float(log(2 * acc, 2))


def tail(x):
    """log2 of a bound on the chance that one coordinate of a uniform unit vector of R^257 passes x in size."""
    x = mpf(x)
    return float(log(2 * exp(loggamma(mpf(257) / 2) - loggamma(mpf(128)) - log(mp.pi) / 2 + 128 * log(1 - x * x)) / (256 * x), 2))


print("3. An honest witness out of range, log2")
print("   an entry of a past 3,429: %.1f; n1: %.1f; the lower end of the norm of a, %.1f, lies under the least norm %.1f"
      % (tail(3429.5 / 4096) + math.log2(257), tail((half(D) * D / float(TOP * OP) - math.sqrt(257) / 2) / 4096), math.sqrt(NORM ** 2 - 19 ** 4 + 1), 4096 - math.sqrt(257) / 2))
print("   the slack: B | Glaze's scale (its proof prints -165.8 at 0.157) | this scale | control, a slack of 0.0033 on this scale")
for B in (0.089, 0.091, 0.103, 0.104, 0.110, 0.116, 0.119, 0.125, 0.126, 0.136, 0.138, 0.152, 0.1533, 0.157, 0.1577):
    mg, mv = math.ceil(70.2 * B), m0(B)
    sg, sv = 9 ** 6 * 6 / (mg * math.log(2)), 6 * D / (mv * math.log(2))
    f = fail(B, sv, mv, SLACK * U)
    print("   %.4f | %.1f | %.1f, %s 2^-165 | %.1f" % (B, fail(B, sg, mg, 2141450960 * U), f, "under" if f < -165 else "over", fail(B, sv, mv, 0.0033)))

print("4. All leaves of a block name one attempt, and each of 16 cheaters opens its best one: share of blocks whose total passes the level")
step = 0.01
grid = np.arange(-12, 12, step)
for name, B, level, K in (("65, 17 of 25", 0.1533, 5.93, 388), ("65, 17 of 17", 0.1032, 4.038, 58), ("87, 17 of 25", 0.0806, 3.175, 25)):
    best = K * norm.pdf(grid) * norm.cdf(grid) ** (K - 1) * step
    total = norm.pdf(grid) * step
    for _ in range(16):
        total = np.convolve(total, best)
    at = np.arange(len(total)) * step + 17 * grid[0]
    edge = (level + 17 * B * B / 2) / B
    print("   %s, %d leaves: %.4f; control, one leaf: 2^%.0f" % (name, K, total[at > edge].sum(), norm.logsf(edge / math.sqrt(17)) / math.log(2)))
