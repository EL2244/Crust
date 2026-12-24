"""One round with two nonces on majority Moulin: the widths at which the second nonce stays hidden.

Run:  python3 two_nonces_widths.py   (under a minute)

It serves the instance of the game of two coset samples in proofs/lower-bounds/coset-samples.md and ideas/test-hidden/two-nonces.md.
An answer shows z = X + g + d y, for the scaled nonce X of specs/moulin-signing.md with the noise that the rejection theorem takes,
the rest g of one honest dither, a ternary factor d of weight U and the second nonce y. The script bounds the distance of
(A, the commitment to y, z) from (uniform, uniform, z), given the other three values X of the block. The argument is a sketch.
1. For each choice of the last signs, the density of a block is a product in the basis of its mixing matrix. By Chernoff's bound it
   lies under K0 times a normal density off an event of chance e. By Markov's inequality X given the other three then has a
   density under K = K0 / e times a normal one, off a second such event.
2. By Cauchy-Schwarz four times the squared distance is at most a sum over characters, grouped by the j roots at which they are
   nonzero. Let T(j) be q^j times the chance that two draws of a polynomial of y, given z, agree at these roots. Up to j = 24 the term
   fixes X and pays K. Above, it takes X as normal and pays K^2. T(j) has the three bounds of Lemma 2 of proofs/moulin-signing.md,
   read as in one_round_widths.py, and two more: it grows with j, and for large j it is q^j over the volume of the Gaussian, since a
   nonzero vector of an ideal of norm q^j has length q^(j/256) or more (Banaszczyk's bound).
The rows of widths, K0 and the split at 24 are choices that the script tests. The aim is 2^-460, which leaves 2^-140 after a union over
2^60 attempts, 2^128 factors and 2^132 challenges. A response takes twice the dither of the set, the most that majority Moulin's
parties add (specs/moulin-majority.md, section 7.2). The checks reach the bounds on T(j), and not the factors K and K^2.
Ideal: exact Gaussians, sums over the integers read as integrals, and no rounding of X. Sums run in floating point.
The chance of the hints comes from a cubic through the sampled points of section 7 of one_round_constants.out.
"""
import re
import sys
from itertools import combinations, product
from math import comb, e, inf, log, log2, pi, sqrt
from pathlib import Path

import numpy as np
from scipy.special import logsumexp

from one_round_widths import Q, after, bad, check, lse, turn

HERE = Path(__file__).resolve().parent
SPEC = {}
exec((HERE.parent / "moulin" / "_moulin.py").read_text(), SPEC)
SETS, VAR, WT, WT2, dither_width, response_fits = (SPEC[x] for x in ("SETS", "VAR", "WT", "WT2", "dither_width", "response_fits"))

BLOCK, SHARE, SPLIT = 11264, 160, 24      # coordinates of a block; the theorem's noise has 1 / 160 of the nonce's variance
ROWS = ((31, 1.5, (12000, 826)), (31, 2, (11000, 862)), (49, 1.5, (10000, 1023)), (49, 2, (9000, 1082)), (60, 1.5, (9000, 1162)), (60, 2, (9000, 1162)))
scaled = [VAR / (2 * g) ** 2 for g in SETS["small"]["g"]]
REST = [sqrt(x * x - v / SHARE) for x, v in zip(dither_width("small"), scaled)]
first = lambda dithers: [sqrt(v + dithers * x * x) for x, v in zip(dither_width("small"), scaled)]


def off(values, chances, bits):
    """log2 of Chernoff's bound on the chance that the density of a block passes 2^bits times the normal one."""
    var = chances @ values ** 2
    u = np.arange(0, 7.2, 1 / 256) * sqrt(var)
    lp = np.array([logsumexp(np.log(chances) - (x - values) ** 2 * SHARE / (2 * var)) for x in u]) - log(2 * pi * var / SHARE) / 2
    ratio = lp + u * u / (2 * var * (1 + 1 / SHARE)) + log(2 * pi * var * (1 + 1 / SHARE)) / 2
    mass = lp + np.log(np.where(u > 0, 2, 1) * u[1])
    assert abs(logsumexp(mass)) < 1e-9
    return min(0, *(BLOCK * logsumexp(mass + t * ratio) / log(2) - t * bits for t in np.geomspace(0.1, 40, 1500)))


def tail(c, n):
    """log2 of Banaszczyk's bound on the mass off 0 of a lattice whose least length is c sqrt(n) parameters."""
    k = n * (log2(c * sqrt(2 * pi * e)) - pi * c * c * log2(e))
    return k + 1 if c > 1 / sqrt(2 * pi) and k < -1 else inf


def sums(low, high, more=True, n=256, q=Q):
    """log2 of bounds on T(j) and on T(j) - 1. low bounds the geometric mean of the deviations from below, and high each from above."""
    plus = lambda k: log2(1 + 2 ** max(k, -1000)) + 1e-9
    s, T, less = 2 * sqrt(pi) * low, [0.0], [-inf]
    for j in range(1, n + 1):
        short, long = tail(q ** (-j / n) * s / sqrt(n), n), tail(q ** (j / n) / (2 * sqrt(pi * n) * high), n) if more else inf
        T.append(min(j * log2(q / s) + 1e-9, plus(short), log2(q) + T[-1], j * log2(q) - n * log2(s) + plus(long)))
        less.append(short)
    for j in range(n - 1, 0, -1) if more else ():
        T[j] = min(T[j], T[j + 1])
    return T, [min(x, y) for x, y in zip(T, less)]


def distance(U, second, bits, rest=REST, more=True, split=SPLIT):
    """log2 of the bound on the distance, for K = 2^bits."""
    (a, _), (b, less) = (sums(after(s, g, U * U), s, more) for s, g in zip(second, rest))
    (c, _), (d, _) = (sums(after(s, g, U), s, more) for s, g in zip(second, first(1)))
    base = lambda j: log2(comb(256, j)) - 5 * j * log2(Q)
    return lse([base(j) + (bits + 5 * a[j] + log2(6) + less[j] + 5 * b[j] if j <= split else 2 * bits + 5 * c[j] + 6 * d[j]) for j in range(1, 257)]) / 2 - 1


print("1. The density of a block")
signs = 1 - 2 * (np.arange(2 ** 14)[:, None] >> np.arange(14) & 1)
values, place = np.unique(np.concatenate([signs @ WT + k * (signs @ WT2) for k in range(8)]), return_inverse=True)
chances = np.bincount(place, np.repeat([comb(7, k) / 2 ** 21 for k in range(8)], 2 ** 14))
values = values / 2
check(f"control: the entries give the variance of the specification, {BLOCK * chances @ values ** 2:,.0f}", abs(BLOCK * chances @ values ** 2 / VAR - 1) < 1e-12)
K0 = 40
E = {k: off(values, chances, k) for k in (33, K0, 48)}
K = K0 + int(-E[K0])
print("   log2 of K0 and of e: " + "; ".join(f"{k}, {x:.1f}" for k, x in E.items()) + f". At K0 = 2^{K0}: K = 2^{K}, off events of 2^{1 - int(-E[K0])} in all")
check("control: with one sign for an entry the bound is void up to K0 = 2^30,000", off(np.array([-1.0, 1.0]), np.array([0.5, 0.5]), 30000) == 0)

print("2. Checks of the bounds on T(j)")
(a, _), (b, less) = (sums(x / sqrt(2), x / sqrt(2), False) for x in REST)
x = lse([log2(comb(256, j)) - 5 * j * log2(Q) + 5 * a[j] + min(6 * b[j], log2(6) + less[j] + 5 * b[j]) for j in range(1, 257)])
check(f"control: the three bounds give {x:.1f} for the rest of a dither, {REST[0]:,.0f} and {REST[1]:,.0f}, as moulin/proof_bounds.out prints",
      abs(x - float(re.search(r"small smoothing.*2\^(\S+)", (HERE.parent / "moulin" / "proof_bounds.out").read_text())[1])) < 0.2)
grid = np.array(list(product(range(-15, 16), repeat=4)))
at = grid @ np.array([[pow(r, i, 17) for r in (2, 8, 9, 15)] for i in range(4)]) % 17
D = turn(np.array([1, 1, 1, 0]))
S = np.linalg.inv(np.eye(4) / 1.7 ** 2 + D.T @ D / 4.0 ** 2)
weight = np.exp(-4 * pi * pi * np.einsum("ij,jk,ik->i", grid, S, grid) / 17 ** 2)
exact = [max(log2(weight[(at[:, list(J)] == 0).all(1)].sum()) for J in combinations(range(4), 4 - j)) for j in range(1, 5)]
bound, wrong = (sums(x, 1.7, True, 4, 17)[0][1:] for x in (after(1.7, 4.0, 3), 1.7))
volume = log2(17) - 4 * log2(2 * sqrt(pi) * after(1.7, 4.0, 3))
check("on Z_17[X] / (X^4 + 1) at weight 3, log2 T(j) is " + ", ".join(f"{x:.2f}" for x in exact) + ", under the bounds " + ", ".join(f"{x:.2f}" for x in bound)
      + f"; controls, the width with no leak gives {wrong[-1]:.2f} at j = 4, and the volume alone {volume:.2f} at j = 1",
      all(x <= y for x, y in zip(exact, bound)) and wrong[-1] < exact[-1] and volume < exact[0])

print("3. The rows. The first nonce with one dither has deviations %s and %s" % tuple(f"{x:,.1f}" for x in first(1)))
stored = (HERE / "one_round_constants.out").read_text()
table, size, error = (re.search(x, stored)[1] for x in (r"Pick with its filter: (.*)", r"c t_0, on (.*)", r"no filter: .*errors up to (\S+)"))
response = lambda U, ratio, second: [sqrt(f * f + ratio * U * s * s) for f, s in zip(first(2), second)]
at, hints = np.array([(float(a.replace(",", "")), float(b)) for a, b in re.findall(r"([\d,]+): ([\d.]+)", table)]).T
curve = np.poly1d(np.polyfit(at / 1e4, hints, 3))
assert abs(curve(at / 1e4) - hints).max() < 3e-4
print(f"   U; pieces over the honest ones; second nonce | log2 of the distance at K = 2^{K0} and 2^{K}, and at 2^{K} by the three bounds alone | least narrow part for 2^-460"
      " | least deviation given X | deviations of a response | pass after an accept")
for U, ratio, second in ROWS:
    x = distance(U, second, K)
    least = next(b for b in range(500, 2000) if distance(U, (second[0], b), K) <= -460)
    wide, narrow = response(U, ratio, second)
    check(f"{U}; {ratio}; {second[0]:,}, {second[1]:,} | {distance(U, second, K0):.1f}, {x:.1f}, {distance(U, second, K, more=False):.1f} | {least:,}"
          f" | {after(second[1], REST[1], U * U):.1f} | {wide:,.0f}, {narrow:,.0f} | {response_fits(wide) * curve(narrow / 1e4):.3f}", x <= -460 and at[0] < narrow < at[-1] + 50)
print(f"   the hints were sampled on {size}, and the line with no filter on the same draws errs by up to {error}")
good = [j for j in range(1, 200) if distance(31, ROWS[0][2], K, split=j) <= -460]
print(f"   on the first row each split from j = {good[0]} to {good[-1]} serves")
x = distance(31, (12000, 600), K), distance(31, ROWS[0][2], K, rest=(REST[0], 60)), distance(31, ROWS[0][2], K, split=4)
check("controls: a narrow part of 600 gives 2^%.0f, a narrow rest of 60 gives 2^%.0f, and a split at j = 4 gives 2^%.0f" % x, min(x) > -460)
x = [(distance(170, s, K), *response(170, 1.5, s)) for s in ((6000, 1000), (30000, 5000))]
check("control, a dense factor of weight 170: 6,000 and 1,000 give 2^{:.0f} at responses of {:,.0f} and {:,.0f}; 30,000 and 5,000 give 2^{:.0f} at {:,.0f} and {:,.0f}".format(*x[0], *x[1]),
      x[0][0] > -460 > x[1][0] and response_fits(x[1][1]) < 1e-9)
sys.exit(1 if bad else 0)
