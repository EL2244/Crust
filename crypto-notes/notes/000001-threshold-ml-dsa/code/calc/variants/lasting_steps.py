#!/usr/bin/env python3
"""Figures of proofs/glaze-lasting-steps.md: claims on n columns, and samples on fresh secrets.
Run: python3 lasting_steps.py   (from code/calc/variants; standard library only; a few seconds)

Logarithms are base 2. Controls: counts on a small modulus, fewer columns, masses of both games of the lemma on hints, and the moment of two normals by quadrature.
"""
import sys
from collections import Counter
from fractions import Fraction as Fr
from itertools import product
from math import comb, exp, log, log1p, log2, pi, prod, sqrt

P, Q, checks = 240 * 2**13 * 8380417 + 1, 2**132 - 10239, []
def check(name, ok): checks.append(bool(ok)); print("   %-4s %s" % ("ok" if ok else "FAIL", name))
up = lambda a, b: -(-a // b)
lg = lambda x: log2(Fr(x).numerator) - log2(Fr(x).denominator)

linear = lambda n: up(2**(11 * n), Q)
poly = lambda n: 32 * prod(up(2**(11 * len(range(i, n, 5))), P) for i in range(5))
points = lambda n: max(linear(n), poly(n))
early, late = (lambda n: Fr(comb(2047 * n, 2), 63 * n)), (lambda n: Fr(comb(2047 * n, 2), 63))
lost = lambda n, f: Fr(1, 2**(5 * n)) + sum(comb(n, i) * (Fr(1, 2**(5 * (n - i))) + (f + 1) * Fr(points(n) * 2**(11 * i), 2**(11 * n))) for i in range(f + 1))

print("1. Columns | points of a linear claim less 2^(11n - 132) | log2 points of a polynomial claim | log2 of the two constants of the column test | log2 of the bound for a pair beside F = 1, 2 lost marks | log2 error of a proof, of a tossed test")
for n in range(20, 26):
    print("   %d | %d | %.2f | %.2f, %.2f | %.2f, %.2f | %.2f, %.2f" % (n, linear(n) - 2**(11 * n - 132), lg(poly(n)), lg(early(n)), lg(late(n)), lg(lost(n, 1)), lg(lost(n, 2)), log2(float(late(n)) / P**5 + 2**-195.8), lg(late(n) / Q**2)))
check("from 20 to 25 columns w' is over 131.99 and the points are under 2^(6n); at 26 they still are, and at 27 they are not", points(26) <= 2**156 and all(points(n) * 2**132 < 2**(11 * n) * Fr(1001, 1000) and points(n) <= 2**(6 * n) for n in range(20, 26)) and points(27) > 2**162)
check("22 columns keep 2^-99 at F = 1 and 24 at F = 2, and one column fewer does not", max(lost(22, 1), lost(24, 2)) < Fr(1, 2**99) < min(lost(21, 1), lost(23, 2)))
most = lambda n, b, m: max(Counter(sum(d << (b * c) for c, d in enumerate(ds)) % m for ds in product(range(-2**(b - 1), 2**(b - 1)), repeat=n)).values())
toy = [(n, b, m) for n in (2, 3, 4) for b in (2, 3) for m in (7, 13, 61, 251)]
check("on %d small cases the most points on one residue are the quotient rounded up, and with equal factors on the digits they are more" % len(toy), all(most(n, b, m) == up(2**(n * b), m) for n, b, m in toy)
      and max(Counter(sum(ds) % 61 for ds in product(range(-4, 4), repeat=3)).values()) > up(512, 61))

sm = lambda s: 2 * sum(exp(-2 * pi**2 * s * s * j * j) for j in range(1, 40))
def masses(c, s0, hard, centre):
    """The least and the largest ratio of the masses of Game II over Game I of the lemma on hints, for one coordinate, beside both bounds."""
    soft = sqrt(s0 * s0 - hard * hard); cross, r = hard * soft / s0, range(-60, 61)
    g = lambda s, m: (lambda w: {j: v / sum(w.values()) for j, v in w.items()})({j: exp(-(j - m)**2 / 2 / s / s) for j in r})
    one, h, out = {j: exp(-(j - centre)**2 / 2 / (c * s0)**2) for j in range(-60 * c, 60 * c + 1)}, g(hard, 0), []
    total = sum(one.values())
    for coset in range(c):
        b = g(soft, (centre - coset) / c)
        out += [sum(h[u] * b[z - u] for u in r if z - u in b) / c / (one[coset + c * z] / total) for z in range(-4, 5)]
    return min(out), max(out), (1 - sm(s0)) * (1 - sm(cross)) / (1 + sm(hard)) / (1 + sm(soft)), (1 + sm(cross)) * (1 + sm(s0)) / (1 - sm(soft))
cases = [masses(c, s0, h, m) for c in (1, 3) for s0, h in ((1., .9), (.8, .6), (1.5, 1.4)) for m in (0, .3, .5, 1.7)]
print("2. Hints in both directions, %d small cases: ratios from %.3f to %.3f" % (len(cases), min(a[0] for a in cases), max(a[1] for a in cases)))
check("each ratio lies between the two factors, and some ratio passes 1 on each side", all(lo <= a + 1e-12 and b <= hi + 1e-12 for a, b, lo, hi in cases) and min(a[0] for a in cases) < .99 and max(a[1] for a in cases) > 1.01)
moment = lambda al, d: sum(exp(-al * t * t / 2 + (al - 1) * t * t / 2 / (1 + d)) for t in (i / 200 for i in range(-4000, 4001))) / 200 / sqrt(2 * pi) * (1 + d)**((al - 1) / 2)
pairs = [(al, y / al) for al in (2, 16, 128) for y in (-.01, -.003, .004, .01)]
check("the moment of two normals meets its closed form, and its log over alpha stays under 0.26 alpha delta^2", all(abs(log(moment(al, d)) - (al * log1p(d) - log1p(al * d)) / 2) < 1e-9 and (al * log1p(d) - log1p(al * d)) / 2 / al <= .26 * al * d * d for al, d in pairs))

back = lambda h: max(abs(log(5 * sum(exp(-(c + 5 * j)**2 / 2 / h / h) for j in range(-99, 100)) / sum(exp(-j * j / 2 / h / h) for j in range(-499, 500)))) for c in range(5))
check("five times the mass of a class modulo 5 lies within both factors at widths 4 and 5, and it is not 1", all(1e-9 < back(h) <= log1p(sm(h)) - log1p(-sm(h / 5)) for h in (4, 5)))
print("   log2 slots, rank | tau, h, d | log2 of the tail | nat: the product of all factors, its bound iota | log2 sigma: best order, bits lost at 2^-192")
def line(n, k, tau, h, d, widths):
    N, out, most_f, most_i = 2.0**n, [], 0, 0
    for w in widths:
        s2 = 4.0**w; v2 = s2 - tau * tau * 1024 * k; s0 = (tau**-2 + (1 + d) * 1024 * k / (v2 - 6.25))**-.5; soft = sqrt(s0 * s0 - h * h); cross = h * soft / s0
        F = N * (2 * log1p(sm(2.5)) - log1p(-sm(2.5)) + 2.0**-219) + 2 * k * N * (log1p(sm(tau)) + log1p(sm(s0)) - log1p(-sm(s0)) + log1p(sm(h)) + log1p(sm(h / 5)) - log1p(-sm(h / 5)) + log1p(sm(cross)) - log1p(-sm(soft)) + log1p(sm(tau / 5)) + 2.0**-219)
        delta = 1024 * k * d * tau * tau / (s2 - 6.25); al = min(range(2, 5000), key=lambda a: .26 * N * a * delta**2 / log(2) + 192 / a)
        iota = 2 * k * N * (4 * sm(h / 5) + sm(cross) + 2 * sm(soft) + 2.0**-175)
        assert al * delta <= .01 and soft >= 1 and F <= iota
        out.append((w, al, (.26 * N * al * delta**2 + iota) / log(2) + 192 / al)); most_f, most_i = max(most_f, F), max(most_i, iota)
    tail = 7 - 2 * k * (d - log1p(d)) / log(2)
    print("   %.1f, %d | %.1f, %.1f, %.1f | %.0f | %.4f, %.4f | %s" % (n, k, tau, h, d, tail, most_f, most_i, "; ".join("%g: %d, %.2f" % o for o in out)))
    return tail, most_i, out
few = log2(9 * 45) + 44
a, b, c = line(few, 50, 8, 7.8, 2.8, (26, 27, 28)), line(80, 50, 9.3, 9.1, 2.8, (33, 34)), line(80, 50, 8, 7.8, 2.8, (33,))
check("the tails lie under 2^-200 and iota under 0.05 nat, and width 8 does not serve 2^80 slots", max(a[0], b[0]) < -200 and max(a[1], b[1]) < .05 and c[1] > 1000)
print("   log2 of the samples at the first line: %.1f; of the 2m + 1 uses of the instance: %.1f at the first line, %.0f at the second; uses and loss at the least width: %.1f and %.1f bits" % (few - 8, few - 7, 80 - 7, few - 7 + a[2][0][2], 80 - 7 + b[2][0][2]))
print("%d of %d checks hold" % (sum(checks), len(checks))); sys.exit(0 if all(checks) else 1)
