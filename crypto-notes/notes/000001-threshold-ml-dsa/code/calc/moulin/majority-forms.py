#!/usr/bin/env python3
"""Constants of proofs/moulin-forms-steps.md.

Run: python3 majority-forms.py        (a few seconds)
Part 1 gives the terms of steps (1) and (2) for two rounds. Part 2 gives the audit's figures, the bounds on the centre of an
attempt that is not spoiled, the chance that such an attempt signs, and the count of batches up to a signature. It takes
the figures 0.14 and 0.5908, the bounds on the centre and Lemma 2 from proofs/moulin-majority-progress.md.
"""
from fractions import Fraction
from math import ceil, comb, exp, floor, isqrt, log, log2, log10, pi, prod, sin, sqrt

from scipy.stats import binom, norm

from _moulin import FILTER, P, Q, SETS, TAU, VAR, VOID, dither_width

failed = []


def want(name, good):
    print(f"  {'pass' if good else 'FAIL'}: {name}")
    if not good:
        failed.append(name)


print("1. Two rounds")
root = isqrt(127 * FILTER)
print(f"  weights: sum of sizes at most 1 + {TAU} + {root} = {1 + TAU + root}, sum of squares at most {1 + TAU + FILTER}, a quarter of it {(1 + TAU + FILTER) // 4}")
primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
want("the twelve least primes have a product over P/4", 4 * prod(primes) > P)
true_p, true_q = Fraction(384 * 32, P**8), Fraction(1536 * 32, Q**16)
print(f"  true openings: 2^{log2(true_p):.2f} modulo P, 2^{log2(true_q):.2f} modulo q")
want("these lie under 2^-337 and 2^-352", true_p < Fraction(1, 2**337) and true_q < Fraction(1, 2**352))
first = Fraction(1, 2**130) + Fraction(11, 2**135) + Fraction(1, 2**337) + Fraction(1, 2**352)
print(f"  link, fit in eleven fields and true openings: 2^{log2(first):.3f}")
want("the sum lies under 2^-129.5", first**2 < Fraction(1, 2**259))
more = 399 * 32 + 768 + 24 + 16
want(f"{more} more values in the check: 2^22.1 + {more} is under P^8 / 2^329", 2**22.1 + more < P**8 / 2**329)
print(f"  hidden values: five elements 2^{5 * log2(P):.1f}, six 2^{6 * log2(P):.1f}, twelve 2^{12 * log2(P):.1f}")
print(f"  64 seeds: 2^{6 - 5 * log2(P):.1f} and 2^{6 - 6 * log2(P):.1f}; with one lock 2^{log2(2.0**-256 + 64 / P**6):.1f};"
      f" equal seeds 2^{log2(2**10 / 93 / P**5):.1f} and 2^{log2(2**10 / 93 / P**6):.2f}")
want("primes with a product of 2^34 or more sum to over 93", min(k * 2 ** (34 / k) for k in range(1, 12)) > 93)
short = 2.0**-200 + 2**10 / 93 / P**5 + 2.0**-426 + 2.0**-314 + 2.0**-980
long = 2.0**-256 + 64 / P**6 + 2**10 / 93 / P**6 + 2.0**-426 + 2.0**-259 + 2.0**-980
print(f"  third term for each call: 2^{log2(short):.2f} at labels of 200 bits, 2^{log2(long):.2f} at labels of 256")
want("these lie under 2^-199 and 2^-254", short < 2.0**-199 and long < 2.0**-254)


def link(f, attempts, m):
    cap = 11 * 384 * attempts // 20
    v = isqrt(46788 * cap * P * P // 1000) + 32 * m
    return v, 61 * (f + 1) * v // 10


room = min(Fraction(P * m, 2 * (f + 1) * (2 * (w - v) + P + m))
           for f in range(1, 64) for k in range(4, 33, 4) for m in (2**34, P // 4) for v, w in [link(f, k, m)])
want(f"PM/2 is 2^{log2(room):.1f} times B_e P + (f + 1)(P + M) or more, which is over 2^8, for f up to 63", room > 256)

print("2. The audit")
bound = lambda audited, f: sqrt(16.054 * 2816 * audited * (2 * f + 1))


def row_passes(b):
    n, t = int(Q // (4 * b)), pi * b / Q
    peak = (sin(n * t) / sin(t)) ** 2 / n
    return (1 + 2 * sum((1 - j / n) * exp(-32 * (pi * j * b / Q) ** 2) for j in range(1, n))) / peak


closed = lambda x: (0.0871 + x) / (0.2026 - 0.811 * x)
area = 1 / sqrt(32 * pi) - (1 - exp(-2 * pi**2)) / (8 * pi**2)
want(f"B_a / q is at most {bound(60, 63) / Q:.5f}, at 60 audited pairs and f = 63, which is under 1/400", bound(60, 63) / Q < 1 / 400)
want(f"twice the integral under the kernel's mean is at most {area:.5f}, and 2/pi^2 and 8/pi^2 round to 0.2026 and 0.811 on the safe side",
     area < 0.0871 and 2 / pi**2 > 0.2026 and 8 / pi**2 < 0.811)
want(f"the closed form for one row is {closed(1 / 400):.4f} at 1/400, under 0.45", closed(1 / 400) < 0.45)
rows = [(row_passes(b), closed(b / Q)) for f in range(1, 64) for a in range(4, 61) for b in [bound(a, f)]]
want(f"the sum itself lies under the closed form for 4 to 60 audited pairs, and is at most {max(x for x, _ in rows):.4f}",
     all(x < y for x, y in rows))
want(f"40 rows give a false alarm with chance at most 2^{log2(80) - 2 * 16.054 / log(2):.5f}", 80 * exp(-2 * 16.054) < 2.0**-40)
print(f"  rounding sets of 17 among 25 members: 2^{log2(comb(25, 17)):.2f}")
for k in (4, 8, 12, 16, 32):
    a = max(4, k // 4)
    print(f"  {k} attempts, {a} audited: all {k} spoiled candidates escape with 2^{-log2(comb(k + a, a)):.1f}")

E1, E2 = dither_width("small")
WIDTH = sqrt((1 - 1 / P) ** 2 * VAR / (2 * SETS["small"]["g"][1]) ** 2 + E2 * E2)
FIRST, MOST, NORM, TAIL, STRETCH = 140000, 21899, 94100, 2.0**-47, 0.3203
want("the tail of the norm at t = 0.3203 is under 2^-47", exp(-768 * (STRETCH - log(1 + STRETCH))) < TAIL)
want(f"the width of the second part, {WIDTH:.1f}, is over 17278", WIDTH > 17278)
moved = sqrt(NORM**2 + 10 * sqrt(0.004) * E2 * NORM + 130**2 * 1536) + sqrt(1536) / 2
want(f"the scaled centre lies within 145200, 22700 and 2420 sqrt(1536): its norm is at most {moved:.1f}, against {2420 * sqrt(1536):.1f}",
     FIRST + 5000.5 <= 145200 and MOST + 800.5 <= 22700 and moved <= 2420 * sqrt(1536))
want("its tails leave 0.1399 of 0.14", 0.14 - 2e-7 - exp(-12.5) > 0.14 - 4e-6 > 0.1399)
lift = lambda x: 1.000001 * ((1 + 1e-6) * x + 2.0**-19.6) ** (511 / 512) + 2.0**-199
want("Lemma 2 there keeps 0.589 z - 2^-18 of the chance 0.5908 z, by the tangent and on a grid",
     0.5908 * 511 / 512 > 0.589 and 1.000001 * (1 + 1e-6 + 2.0**-19.6) - 1 + 2.0**-199 < 2.0**-18
     and all(1 - lift(1 - 0.5908 * z) > 0.589 * z - 2.0**-18 for z in (i / 10**5 for i in range(14001))))
want("void attempts have chance under 0.0041, and the three factors keep 0.9958 of a chance of 2^-20 or more",
     VOID < 0.0041 and (1 - 2.0**-22) * (1 - 0.0041) * (1 - 2.0**-54) > 0.9958)
want("the terms for each batch sum to under 2^-39, also with 64 pairs and no term for false alarms",
     120 * TAIL + 2.0**-40 + 259 / P**8 < 2.0**-39 and 192 * TAIL + 2.0**-329 < 2.0**-39)


def centre(f, audited):
    """Bounds on the remaining dithers, the error and the residues: both largest coefficients and the norm of the second part."""
    share, b = 1.0051 * f / (f + 1), bound(audited, f)
    reach = lambda n: sqrt(2 * share * log(2 * n / TAIL))
    top, size = 2 * b + 2 * f + 1, 8 * b + (sqrt(2816) + sqrt(1536)) * (f + 0.5)
    return E1 * reach(1280) + top, E2 * reach(1536) + top, E2 * sqrt(1536 * share * (1 + STRETCH)) + size


def signs(f, audited):
    one, two, size = centre(f, audited)
    assert one <= FIRST
    shift = (1 - min(1, MOST / two, NORM / size)) * size / 17278
    return shift, 0.589 * norm.cdf(norm.ppf(0.1399) - shift) - 2.0**-18


def down(x):
    """x rounded down to two digits."""
    scale = 10 ** (1 - floor(log10(x)))
    return floor(x * scale) / scale


def batches(lost, chance):
    rest = comb(lost + 2, 2) / comb(40, 8) ** 2 + (lost + 1) * 2.0**-40
    over = lambda n: binom.cdf(lost + 1, n, 0.9958 * chance) + rest + n * 2.0**-39 >= 2.0**-20
    high = next(n for n in range(64, 2**19, 64) if not over(n))
    return next(n for n in range(high - 63, high + 1) if not over(n))


print(f"  the three bounds hold for 40 candidates but for 2^{log2(120 * TAIL):.1f}, and for 64 but for 2^{log2(192 * TAIL):.1f}")
for f in (1, 3, 8, 16, 33, 42):
    one, two, size = centre(f, 8)
    shift, x = signs(f, 8)
    print(f"  f = {f}: B_a {bound(8, f):.0f}; bounds {ceil(one)}, {ceil(two)}, {ceil(size)}; shift {shift:.2f}; signs with {down(x):g};"
          f" 2^-20 after {batches(f, down(x))} batches")
least = min(signs(f, a)[1] for f in range(1, 64) for a in range(4, 9))
want(f"with 4 to 8 audited the bound is over 2^-15 for each f up to 63: its least value is {down(least):g}", least > 2.0**-15)
want("the first part stays under 116000 with 8 audited, and under 130000 with 32",
     max(centre(f, 8)[0] for f in range(1, 64)) < 116000 and max(centre(f, 32)[0] for f in range(1, 64)) < 130000)
print(f"  with 32 audited: {down(signs(1, 32)[1]):g} at f = 1, {down(signs(3, 32)[1]):g} at f = 3, {down(signs(8, 32)[1]):g} at f = 8,"
      f" positive up to f = {max(f for f in range(1, 64) if signs(f, 32)[1] > 0)}")
want("control: an error of four times the norm voids the bound at f = 8", signs(8, 128)[1] < 0)
if failed:
    raise SystemExit("a check failed")
