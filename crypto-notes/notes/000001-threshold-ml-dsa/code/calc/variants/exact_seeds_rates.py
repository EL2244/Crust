"""The exact signer on seeds (proofs/yedoma.md): chances of the stages, counts per signature, slots and caps.

Run: python3 exact_seeds_rates.py

Chances are for a uniform w, which the proof allows up to its Fourier terms. Tails are exact sums. The share of passes with more
than 55 hints is the mean over 400 keys and challenges. Controls: 0.195355, 5.14 attempts, and 2^-58.075 for 28 slots on 785 values.
"""
import sys
from fractions import Fraction as Fr
from math import comb, log2

import numpy as np

from _exact_gates import NEAR, sort_counts, tail

Q, Y, G, bad = 8380417, 2**20, 523776, []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    if not holds: bad.append(name)


def lg(x): return log2(x.numerator) - log2(x.denominator)


def over(parts, j):      # the chance of more than j successes in a sum of binomials
    law = [Fr(1)] + [Fr(0)] * j
    for N, p in parts:
        b = [comb(N, i) * p**i * (1 - p)**(N - i) for i in range(j + 1)]
        law = [sum(law[i] * b[k - i] for i in range(k + 1)) for k in range(j + 1)]
    return 1 - sum(law)


def least(parts, bits):      # the least cap whose tail is under 2^-bits, from floats on the upper tail
    N = sum(a for a, _ in parts); law = np.array([1.0])
    for a, p in parts:
        k = np.arange(min(a, 700) + 1)
        law = np.convolve(law, 2.0**(np.array([log2(comb(a, int(i))) for i in k]) + k * log2(p) + (a - k) * log2(1 - p)))[:701]
    up = np.cumsum(law[::-1])[::-1]
    return next(j for j in range(len(up) - 1) if up[j + 1] < 2.0**-bits)


def too_many_hints(keys, rng):      # t0 uniform on its range, c with 49 signs, low parts uniform among those that pass
    out = []
    for _ in range(keys):
        t0 = rng.integers(-4095, 4097, size=(6, 256)); e = np.zeros((6, 256), dtype=np.int64)
        for i in rng.choice(256, 49, replace=False):
            r = np.roll(t0, i, axis=1); r[:, :i] *= -1; e += r * rng.choice([-1, 1])
        p, law = np.maximum(np.abs(e.ravel()) - 196, 0) / 523383, np.zeros(57); law[0] = 1
        for x in p: law[1:] = law[1:] * (1 - x) + law[:-1] * x; law[0] *= 1 - x
        out.append(1 - law[:56].sum())
    return float(np.mean(out))


low, z = (16 * 523383 / Q)**1536, (1048183 / Y)**1280
h = too_many_hints(400, np.random.default_rng(1)); p = low * z * (1 - h)
print(f"the low test passes with {low:.5f}, the test on z with {z:.5f}, both with {low * z:.6f}; over 55 hints in {100 * h:.2f}% of these")
check("both pass with 0.195355", abs(low * z - 0.195355) < 1e-6)
check("5.14 attempts", abs(1 / p - 5.14) < 0.005)
a, s2, s3 = 1 / p, low / p, low * z / p
print(f"per signature: {a:.3f} attempts, {a - s2:.3f} end at the low test, {s2:.3f} test z, {s2 - s3:.3f} end there, {s3:.4f} count hints")
for kept in (0, 2, 3, 3.5): print(f"polynomials of the nonce per signature with {kept} kept: {kept * s2 + (5 - kept) * a:.2f}")
print(f"with z tested first, {z / p:.3f} attempts would reach the second test")
print(f"a uniform residue lies in seven ranges of 2^20 with {7 * Y / Q:.5f}")
for k in (1, 2, 4, 8, 12, 16):
    w = 1 / (1 - (1 - p)**k); l = 1 - (1 - low)**k
    print(f"{k} attempts at once: {w:.2f} waves, {k * w:.2f} attempts, {l * w:.2f} waves reach z, {k * low * w:.2f} tests of z")

print("Slots: mean near places, in all and given a pass; the least number of slots for a tail, given a pass, under 2^-40, 2^-64, 2^-80, 2^-100, 2^-128")
pw, py = Fr(16 * 1024 + 1, Q), Fr(1024, Y); aw, ay = Fr(631, 523383), Fr(631, 1048183)
rows = {"low part": (1536, pw, aw), "y, 5 polynomials": (1280, py, ay), "y, 3": (768, py, ay), "y, 2": (512, py, ay)}
for name, (N, x, y) in rows.items():
    print(f"{name}: {float(N * x):.2f}, {float(N * y):.2f}; {[least([(N, float(y))], b) for b in (40, 64, 80, 100, 128)]}")
check("28 slots on 785 values: 2^%.3f" % lg(t := over([(1280, Fr(785, Y)), (1536, Fr(16 * 785 + 1, Q))], 28)), abs(lg(t) + 58.075) < 0.001)

print("Profiles: slots; log2 of the chance of an overflow, of the same given a pass (the distance from stock), and of the attempts at which the factor is 2, at 1 + d/4 and (1 + d/4)/(1 - d) for each")
for names, js in [(("low part", "y, 3", "y, 2"), x) for x in ((18, 11, 10), (24, 15, 14), (25, 16, 15), (26, 17, 15), (30, 19, 17), (33, 22, 20), (40, 27, 25))] + \
                 [(("low part", "y, 5 polynomials"), x) for x in ((18, 13), (25, 19), (26, 20), (30, 23), (40, 31))]:
    t, d = (sum(over([(rows[k][0], rows[k][c])], j) for k, j in zip(names, js)) for c in (1, 2))
    print(f"{js}: {lg(t):.1f}; {lg(d):.1f}; {log2(0.6931 * 4) - lg(d):.1f}, {log2(0.6931 / 1.25) - lg(d):.1f}")



def with_caps(parts, level):      # a union bound on an overflow of any cap of the sorting, given a pass
    d = 0.0
    for n, J in parts:
        x, p = sort_counts(n, J, level), NEAR["w" if n == 1536 else "y"]
        size = x["g"]
        for cap, m in zip(x["caps"], x["fan"]): d += n // size * tail(size, p, cap); size *= m
        d += sum(tail(n // x["fan"][-1] * (k + 1), p, cap) for k, cap in enumerate(x["late"]))
    return d


print("With all caps of the sorting: slots, level of the caps; log2 of delta; the factor at 2^64 signatures, at (1 + d/4)/(1 - d) and at 1 + d/4")
tries = 2.0**64 * a
for parts, level in ((((1536, 26), (768, 17), (512, 15)), 77), (((1536, 30), (768, 19), (512, 17)), 89), (((1536, 40), (768, 27), (512, 25)), 136), (((1536, 26), (1280, 20)), 77)):
    d = with_caps(parts, level); print([j for _, j in parts], level, f"; {log2(d):.1f}; {np.exp(1.25 * d * tries):.3f}, {np.exp(0.25 * d * tries):.3f}")
d = with_caps(((1536, 26), (768, 17), (512, 15)), 77)
check("the main slots give delta under 2^-70, a distance under 2^-70 and a factor under 1.09", low * z * d / p < 2.0**-70 and np.exp(1.25 * d * tries) < 1.09)
print(f"2^64 signatures take 2^{log2(tries):.2f} attempts; the middle term is 2^{log2(tries * (2.0**-396 + 3 * 2.0**-214 + 2 * 2.0**-191)):.1f}, and 2^{log2(tries * (2.0**-396 + 3 * 2.0**-214)):.1f} if nothing is carried")


def one_place(values, live, e, m=1021):      # what one place shows: its kind, a + e modulo m if it is live, and the count of each
    out = {}
    for a in values: k = ("live", (a + e) % m) if live(a) else ("other", a); out[k] = out.get(k, 0) + 1
    return out


near = list(range(-512, 512)); same = lambda v, live: all(one_place(v, live, e) == one_place(v, live, 0) for e in range(-196, 197))
check("a zone of 1,021 values shows the same for each shift, at each start from -512 to -509", all(same(near, lambda a: s <= a < s + 1021) for s in range(-512, -508)))
check("control: all 1,024 values, or a lone point inside the zone, do not", not same(near, lambda a: True) and not same(near + [0], lambda a: -510 <= a <= 510))
check("modulo 1,021 the test is the test on integers", all((((a + e + 196) % 1021) < 393) == (abs(a + e) <= 196) for a in range(-512, 513) for e in range(-196, 197)))

print("Places in doubt for a sum of P masks of b bits: mean; caps for tails under 2^-40, 2^-70, 2^-128")
for b in (9, 10):
    for P in (2, 3, 5, 7, 9, 13):
        x, y, yy = P * (2**b - 1) / 523383, 16 * (395 + 2 * P * (2**b - 1)) / Q, 2 * P * (2**b - 1) / 523383
        print(f"b = {b}, P = {P}: hints {1536 * x:.1f}; {[least([(1536, x)], t) for t in (40, 70, 128)]}. Band in each attempt {1536 * y:.1f}; given a pass {[least([(1536, yy)], t) for t in (40, 70, 128)]}")
for b, K in ((10, 200),): print(f"strong form, b = {b}, {K} masks open: log2 of the guess over L is {1536 * log2(16 * (G + 2**b) / 2**b) + K * b - 25600:.0f}")
sys.exit(1 if bad else 0)
