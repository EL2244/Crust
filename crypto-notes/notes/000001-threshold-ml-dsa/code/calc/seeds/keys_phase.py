#!/usr/bin/env python3
# python3 calc/seeds/keys_phase.py
# The constants of proofs/varve-keys-phase.md: the term Jam, the longest frame of a batch, counts of posts, and what one
# scaled sign does to a key. Failure rates count all terms of the decryption noise as independent.
import os, sys
sys.dont_write_bytecode = True
sys.path = [p for p in sys.path if os.path.abspath(p or ".") != os.path.dirname(os.path.abspath(__file__))]  # numbers.py beside this file would hide the standard module
from itertools import product
from math import ceil, log2

Q = 3329
up = lambda x: f"2^{ceil(10 * x - 1e-9) / 10:.1f}"

print("Jam, Q_h^2 2^-174.8 / 2: " + "; ".join(f"{up(2 * h - 1 - 174.8)} at 2^{h} calls" for h in (64, 80)))

packed = lambda n: n + -(-n // 2)
keys, longest = 2**14, 0
for n in range(4, 129):
    f = (n - 1) // 3
    width = -(-8224 * keys // (f + 1))
    for d in range(n - f, n + 1):  # active parties; with 2f + 1 of them all receivers are streamed for the zeros
        zeros = packed(-(-8224 * keys // (d - f)) + 36) if d > 2 * f + 1 else 0
        longest = max(longest, 1568 + packed(-(-8268 * keys // (d - f)) + 36) + zeros)
    longest = max(longest, 2 + 48 + packed(width), 2 + 48 * n + packed(36 * (3 * f + 1)), 2 + packed(44 * keys))
print(f"the longest head or part of an honest post in a batch: {longest:,} bytes, against 2^32 = 4,294,967,296")

for n in (7, 25, 37, 100):
    f = (n - 1) // 3
    print(f"N = {n}: at most {7 * f + 10} posts on a log, {9 * f + 12} with the two rounds for parts")

half = lambda signs: sum(signs) * 1665 % Q
centred = lambda x: x - Q if x > Q // 2 else x
print("half the sum of three signs and one sign times 9:",
      sorted({centred(half((a, b, c, 9 * d))) for a, b, c, d in product((1, -1), repeat=4)}))


def dist(pairs):
    out = {}
    for x, p in pairs:
        out[x] = out.get(x, 0.0) + p
    return out


def add(a, b):
    """The distribution of a sum, with values under 2^-320 dropped."""
    lo_a, lo_b = min(a), min(b)
    xs, ys = [a.get(lo_a + i, 0.0) for i in range(max(a) - lo_a + 1)], [b.get(lo_b + i, 0.0) for i in range(max(b) - lo_b + 1)]
    out = [0.0] * (len(xs) + len(ys) - 1)
    for i, p in enumerate(xs):
        if p:
            for j, r in enumerate(ys):
                out[i + j] += p * r
    return {lo_a + lo_b + i: p for i, p in enumerate(out) if p > 2.0**-320}


def times(a, n):
    out = {0: 1.0}
    for bit in bin(n)[2:]:
        out = add(out, out)
        if bit == "1":
            out = add(out, a)
    return out


def rounding(d):
    """Decompress(Compress(x)) - x for uniform x."""
    back = lambda x: (((((x << (d + 1)) + Q) // (2 * Q)) % 2**d) * Q * 2 + 2**d) // 2 ** (d + 1)
    return dist((centred((back(x) - x) % Q), 1 / Q) for x in range(Q))


cbd = dist((a + b - c - d, 1 / 16) for a, b, c, d in product((0, 1), repeat=4))
mul = lambda a, b: dist((x * y, p * r) for x, p in a.items() for y, r in b.items())
beside = add(cbd, rounding(11))  # what a coefficient of s multiplies: e_1 and the rounding of u
rest = add(add(times(mul(cbd, cbd), 1024), times(mul(cbd, beside), 1023)), add(cbd, rounding(5)))
fails = lambda a: log2(256 * sum(p for x, p in a.items() if abs(x) >= 832))  # a bit 0 fails from 833 and -833, a bit 1 from 832 and -833
print(f"a failed decryption under a key from FIPS 203's distribution: {up(fails(add(rest, mul(cbd, beside))))}")
for s in (3, 4, 5, 6):
    print(f"  with one coefficient of s at {s} or -{s}: {up(fails(add(rest, mul({s: 1.0}, beside))))}")

norm = 255 * 4**2 + 8**2
most = max(k for k in range(129) if Q ** (2 * k) <= norm**128)
print(f"a nonzero element with coefficients in [-4, 4] and one in [-8, 8] vanishes in at most {most} of 128 quadratic factors;"
      f" a pair in range beside it: {up(2048 * log2(5) - 8 * (128 - most) * log2(Q))}")
