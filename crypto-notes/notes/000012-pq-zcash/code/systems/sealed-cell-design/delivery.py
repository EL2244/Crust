#!/usr/bin/env python3
"""The padding code of padded ML-KEM (A.6), and the figures of D.1, D.2 and E.4."""
import random
from fractions import Fraction
from math import e, factorial, log2

Q = 3329
M = Q**5
NOISE = {-2: 1, -1: 4, 0: 6, 1: 4, 2: 1}  # ML-KEM-1024's error, in sixteenths


def compress(x, bits):
    return ((x << (bits + 1)) + Q) // (2 * Q) % (1 << bits)


PRE = [[] for _ in range(2048)]
for x in range(Q):
    PRE[compress(x, 11)].append(x)


def f(v):
    return 105 if v == 0 else 104


def s(v):
    return 0 if v == 0 else 104 * v + 1


def unc(X):
    """A 13,504-bit integer to (l, v, z)."""
    X, z = divmod(X, 2**192)
    l, v = [], []
    for _ in range(256):
        X, t = divmod(X, 2**52)
        a, e = divmod(2**52 * z + t, M)
        y, *digits = (e // Q**k % Q for k in range(5))
        l += digits
        v.append(max(y - 1, 0) // 104)
        z = f(v[-1]) * a + y - s(v[-1])
    return l, v, z


def unc_inverse(l, v, z):
    X = 0
    for i in reversed(range(256)):
        a, o = divmod(z, f(v[i]))
        e = sum(d * Q**k for k, d in enumerate([s(v[i]) + o] + l[4 * i:4 * i + 4]))
        z, t = divmod(a * M + e, 2**52)
        X = 2**52 * X + t
    assert z < 2**192
    return 2**192 * X + z


def bounds(v):
    B = [2**192]
    for vi in v:
        B.append(f(vi) * (2**52 * B[-1] // M))
    return B


def lift(u, v, beta, tau):
    l = [PRE[ui][-1 if beta >> i & 1 else 0] for i, ui in enumerate(u)]
    return l, v, tau * bounds(v)[-1] >> 448


def show(name, *values):
    print(f"{name:<60}" + "".join(f"{x:>11.2f}" for x in values))


assert all(p in ([p[0]], [p[0], p[0] + 1]) for p in PRE)
assert all(sum(compress(x, 5) == v for x in range(Q)) == f(v) for v in range(32))
rng = random.Random(0)
cases = [([u] * 1024, [v] * 256, beta, tau) for u in (0, 2047) for v in (0, 31)
         for beta in (0, 2**1024 - 1) for tau in (0, 2**448 - 1)]
cases += [([rng.randrange(2048) for _ in range(1024)], [rng.randrange(32) for _ in range(256)],
           rng.getrandbits(1024), rng.getrandbits(448)) for _ in range(100)]
assert all(unc(unc_inverse(*lift(*c))) == lift(*c) for c in cases)
strings = [0, 2**13504 - 1] + [rng.getrandbits(13504) for _ in range(100)]
assert all(unc_inverse(*unc(X)) == X for X in strings)
print(f"round trips pass on {len(cases)} lifts and {len(strings)} strings")

heavy = sum(len(p) == 2 for p in PRE)
print(f"heavy values: {heavy} of 2048 ({heavy / 2048:.1%}), with mass {2 * heavy / Q:.1%}")
top_u = top_l = top_light = 0
for x in range(Q):
    mass = {}
    for err, weight in NOISE.items():
        u = compress((x + err) % Q, 11)
        mass[u] = mass.get(u, 0) + Fraction(weight, 16)
    top_u = max(top_u, *mass.values())
    top_l = max(top_l, *(w / len(PRE[u]) for u, w in mass.items()))
    top_light = max(top_light, sum(w for u, w in mass.items() if len(PRE[u]) == 1))
print(f"over a fresh error, at most: one u {top_u}, one l {top_l}, not heavy {top_light}")

print("\nlog2 of")
least = bounds([1] * 256)
eta = sum(M / (2**52 * B) for B in least[:-1])
show("least and greatest final B", log2(least[-1]), log2(bounds([0] * 256)[-1]))
show("eta, epsilon", log2(eta), log2(eta + 2**-202))
show("one u, one l, agreeing at every heavy entry",
     *(1024 * log2(x) for x in (top_u, top_l, (1 + top_light) / 2)))
show("128 preimages of one value of K", -log2(factorial(128)))
show("a draw from Dc is an encryption under one key", 256 + 1024 * log2(2 / Q) + 256 * log2(105 / Q))
show("queries at which the pair term of e_f reaches 1", 249 / 2)
show("queries at which the bound of Lemma 2(b) reaches 1", -log2(18 * 2**-249) / 2)
show("Lemma 2(b): 160, 1,024 and 2,048 events", -log2(factorial(160)),
     *(n * log2(k) - log2(factorial(n)) for n, k in ((1024, 160), (2048, 480))))
show("  four messages with one ct; four wallets, two names",
     2 * 256 + 4 * 256 - log2(24) + 3 * 1024 * log2(top_u), 4 * 256 - log2(24) + 2 * 384 - 1 - 8 * 256)
show("  cost of a point and of a pair, in units of sigma", log2(159 * 6144) - 7, log2(3 * 1023) - 7)
show("Theorem 11(b): hashes, bytes of a part", log2(64 * 257), log2(64 * 257 * 32.25))
show("Theorem 11(c): failure at Q = 2^64, j = 32", 64 + 32 * log2(e / 32))

DELTA = -174.8  # ML-KEM-1024's failure rate in FIPS 203
COUNTS = (40, 64)
print()
show("failure term: log2 of the wallets and of the payments", *COUNTS)
show("  the payments' part, n_C n_K delta", *(2 * n + 3 + DELTA for n in COUNTS))
show("  classical queries at which it reaches 1", *(-(n + 3 + DELTA) for n in COUNTS))
show("  quantum queries at which 4 q^2 n_K delta reaches 1", *(-(n + 5 + DELTA) / 2 for n in COUNTS))
