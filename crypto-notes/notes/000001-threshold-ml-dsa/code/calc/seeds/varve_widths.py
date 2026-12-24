#!/usr/bin/env python3
# python3 calc/seeds/varve_widths.py
# The constants of proofs/varve-padding.md: widths of dealings and slices in Varve keys, the spread of ML-KEM-1024's
# shared keys and ciphertexts over its coins, the terms of Theorem 1, and the bounds of Seed.epoch_real and
# Seed.epoch_seeded_bounds beside their advantages, at the calls of the adversary and at those of the simulator.
import os, sys
sys.dont_write_bytecode = True
sys.path = [p for p in sys.path if os.path.abspath(p or ".") != os.path.dirname(os.path.abspath(__file__))]  # numbers.py beside this file would hide the standard module
from fractions import Fraction as Fr
from math import ceil, comb, factorial, log2

Q = 3329


def lg(x):
    x = Fr(x)
    a, b = max(0, x.numerator.bit_length() - 60), max(0, x.denominator.bit_length() - 60)
    return log2(x.numerator >> a) + a - log2(x.denominator >> b) - b


def up(x):
    return f"2^{ceil(10 * lg(x) - 1e-9) / 10:.1f}"


def over(a, b):
    return -(-a // b)


def check(name, good):
    print(f"  {name}: {'ok' if good else 'FAIL'}")


print("widths, for 4 <= N <= 128, 2f < a <= N active parties and 1 to 2^14 keyed views")
sizes = [(n, (n - 1) // 3) for n in range(4, 129)]
u0 = min(over(8268, a - f) for n, f in sizes for a in range(2 * f + 1, n + 1))
u1 = min(over(8224, a - f) for n, f in sizes for a in range(2 * f + 1, n + 1))
print(f"  least U_0 {u0}, least U_1 {u1}; least width of a slice of squares {min(over(8224, f + 1) for n, f in sizes)}")
check("a slice of keys is shorter than a slice of squares",
      all(over(1229 * k, f + 1) < over(8224 * k, f + 1) for n, f in sizes for k in (1, 2, 3, 100, 2**14)))
places = sum({over(c * 16, a - 42) for a in range(85, 129) for c in (8268, 8224)})
print(f"  N = 128, 16 keyed views: a padded vector has {places:,} places beside {over(8268 * 16, 86):,} and {over(8224 * 16, 86):,}, "
      f"{(places + 36) / (over(8224 * 16, 86) + 36):.1f} times the values at most; a padded dealing takes {up((85 * 43 + 43 * 84) * (places + 36))} products")
widest = over(1229 * 2**14, 2)
print(f"  widest slice of keys {widest:,}")
check("two digits in base 3329 hold it", widest < Q * Q)


def compress(x, d):
    return ((x << (d + 1)) + Q) // (2 * Q) % (1 << d)


print("compression in ML-KEM-1024")
pre = {}
for x in range(Q):
    pre.setdefault(compress(x, 11), []).append(x)
check("each value of Compress_11 has one or two preimages, and two are neighbours",
      all(len(v) == 1 or (len(v) == 2 and (v[1] - v[0]) % Q in (1, Q - 1)) for v in pre.values()))
cbd = {-2: 1, -1: 4, 0: 6, 1: 4, 2: 1}
worst = 0
for w in range(Q):
    hit = {}
    for e, p in cbd.items():
        y = compress((w + e) % Q, 11)
        hit[y] = hit.get(y, 0) + p
    worst = max(worst, max(hit.values()))
print(f"  the likeliest value of Compress_11(w + e) has chance {worst}/16")
check("Compress_5 tells x from x + 1665", all(compress(x, 5) != compress((x + 1665) % Q, 5) for x in range(Q)))

print("spread over the 2^256 coins")
print(f"  129 coins give one shared key under some key: {up(Fr(2**512, factorial(129)))}")
for t in (3, 4):
    print(f"  {t} coins give one ciphertext under some key: {up(Fr(2**512 * 2**(256 * t), factorial(t)) * Fr(worst, 16) ** (1024 * (t - 1)))}")


def delta(n, q, rounds, procs, restarts):
    """The terms of Theorem 1 beside the forgery."""
    m, p = 2 * q + 4 * n * rounds, (n + 1) * (q + 2 * n * rounds)
    return {"guess": Fr((2 * q + 3 * procs) * restarts, 2**256), "name": Fr(m * m, 2**384),
            "twin": Fr((q + n * rounds) * n * n * 3, 2 * 2**256), "fit": Fr(n * rounds, Q**36),
            "small": Fr(3 * n * p * p, Q**60)}


print("Theorem 1 at N = 128 and 2^39 processes, beside the forgery")
for lq, lr, restarts in ((64, 43, 1), (64, 43, 2**10), (128, 64, 1)):
    d = delta(128, 2**lq, 2**lr, 2**39, restarts)
    print(f"  2^{lq} calls, 2^{lr} rounds, L = {restarts}: " + ", ".join(f"{k} {up(v)}" for k, v in d.items()) + f"; in all {up(sum(d.values()))}")

FAILS, GAMMA, ETA = Fr(2 ** 0.2).limit_denominator(10**9) / 2**175, Fr(1, 2**249), Fr(1, Q**36)
print(f"a jammed replay at N = 128, 2^64 calls and 2^43 rounds: {up((2**64 + 128 * 2**43) * (2**64 + 128**2 * 2**43) * FAILS)}")


def lean(n, q, a, a2, calls, views, procs, parties, restarts):
    """Seed.EpochReal.World.bounds with advantages and collisions of signed digests at zero. q is the count of all calls,
    a and a2 the rounds of session and phase, and calls bounds each other count."""
    f = (n - 1) // 3
    split = (calls + procs * n) * comb(n, f + 2) * ETA
    split2 = (calls + 2 * n * a2) * max(comb(n, f + 2), comb(n + 1, 2 * f + 2)) * ETA
    k = (3 * n + 1) * q
    keys = split2 + Fr(((n + 1) ** 2 * (2 * k + 26 * a2) + 2) ** 2, 2**384) + (f + 1) * n * (n - 1) * (
        FAILS + Fr(2 * (2 * k + 2 * (n + 1) ** 2 * a2), 2**256)) + Fr(4 * k, 2**256) + 2 * k * GAMMA
    s = (4 * n + 2 * views + 1) * q
    t, holders = 6 * s + (n + 2) ** 2 * a, procs + parties
    added = procs * (n * restarts + n) * (FAILS + Fr(holders, 2**512) + Fr(4 * t, 2**256)) + parties * Fr(2 * t, 2**256) \
        + 12 * s * GAMMA + 2 * holders * FAILS
    seed = Fr(((n + 2) * 6 * s + 9 * (n + 1) ** 2 * a + 2) ** 2, 2**384) + added \
        + Fr((s + procs) * restarts, 2**256) + Fr((s + parties) * parties, 2**512)
    hop = keys + 3 * (split + seed) + seed + Fr(calls, 2**256) + Fr(calls, Q**21)
    message = hop + split2 + (Fr(1, 2**261) + 2 * FAILS + Fr(4 * calls, 2**256)) / (1 - Fr(9, 10 * 2**83))
    return message, 2 * hop, 2 * keys + 3 * split + 4 * seed


print("Lean's bounds beside the advantages (message, seeds, root): N = 128, 2^64 calls, 2^43 rounds, 16 keyed views, 2^39 processes, 2^20 parties")
n, q, a, procs, parties = 128, 2**64, 2**43, 2**39, 2**20
for name, restarts, factor in (("drawn seeds, L = 1", 1, 1), ("hashed seeds, L = 1", 1, 2), ("hashed seeds, L = 2^10", 2**10, 2**10 + 1)):
    rows = [("at the adversary's calls", q, a)]
    for label, dealt in (("carried, 2^50 calls for dealt values", 2**50), ("carried, all calls for dealt values", q)):
        rows.append((label, 2 * q + 3 * n * dealt + 3 * n * n * a + procs + n, 2 * a))
    for label, total, a2 in rows:
        g = 0 if factor == 1 else Fr(2 * (total + procs) * restarts, 2**256) + Fr((total + parties) * parties, 2**512)
        m, s, r = lean(n, factor * total, a, a2, q, 16, procs, parties, restarts)
        print(f"  {name}, {label}: {up(m + g)}, {up(s + 2 * g)}, {up(r + g)}")
