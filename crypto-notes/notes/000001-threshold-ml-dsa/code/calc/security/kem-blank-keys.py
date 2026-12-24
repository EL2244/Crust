#!/usr/bin/env python3
"""How often the test for blank keys (code/common/kem/src/lib.rs) refuses an honest key of ML-KEM-1024, for one seed and for some seed.

Run: python3 kem-blank-keys.py   (under a minute)

The figures are those of Lemma 8 in proofs/varve-padding.md. Its step on common roots is tested against exact counts: at q = 3329 for
one root, and in a small ring (q = 17, eight roots) for all sets of roots. Two controls put smaller bounds there, which must fail.
"""
from collections import Counter
from fractions import Fraction as Fr
from itertools import combinations
from math import comb, log2

Q = 3329
NOISE = {-2: 1, -1: 4, 0: 6, 1: 4, 2: 1}  # in sixteenths


def lg(x): return log2(x.numerator) - log2(x.denominator)


def check(what, holds): print("pass" if holds else "FAIL", what)


def zero_sum(k, q):
    """The chance that k values of the noise sum to 0 modulo q."""
    return Fr(sum(comb(4 * k, i) for i in range(4 * k + 1) if (i - 2 * k) % q == 0), 16**k)


roots = [pow(17, 2 * j + 1, Q) for j in range(128)]
check("128 distinct roots of order 256, none a square", len(set(roots)) == 128 and all(pow(r, 128, Q) == Q - 1 == pow(r, (Q - 1) // 2, Q) for r in roots))

p = {m: zero_sum(128 // m, Q) for m in range(1, 17)}
check("the chance for k values is C(4k, 2k) / 16^k", all(p[m] == Fr(comb(4 * k, 2 * k), 16**k) for m in p for k in [128 // m]))
factor = 1 + sum(comb(16, m) * (Q * Q * p[m] ** 10) ** m for m in p)
key = 32 * factor / Q**32
print(f"log2: factor less 1 {lg(factor - 1):.1f}, one seed {lg(key):.1f}, some seed of 2^256 {lg(key * 2**256):.1f}")
check("factor under 1 + 2^-20, one seed under 2^-369, some seed under 2^-113", factor < 1 + Fr(1, 2**20) and key < Fr(1, 2**369) and key * 2**256 < Fr(1, 2**113))
check("the share is above those of Lemmas 5 and 6, 2^-211 + 2^-551", key * 2**256 > Fr(1, 2**211) + Fr(1, 2**551))

law = [1] + [0] * (Q - 1)
for i in range(128):
    step = [(v * pow(17, i, Q) % Q, w) for v, w in NOISE.items()]
    law = [sum(w * law[(x - s) % Q] for s, w in step) for x in range(Q)]
one = Fr(law[0], 16**128)
print(f"log2 of the chance of a zero at the root 17: {lg(one):.2f}, bound {lg(p[1]):.2f}")
check("the bound holds at one root", one <= p[1])

q, small = 17, [pow(3, 2 * j + 1, 17) for j in range(8)]
law = Counter({(0,) * 8: 1})
for i in range(8):
    after = Counter()
    for values, w in law.items():
        for v, u in NOISE.items():
            after[tuple((x + v * pow(r, i, q)) % q for x, r in zip(values, small))] += w * u
    law = after
zeros = Counter()
for values, w in law.items():
    zeros[frozenset(j for j, x in enumerate(values) if x == 0)] += w
sets = {Z: Fr(sum(w for z, w in zeros.items() if z >= set(Z)), 16**8) for m in range(1, 9) for Z in combinations(range(8), m)}
check("small ring: the bound holds at all 255 sets of roots", all(x <= zero_sum(8 // len(Z), q) ** len(Z) for Z, x in sets.items()))
for what, bound in [("uniform values", lambda m: Fr(1, q**m)), ("one run of places more", lambda m: zero_sum(8 // m + 1, q) ** m)]:
    over = sum(x > bound(len(Z)) for Z, x in sets.items())
    print(f"control, {what}: passed at {over} sets,", "seen" if over else "NOT SEEN")
