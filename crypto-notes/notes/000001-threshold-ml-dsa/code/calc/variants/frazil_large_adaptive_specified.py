"""Counts and terms of proofs/frazil-large-adaptive-specified.md, and the sizes of Theorem 7 in proofs/frazil-large.md.

Run:  python3 frazil_large_adaptive_specified.py        (seconds)
"""
import random
import sys
from itertools import combinations, product
from math import ceil, comb, log, log2
from pathlib import Path

HERE, bad = Path(__file__).resolve().parent, []
G = {"__file__": str(HERE / "large_adaptive_costs.py"), "__name__": "costs"}
exec((HERE / "large_adaptive_costs.py").read_text().split("\ndef counts(")[0], G)
A, add, LQ = G["A"], G["add"], G["LQ"]      # Johnson's bound, a sum of powers of two, log2 q
ROWS = ((5, 7, 2, 4, 5), (9, 13, 4, 7, 9), (17, 25, 8, 13, 19), (34, 50, 16, 25, 36), (67, 100, 33, 50, 68))      # T, N, f, T_1, T_2
CALLS, BATCHES, TESTS, TRIES = 128, 64, 80, 65      # tests of MACs and of fresh bytes for zeros
SHARE = 0.98                    # keys that meet the key test, by Lemma 4 of proofs/serac-large-keys.md
STATIC = (0.6875, 0.9375)       # above the static losses 0.687 and 0.937 of tables_large_costs.out
RINGS = add(1 - 256, -11 * LQ)      # bits, one ring modulo a power of two, and residues


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def counts(M, f, k):
    """log2 of n_F and of the bound on systems, for M preparers on k slots."""
    d = f + k - 1
    sets = comb(M, d + 2) / comb(max(M - f, d + 2) - 1, d + 1) if d + 2 <= M else 1
    return log2(sets), log2(A(M, 2 * (M - f - d), f))


def parts(N, f, least):
    """All terms that section 7 of the engine admits, from this many preparers on."""
    return [(M, k) for M in range(least, N + 1) for k in range(1, (N + 1 - 2 * f) // 2 + 1) if M >= 2 * (f + k - 1) + 1]


def term(f, nF, ns):
    """The term of Proposition 3 at the counts above."""
    call = max(nF, log2(14) + ns) - 11 * LQ
    return add(log2(3) + 2 * CALLS - 512, log2(f + 1) + CALLS - 256, TESTS - 256, CALLS + call, BATCHES + add(ns, log2(f + 2)) + add(log2(3) - 256, -11 * LQ))


def worst(N, f, least):
    each = {p: counts(p[0], f, p[1]) for p in parts(N, f, least)}
    nF, ns = (max(each, key=lambda p: each[p][i]) for i in (0, 1))
    return each[nF][0], nF, each[ns][1], ns


up = lambda x: "void" if x > -1 else "%d" % ceil(x)
print("1. Controls")
check("the counts among 100 on 17 slots are 46.7 and 21.3 bits, and among 67 on one slot 63.5 and 63.6: %s" % [round(x, 1) for x in counts(100, 33, 17) + counts(67, 33, 1)],
      [round(x, 1) for x in counts(100, 33, 17) + counts(67, 33, 1)] == [46.7, 21.3, 63.5, 63.6])
check("three rings give the sum 2^%.2f, and 14 times it 2^%.2f, printed as 2^-248.8" % (RINGS, log2(14) + RINGS), -248.9 < log2(14) + RINGS < -248.8)

print("2. Table 1: n_0; whole list n_F, n_sys, term; worst part from T on n_F (M, slots), n_sys (M, slots), term; loss at 2^-128 and 2^-192")
for T, N, f, *_ in ROWS + ((134, 200, 66, 0, 0),):
    k0, n0 = (N + 1 - 2 * f) // 2, log2(comb(N, f))
    whole, (a, at, b, bt) = counts(N, f, k0), worst(N, f, T)
    more = log2((1 + 2 ** -13) / SHARE) + N * 2.0 ** (TRIES - 88.4) / log(2) + n0 / 256
    print("   %d of %d, %d: %.1f; %.1f, %.1f, %s (%.2f); %.1f %s, %.1f %s, %s (%.2f)%s" % (
        T, N, f, n0, *whole, up(term(f, *whole)), term(f, *whole), a, at, b, bt, up(term(f, a, b)), term(f, a, b),
        "; %.2f, %.2f" % tuple(ceil(100 * (x + more)) / 100 for x in STATIC) if N <= 100 else ""))
check("among 100 the terms are under 2^-78 and 2^-57, and among 200 under 2^-33 on the whole list", term(33, *counts(100, 33, 17)) < -78 and term(33, *worst(100, 33, 67)[::2]) < -57 and term(66, *counts(200, 66, 34)) < -33)

print("3. Conditions on parts")
check("the smallest check field has q^11 = 2^%.2f elements, under 2^256" % (11 * LQ), 11 * LQ < 256)
check("on each part f' < T, f' < min(T_a, M), and 1 to 140 members of a panel lie outside a set of f",
      all(f + k - 1 < min(T, T1, M) and 1 <= min(T1, M) - f and min(T2, M) <= 140 for T, N, f, T1, T2 in ROWS for M, k in parts(N, f, T)))
check("a cap of 2^64 gives under 2^65 attempts: (N - f)/(T - f) < 2", all(N - f < 2 * (T - f) for T, N, f, *_ in ROWS))

print("4. The test on bytes, on the ring of degree 3 over the integers modulo 4 (modulus z^3 + z + 1)")


def mul(x, y):
    r = [0] * 5
    for i, j in product(range(3), repeat=2):
        r[i + j] += x[i] * y[j]
    for i in (4, 3):
        r[i - 2], r[i - 3], r[i] = r[i - 2] - r[i], r[i - 3] - r[i], 0
    return tuple(v % 4 for v in r[:3])


plus = lambda x, y, s=1: tuple((a + s * b) % 4 for a, b in zip(x, y))
ALL, BITS, ZERO = list(product(range(4), repeat=3)), list(product(range(2), repeat=3)), (0, 0, 0)
inverse = {x: y for x in ALL for y in ALL if mul(x, y) == (1, 0, 0)}
most = lambda weights: max(sum(plus(b, mul(a, c)) == ZERO for a in weights) for c in ALL if c != ZERO for b in ALL)
check("for each error c other than 0 and each b, at most one of the 8 weights with digits 0 and 1 gives b + a c = 0", most(BITS) == 1)
check("control: among the weights 0, 2, 1 and 3 times a unit, %d do" % most([(i, 0, 0) for i in range(4)]), most([(i, 0, 0) for i in range(4)]) > 1)


def fits(points, x):
    """Whether the values x on d + 2 points lie on a polynomial of degree d."""
    total = ZERO
    for i in points:
        w = x[i]
        for j in points:
            w = w if i == j else mul(w, inverse[plus(BITS[i], BITS[j], -1)])
        total = plus(total, w)
    return total == ZERO


rng, least = random.Random(1), {}
for d, m in ((1, 5), (2, 6), (2, 7), (3, 7)):
    for _ in range(150):
        x = [ZERO] * m
        for i in rng.sample(range(m), rng.randint(1, 3)):
            x[i] = rng.choice([c for c in ALL if c != ZERO]) if rng.random() < 0.5 else tuple(2 * v for v in rng.choice(BITS[1:]))
        off = sum(not fits(s, x) for s in combinations(range(m), d + 2))
        least[d, m] = min(least.get((d, m), 10 ** 9), off or 10 ** 9)
check("a vector that does not fit degree d on m points misses on C(m - 1, d + 1) subsets or more: %s" % {k: (v, comb(k[1] - 1, k[0] + 1)) for k, v in least.items()},
      all(v >= comb(m - 1, d + 1) for (d, m), v in least.items()))

print("5. Sizes of the static bound among 200, at 2^65 attempts, 2^64 batches, 2^80 tests and 2^128 calls")
N = 200
lead = {"far end": 1 + TRIES - 166, "calls of the check": CALLS + log2(14) + RINGS, "messages": CALLS - 254, "a guess of 32 bytes": 1 + CALLS - 256, "the two forms of the key": CALLS - 263, "failures of ML-KEM in a run": log2(N * (N - 1)) - 174.8}
rest = {"digests": log2(12) + 2 * CALLS - 512, "tests": TESTS - 256, "batches": BATCHES + 2 + RINGS, "private seeds": CALLS + TRIES + log2(N) - 384, "matrix": -217, "early calls": TRIES + CALLS - 379}
print("   " + "; ".join("%s 2^%.1f" % x for x in lead.items()))
print("   " + "; ".join("%s 2^%.1f" % x for x in rest.items()))
check("these are at most 2^-100, 2^-120.8, 2^-126, 2^-127, 2^-135 and 2^-159, and each other term is at most 2^-176", all(x <= y for x, y in zip(lead.values(), (-100, -120.8, -126, -127, -135, -159))) and max(rest.values()) <= -176)
factor = log2(1 + 2 ** -14) + N * 2.0 ** (TRIES - 88.4) / log(2)
check("the factors for key generation and noise cost %.5f bit, under 0.0002" % factor, factor < 0.0002)
sys.exit(1 if bad else 0)
