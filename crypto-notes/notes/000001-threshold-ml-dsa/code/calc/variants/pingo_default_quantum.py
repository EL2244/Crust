"""Numbers in proofs/pingo-default-quantum.md: the factor X, the loss, the terms of both games, and a toy for Lemma 4.

Run: python3 pingo_default_quantum.py   (about two minutes)
Game N has no clone, game C has clones. No lattice problem is priced here: losses are read at an advantage of 2^-192.
"""
from fractions import Fraction
from itertools import product
from math import ceil, comb, cosh, floor, log, log2, sinh, sqrt

import numpy as np
from mpmath import mp, mpf

from _adaptive import CENTRES, ENDS12, F, ROWS, SIZES16, slack
from _cut import QA, Row, factor, least_cap, moment, stop
from _pingo import KAPPA, NORM
from _shared_lack import CUT, EPS, STEP, WINDOW

mp.prec = 120
QS, QP, QN, QO = 2.0**64, 2.0**62, 2.0**64, 2.0**60
RAMP = [name for name in ROWS if name.startswith("ramp")]
PRINTED_X = dict(zip(RAMP, (19.78, 18.0, 2.71, 18.22, 23.19, 2.93, 10.13, 3.2, 5.02, 6.05)))
PRINTED_Z = dict(zip(RAMP, (0.328, 0.159, 0.165, 0.198, 0.213, 0.200, 0.432, 0.197, 0.277, 0.272)))
PRINTED_LOSS = dict(zip(RAMP, (0.64, 0.39, 0.44, 0.45, 0.50, 0.52, 0.86, 0.55, 0.72, 0.76)))
ONE_BIT = dict(zip(RAMP, ((1.48, 13), (1.56, 14), (0.96, 12), (1.61, 14), (2.21, 15), (1.21, 13), (1.83, 14), (1.42, 13), (1.81, 14), (2.18, 15))))
up = lambda x, k=10: ceil(k * x - 1e-9) / k
down = lambda x: floor(10 * x + 1e-9) / 10
LOST = {}

room = ((1 + 2.0**-21.5) / (1 - CUT))**8 - 1
print(f"1. The factor 1 + 10^-5 holds eight rotations and eight cut radii: {room:.2e}; control, 32 of each: {((1 + 2.0**-21.5) / (1 - CUT))**32 - 1:.2e}")
assert room < 1e-5 < ((1 + 2.0**-21.5) / (1 - CUT))**32 - 1

mass = [Fraction(comb(32, g), 2**32) for g in range(33)]
J = sum(float(b - a) * log(b / a) for a, b in zip(mass, mass[1:]))
PROOF = (NORM + 8)**2 / 4.0**9 + 1 + 1 + 1 + 1.01 + 1 + 0.97 + 5.88 + 13 + 1 + 4 + 0.25 + 1.01 + 4.41 + 1.97 + 2.43 + 2.43 \
    + sum(max(c - lo, hi - c)**2 / 4.0**m for (lo, hi), c, m in zip(ENDS12, CENTRES, SIZES16))
assert 309 < PROOF < 310
INNER, OUTER = np.geomspace(2, 2**28, 3000), np.geomspace(2, 2**12, 3000)


def orders(c0, a, f, uses, fix, z=0.0, x=0.0, level=192):
    """Bits lost at 2^-level with the best orders, and what these orders do to a term under both powers, under the outer two, and under none."""
    sampler = fix + 2.0**-60 + QS * (a * a - a + f + 1) * 1280 * 2.0**-105.1
    flat = a * QA * CUT + a * QA * 2.0**-109
    inner = lambda o, y: z + flat + 0.51 * uses * o * EPS**2 + (1 - 1 / o) * (x * log(2) + (a + (8 if x else 2)) * QA * 2.0**-109 + y)
    o1 = min(INNER, key=lambda o: inner(o, log(1 + 2.0**-13.9) - level * log(2)))
    outer = lambda o, y: o * c0 + 2.0**-9 + (1 - 1 / o) * (sampler + (1 - 2.0**-14) * y)
    core = inner(o1, log(1 + 2.0**-13.9) - level * log(2))
    o2 = min(OUTER, key=lambda o: outer(o, core))
    return outer(o2, core) / log(2) + level, lambda y: outer(o2, log(y)) / log(2), lambda y: outer(o2, inner(o1, log(y))) / log(2)


def premises(level, chain):
    v0, v1 = ceil(level / STEP), ceil((level + WINDOW) / STEP)
    word = 256 * round(((v0 + v1) / 2 + 4096 - 128) / 256)
    return (chain <= 21 and word < 8192 and min(word - (v1 - 1), v0 + 8192 - (word + 255)) * STEP > 7.3
            and chain * log(2) + 7.3 < (8192 + v0) * STEP and 8192 * STEP - 7.3 > v1 * STEP)


print("2. Row | log2 X at the printed pair; at the raised pair | bits lost with a database: N; C | with none: N; C | with none at the raised pair: N; C"
      " | added by 2^80 latents in C | log2 of the terms with no call, database: N; C | none: N; C")
for name in RAMP:
    b, top, n = ROWS[name][:3]
    t, a = int(name.split()[1]), int(name.split()[3])
    f, row = F[t], Row(b, a, F[t])
    bits = []
    for level, chain in ((top, n), ONE_BIT[name]):
        cases = row.cases(level, chain, slack(b), True)
        bits.append(factor(cases, least_cap(cases, stop, 2.0**-94))[0])
        assert premises(level, chain)
    z = moment(row.cases(top, n, slack(b), True, True), 1, 600)
    kappa = (b * 2**14 / STEP / 7)**2 / 4.0**KAPPA[0]
    c0 = 0.51 * J * (QS * a * PROOF + QP * (1 if a == t else a) * t * kappa) / 4.0**43
    cell, free = {}, {}
    for game, uses, due in (("N", QS + f * QO, QS * a + f * QO), ("C", QA, f * QA)):
        check = 2.0**-219 + QS * a * 2.0**-159 + QS * 2.0**-226 + QA * f * 2.0**-169.9 + QN**2 * 2.0**-257 + QS * 2.0**-227 + 2.0**-235 + (QN if game == "N" else QA) * 2.0**-236
        for kind, zz, xx, mid, post in (("db", z, 0.0, 0.0, 2.0**-376), ("no", 0.0, bits[0], 2 * 2.0**-94 * 1.002, 0.0), ("up", 0.0, bits[1], 0.0, 0.0)):
            lost, under, deep = orders(c0, a, f, uses, a * QA * 2.0**-81.6, zz, xx)
            cell[game, kind] = LOST[name, game, kind] = lost
            free[game, kind] = log2(check + 2.0**under(QA * 2.0**-350 + due * 2.0**-159 + mid) + 2.0**deep(QA * 2.0**-368 + post))
    more = orders(c0, a, f, QA, a * QA * 2.0**-85.6 + 2.0**(80 - 81.77), 0.0, bits[0])[0] - cell["C", "no"]
    print(f"   {name} | {up(bits[0], 100)}; {up(bits[1], 100)} | " + " | ".join(f"{cell['N', k]:.2f}; {cell['C', k]:.2f}" for k in ("db", "no", "up"))
          + f" | {more:.2f} | " + " | ".join(f"{up(free['N', k])}; {up(free['C', k])}" for k in ("db", "no")), flush=True)
    assert up(bits[0], 100) == PRINTED_X[name] and bits[1] <= 1 and abs(z - PRINTED_Z[name]) < 6e-4 and abs(cell["N", "db"] - PRINTED_LOSS[name]) < 6e-3

two, rt = lambda e: mpf(2)**e, mp.sqrt
DELTA, PRIME = two(-512), two(255) - 19


def weak(d):
    ln = d * log(2)
    return 1 + min(j * sinh(ln / (2 * j)) / sqrt(cosh(ln / (2 * j))) for j in range(1, 60))


def chain(q, d, n, eps, w):
    a = 2 * rt(d * q) * (rt(eps) + rt((w + 2) * (q + n) * DELTA)) + n * rt(2 * (q + n) * DELTA)
    return (a + rt(n * eps + 2 * a * rt(n * eps)))**2


def bound(q, d, parties, f, active, database, lost=24, r=1, m=1, split=1, states=1, kem=0, n=two(104), qa=two(72), qs=two(64)):
    """All terms in queries, with the advantages of the core at zero. The square of x_ext in the core takes the factor 2^lost.
    The loss of part 2 serves: a value above 2^-192 loses less at the same orders."""
    d, s = two(d), q + n
    u, ell = d * q * two(-256), 4 * f * qa + 2 * f
    x1, x2 = 2 * rt(2 * u) + 2 * rt(d * q * n * DELTA) + 2 * rt(r * u), 2 * rt(m * d * q / PRIME)
    pad = 2 * mp.pi * rt(3 * s * DELTA) * (rt(d * q) + n) if database else 2 * mp.pi * rt(6 * f * s * DELTA) * (2 * rt(f * d * q) + f * n)
    ext = 8 * s * rt(ell * DELTA)
    fresh = rt(s * two(-256)) + rt(2 * s * DELTA) + rt(s * qa * DELTA) + rt(s * DELTA) + rt(f * s * two(-256))
    col, bind = 4 * (2 * rt(2 * d * q) + rt(n))**2 * s * DELTA, (mp.pi * rt(2 * d * q) + 2 * rt(2) * n)**2 * (s + ell) * DELTA
    seed = 2 * (2 * rt(d * q * parties * DELTA) + rt((n + parties) * parties * DELTA))**2
    e1 = (4 + 2 * r + 3 * m) * n * two(-256) + max(m, states) * (rt(n) + 2 * rt(d * q))**2 * DELTA + n * n * two(-509) + n * two(-247)
    e1 += r * (states**2 * two(-385) + qa * two(-236) + qs * two(-227))
    v = chain(q, d, n, 14 * two(-256), 47) + chain(q, d, n, two(-254), 5) + n * two(-256) + 2 * rt(9 * s * qs * active * two(-508)) + r * two(-235) + two(lost) * ext**2
    y = (rt(v + bind + fresh**2) + ext + fresh)**2
    big, mu = parties * (parties - 1) * kem, 1 / (two(256) - n)
    a = 2 * q * mu * (1 + big) / (1 - 8 * d * q * mu)
    xk, halt = weak(float(mp.log(d, 2))) * rt(big) + 4 * rt(d * a), (2 * rt(d * a) + rt(2 * n * mu * (1 + big + 4 * d * a)))**2
    omega = col + big + halt + (rt(e1 + r * mpf("1.05") * split * y) + xk + x1 + x2 + pad)**2
    return (rt(omega) + rt(6 * seed))**2


queries = lambda d, *a, **k: up(float(mp.log(bound(two(128), d, *a, **k), 2)))


def void(d, *a, **k):
    lo, hi = 60.0, 256.0 - d - 4.01
    for _ in range(50):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if bound(two(mid), d, *a, **k) < 1 else (lo, mid)
    return down(lo)


print("3. log2 of the terms in queries at Q = 2^128, n = 2^104, one run string of each party. Row | N at D = 2^32, 2^64, with a database; with none"
      " | C with none at D = 2^64: R = N; and m = 2^16, e_K = f | N at 2^64 with ML-KEM priced by a search")
for name in RAMP:
    t, parties, a = map(int, name.split()[1:])
    f = F[t]
    hits = sum(comb(f, k) for k in range(f + 1))
    got = [queries(d, parties, f, a, db) for db in (True, False) for d in (32, 64)]
    print(f"   {name} | {got[0]}, {got[1]}; {got[2]}, {got[3]} | {queries(64, parties, f, a, False, r=parties, states=two(80))};"
          f" {queries(64, parties, f, a, False, r=parties, m=two(16), split=hits, states=two(80))} | {queries(64, parties, f, a, False, kem=4 * two(-64))}")
    assert got == [-87.0, -55.0, -87.0, -55.0]
assert max(LOST.values()) < 24
print("   log2 of the count Q from which the bound of game N is void. Row | D = 2^32: with a database; with none; with none at the raised pair | the same at D = 2^64")
for name in RAMP:
    t, parties, a = map(int, name.split()[1:])
    print(f"   {name} | " + " | ".join("; ".join(f"{void(d, parties, F[t], a, kind == 'db', lost=LOST[name, 'N', kind])}" for kind in ("db", "no", "up")) for d in (32, 64)))
print("   Theorem 2 in game C at 17 of 25, on the rows of Table 4 of resets-lift-glaze.md. R; m; e_K | D | all terms in queries | void from | with ML-KEM priced | that table")
for r, lm, e, d, table in ((1, 0, 0, 32, (-87.0, 212.8, -77.6)), (1, 0, 0, 64, (-55.0, 183.0, -43.8)), (25, 0, 0, 64, (-51.9, 179.9, -43.7)),
                           (25, 16, 8, 64, (-43.0, 171.0, -41.4)), (25, 32, 16, 64, (-28.8, 156.8, -28.8))):
    k = dict(lost=LOST["ramp 17 25 17", "C", "no"], r=r, m=two(lm), split=sum(comb(e, j) for j in range(9)), states=two(80))
    got = queries(d, 25, 8, 17, False, **k), void(d, 25, 8, 17, False, **k), queries(d, 25, 8, 17, False, kem=4 * two(d - 128), **k)
    print(f"   {r}; 2^{lm}; {e} | 2^{d} | {got[0]} | 2^{got[1]} | {got[2]} | {table[0]}, 2^{table[1]}, {table[2]}")
    assert got[0::2] == table[0::2] and (got[1] == table[1] if d == 64 else got[1] < table[1])

print("4. Toy for Lemma 4: two attempts, two tosses, one signer that may be corrupted at any time, and the best adversary")
SCORES, PI, TILT, CHAIN, V0, V1, BETA = (-1, 0, 1), (1 / 3, 1 / 2, 1 / 6), (1 / 6, 1 / 2, 1 / 3), 9, 2, 5, 1
SHELL = {0: (0, 0, 0), 1: (-1, -1, 1)}  # the radius bit of the shell that serves picks a row, and direction plus rotation a place in it
coin = {e: 2.0**-(e + 1) for e in range(CHAIN)}
inside = lambda h, u: float(0 <= u < CHAIN) if h == 0 else sum(w * inside(h - 1, u - n) for n, w in zip(SCORES, TILT))
VALUES = list(product(range(3), range(2), range(2)))  # direction and two radius bits, which all tosses share
STRINGS = list(product(range(3), range(2), (-1, -1, -1, 1)))  # rotation, shell, the extreme score of one cheater
score = lambda x, s, c: SHELL[x[1 + s[1]]][(c * x[0] + s[0]) % 3]
assert all(abs(np.mean([score(x, s, c) == n for x in VALUES]) - p) < 1e-12 for s in STRINGS for c in (1, -1) for n, p in zip(SCORES, PI))


def gain(first, other, e, m, late):
    """G for the tuple (e, first, other); 'first' is None if the signer was corrupt at the toss."""
    v = e + other + (first or 0)
    steps = [(1, v)] if first is None else [(2, v), (1, v - first)]
    return sum((inside(h, u)**-BETA - 1) * (V0 - m - late <= v if u <= (V0 + V1) // 2 else v < V1 - m + late) for h, u in steps if inside(h, u))


mean = lambda fun: sum(p * w * fun(n, e) for n, p in zip(SCORES, PI) for e, w in coin.items())
HONEST = np.array([sum(p * mean(lambda n, e: gain(j, n, e, s[2], 1)) for j, p in zip(SCORES, PI)) for s in STRINGS])
SHOWN = np.array([[np.mean([mean(lambda n, e: gain(score(x, s, c), n, e, s[2], 1)) for c in (1, -1)]) for x in VALUES] for s in STRINGS])
EARLY = np.array([[np.mean([mean(lambda n, e: gain(None, n, e, s[2] + score(x, s, c), 0)) for c in (1, -1)]) for x in VALUES] for s in STRINGS])
M = max(HONEST.mean(), EARLY.mean(axis=0).max())
assert np.allclose(SHOWN.mean(axis=1), HONEST) and EARLY.max() > 0
pair = lambda a: np.multiply.outer(1 + a, 1 + a)
k, w = len(STRINGS)**2, len(VALUES)**2
h, sh = pair(HONEST).reshape(k), pair(SHOWN).transpose(0, 2, 1, 3).reshape(k, w)
ea = np.unique(pair(EARLY).transpose(0, 2, 1, 3).reshape(k, w).round(14), axis=1).T  # the entries that a corrupt signer may list
second = lambda held: np.max([np.maximum.outer(held, y).mean(axis=-1) for y in ea], axis=0)  # a second toss on entries picked now
late = np.maximum(np.maximum.outer(h, h), np.array([np.maximum(sh[i], sh).mean(axis=1) for i in range(k)])).mean(axis=1)  # corrupt after both, or never
between = np.array([second(sh[i]).mean() for i in range(k)])
two_tosses = max(np.maximum(late, between).mean(), max(second(y).mean() for y in ea))
price = (1 + M)**2
free = max(np.maximum(np.maximum(h, sh.mean(axis=1)), np.maximum(late, between) / price).mean(), ea.mean(axis=1).max()) / price
shared = np.mean((1 + SHOWN.mean(axis=0))**2)
print(f"   m = {M:.5f}; the mean of the product of 1 + G over 1 + m to the number of triples: {free:.5f} if the second toss is free, {two_tosses / price**2:.5f} if it is forced")
print(f"   control, one factor for both tosses: {two_tosses / price:.5f}; control, a product over the tosses of one attempt: {shared / (1 + HONEST.mean())**2:.5f}")
assert free <= 1 + 1e-12 and two_tosses <= price**2 and two_tosses > 1.01 * price and shared > (1 + HONEST.mean())**2 * (1 + 1e-6)
