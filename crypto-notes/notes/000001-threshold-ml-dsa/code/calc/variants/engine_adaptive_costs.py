"""Prices of adaptive corruption for the exact signer on seeds (proofs/seed-engine-adaptive.md).

Run:  python3 engine_adaptive_costs.py          (under two minutes)
Factors in bits for a guess of the corrupt set and for a guessed set B that meets all senders, the terms that add, the bytes of each rule, and streams from AES.
"""
import sys
from itertools import combinations
from math import comb, expm1, log, log1p, log2

import numpy as np
from numba import njit
from scipy.optimize import linprog

import exact_seeds_costs as EC

Q, P, bad = 8380417, 1021, []
def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds: bad.append(name)


# ---- the game on cyclic panels: the proof draws B, which meets each arc of m parties, and the adversary picks f victims
def hitting(N, m):
    """Least sets that meet each arc of m, one for all turns of a pattern, as rising positions on the circle from 0."""
    out = set()
    def grow(gaps, left):
        if left == 0:
            k = len(gaps)
            if k == 1 or all(gaps[i] + gaps[(i + 1) % k] + 1 >= m for i in range(k)): out.add(min(tuple(gaps[i:] + gaps[:i]) for i in range(k)))
            return
        for g in range(min(m - 1, left - 1) + 1):
            if not gaps or gaps[-1] + g + 1 >= m: grow(gaps + [g], left - g - 1)
    grow([], N)
    return [np.cumsum([0] + [g + 1 for g in gaps[:-1]]) for gaps in sorted(out)]


@njit
def worst(sets, masks, weights):
    best, at = 2.0, 0
    for i in range(len(sets)):
        s = 0.0
        for j in range(len(masks)):
            if sets[i] & masks[j] == 0: s += weights[j]
        if s < best: best, at = s, i
    return best, at


def cyclic(N, f, m):
    """The value of the game, as two bounds that meet: the best weights on B against the sets found so far, and the worst set against these weights."""
    turns = np.array([[sum(1 << int(x + r) % N for x in b) for r in range(N)] for b in hitting(N, m)], np.int64)
    sets = np.array([1 + sum(2 << x for x in c) for c in combinations(range(N - 1), f - 1)], np.int64)      # up to a turn, party 0 falls
    rows = [(1 << f) - 1]
    while True:
        A = np.array([(turns & c == 0).mean(1) for c in rows]); n = len(turns)
        r = linprog([0] * n + [-1], A_ub=np.c_[-A, np.ones(len(rows))], b_ub=np.zeros(len(rows)), A_eq=[[1] * n + [0]], b_eq=[1], bounds=[(0, None)] * (n + 1))
        use = np.nonzero(r.x[:n] > 1e-12)[0]
        low, at = worst(sets, turns[use].ravel(), np.repeat(r.x[use] / N, N))
        if low >= r.x[n] - 1e-9: return 1 / low
        rows.append(int(sets[at]))


def apart(M, f):
    """As many disjoint panels of f + 1 or more as fit. B takes one member of each."""
    g = M // (f + 1); size = [M // g + (i < M % g) for i in range(g)]
    best = {0: 1.0}
    for s in size:
        best = {k: min(best[k - a] * (s - a) / s for a in range(k + 1) if k - a in best) for k in range(f + 1)}
    return g, 1 / best[f]


print("Controls")
check("the guess gives 7.5 bits at 7 of 10 and 20.8 at 17 of 25, as printed for sets of up to f", [round(log2(sum(comb(N, j) for j in range(f + 1))), 1) for N, f in ((10, 3), (25, 8))] == [7.5, 20.8])
check("a set of M - T + 1 gives 2.6 and 6.4 bits there, the figures of the lower bound for Pingo", [round(log2(comb(N, f) / comb(T - 1, f)), 1) for N, T, f in ((10, 7, 3), (25, 17, 8))] == [2.6, 6.4])
check("arcs of all N parties give N / (N - f), arcs of f + 1 among 2f + 1 give N, and arcs of f have no such B", abs(cyclic(9, 4, 9) - 1.8) < 1e-6 and abs(cyclic(9, 4, 5) - 9) < 1e-6 and all((sum(1 << int(x + r) % 9 for x in b) & 15) for b in hitting(9, 4) for r in range(9)))
check("the uniform count for pairs, %.2f among nine, is not the value" % (comb(9, 4) / comb(7, 4)), abs(cyclic(9, 4, 5) - comb(9, 4) / comb(7, 4)) > 1)
EC.BAND[3], EC.LIKE[10, 3] = EC.band(4), (7, 3)
a, y, _, _, e3 = EC.wave(1)
check("the script for costs returns 285 and 46 kB", round(EC.row(17, 8)["up"]) == 285 and round(EC.row(25, 8, slots=9, approve=True)["up"]) == 46)
d = EC.row(17, 8, approve=True)["up"] - EC.row(17, 8)["up"]
check("its round of approval with Top by panels moves %.2f kB among 17, as the parts below give" % d, abs(d - (32 * 16 - a * 768 * 8 / 17) / 1e3) < 1e-9)

ROWS = (("2 of 3", 3, 3, 1, 1), ("3 of 5", 5, 5, 2, 1), ("5 of 9", 9, 9, 4, 1), ("7 of 13", 13, 13, 6, 1), ("9 of 17", 17, 17, 8, 1), ("13 of 25", 25, 25, 12, 1),
        ("1 among 4, slots", 4, 4, 1, 2), ("2 among 7, slots", 7, 7, 2, 3), ("4 among 13, slots", 13, 13, 4, 5), ("8 among 25, slots", 25, 25, 8, 9), ("any 7 of 10", 10, 7, 3, 1), ("any 17 of 25, slots", 25, 17, 8, 9))
print("\n1. Bits lost. Guess of the set: sum over sizes; sets of f | guess of B: all send; arcs of f + 1; disjoint panels (their number)")
for name, M, T, f, s in ROWS:
    guess = "%.1f; %.1f" % (log2(sum(comb(M, j) for j in range(f + 1))), log2(comb(M, f)))
    if T < M: print(f"{name}: {guess} | all of O send, B has {M - T + 1}: %.1f" % log2(comb(M, f) / comb(T - 1, f))); continue
    arcs = M if M == 2 * f + 1 and M > 13 else cyclic(M, f, f + 1)
    g, x = apart(M, f)
    print(f"{name}: {guess} | %.2f; %.2f; %.2f ({g})" % (log2(M / (M - f)), log2(arcs), log2(x)))
print("wider arcs among 17 at f = 8, length: bits", {m: round(log2(cyclic(17, 8, m)), 2) for m in (9, 11, 13, 15, 17)})

print("\n2. Terms that add, log2, at 2^128 calls, 2^64 signatures, 2^64 batches and 2^75 tests")
call, link = 14 * (2.0 ** -256 + Q ** -11.0 + P ** -26.0), Q ** -9.0 + P ** -20.0 + (Q + 1) * 2.0 ** (43 - 256)
once, tests, lk, core, key = 3 * 2.0 ** -256 + 2.0 ** 128 * call, 2.0 ** 75 * (2.0 ** -256 + Q ** -11.0), 2.0 ** 64 * link, 2.0 ** -123.6, 2.0 ** -128
check("hashed coins %.1f, links %.1f (printed -121 and -126)" % (log2(once), log2(lk)), round(log2(once)) == -121 and round(log2(lk)) == -126)
th = 1.07      # theta^Q, on all terms in the bracket of a theorem
pairs = lambda h: h * (h - 1) * key      # a PRF term is read as a search through 2^128 keys; each end of a pair among h honest holders may hold a key of its own
static = lambda h: once + tests + lk + th * core + pairs(h) + 3 * key      # with one hidden seed, and the calls that hold a secret of ML-KEM
guess = lambda M, f, honest=lambda M, j: M - j: sum(comb(M, j) * static(honest(M, j)) for j in range(f + 1))      # the static bound for each set of j
cell = lambda M, f: pairs(M - f) + key + tests      # the keys that stay hidden in the cell of one set of f, and the tests
plain = lambda M, f, t=th: once + pairs(M) + 2 * key + comb(M, f) * (cell(M, f) + lk + key + t * (core + cell(M, f)))
print("static and programmed pads: hashed coins %.1f, tests %.1f, links %.1f, core %.1f, a search for keys %.1f, in all %.1f" % tuple(map(log2, (once, tests, lk, th * core, 4 * key, once + tests + lk + th * core + 4 * key))))
for name, M, T, f, s in ROWS:
    n, w = comb(M, f), comb(M, f) / comb(T - 1, f)
    print(f"{name}: static with a PRF %.1f; guess of the set %.1f | guess of B, oracle, all send %.1f | with a PRF: tests %.1f, links and opened coins %.1f, core %.1f, PRF %.1f, in all %.1f" % (
        log2(static(M)), log2(guess(M, f)), log2(once + tests + lk + 4 * key + th * w * (core + tests)),
        log2((1 + th) * n * tests), log2(n * (lk + key)), log2(th * n * core), log2((1 + th) * n * (cell(M, f) - tests) + pairs(M)), log2(plain(M, f))))
SIZES = ((3, 1), (10, 3), (17, 8), (25, 8), (25, 12))
under = lambda g, bits: [log2(g(M, f)) < b for (M, f), b in zip(SIZES, bits)]
check("the printed powers bound Theorem 3 (b) and the guess at 3, 10, 17, 25 and 25 holders", all(under(plain, (-120, -114, -105, -98, -97)) + under(guess, (-118, -112, -103, -98, -95))))
check("controls: one bit less fails among 17 and 25 in (b), and the guess with the keys of all pairs in each set passes its powers among 25",
      not any(under(plain, (0, 0, -106, -99, -98))[2:] + under(lambda M, f: guess(M, f, lambda M, j: M), (0, 0, 0, -98, -95))[3:]))

print("\n3. kB sent by the busiest party per signature: printed row | with a round of approval: all send; arcs; disjoint panels | rounds added")
for name, M, T, f, s in ROWS:
    packed = s > 1 and T == M
    base = EC.row(M, f, T, s, approve=packed)["up"]; share, mean = EC.BAND[f]; half = (f + 1) / T
    tail, top = e3 * 4416 + e3 * share * mean * 23 / 8 + 3680, a * 768
    new = lambda part: base + (tail * (part - half) + top * (part - (1 / s if packed else 1)) + 32 * (T - 1) * (not packed)) / 1e3
    alt = "" if T < M else "; %.1f; %.1f" % (new(half), new(1 / apart(M, f)[0]))
    print(f"{name}: %.1f | %.1f (+%.1f%%){alt} | %d" % (base, new(1), 100 * (new(1) / base - 1), not packed))
print("key generation, rho and t from all: at most +%.1f kB, once" % ((32 + 4416) / 1e3 * (1 - 9 / 25)))

print("\n4. Streams from AES. n blocks of a random permutation have at most 1 / Pr[no two equal] times their uniform mass")
ratio = lambda n, m: -sum(log1p(-i / m) for i in range(n))
from fractions import Fraction as Fr
perm, unif = Fr(1, 16 * 15 * 14 * 13), Fr(1, 16 ** 4)
check("on 16 values and four blocks the ratio is %.4f, the bound, and equal blocks have no mass under the permutation, so the other way has no ratio" % float(perm / unif), abs(log(perm / unif) - ratio(4, 16)) < 1e-12)
check("the logarithm of the ratio is the printed term n^2 / 2m within 1% (n = 2^12, m = 2^32)", abs(ratio(2 ** 12, 2.0 ** 32) / 2.0 ** -9 - 1) < 0.01)
for t in (-36, -33, -31, -30): print(f"a printed term of 2^{t} is a factor of 1 + 2^%.2f on a forgery, a loss of 2^%.1f bit" % (log2(expm1(2.0 ** t)), log2(2.0 ** t / log(2))))
print("the way back in the game with B adds, at 2^-33 for each set of f:", {name: "2^%.0f" % (log2(comb(M, f)) - 33) for name, M, T, f, s in ROWS if name in ("3 of 5", "9 of 17", "13 of 25", "8 among 25, slots")})
print("with AES as an ideal cipher and all seeds hidden, at 2^-33 and eight keys of streams for a seed and signature: log2 of the exponent of the factor; a search over all keys (one hidden seed: %.0f)" % (128 + 67 - 256),
      {name: "%.0f; %.0f" % (log2(comb(M, f)) - 33, log2(comb(M, f)) + 128 + 67 - 256) for name, M, T, f, s in ROWS if name in ("3 of 5", "9 of 17", "13 of 25", "8 among 25, slots")})
sys.exit(1 if bad else 0)
