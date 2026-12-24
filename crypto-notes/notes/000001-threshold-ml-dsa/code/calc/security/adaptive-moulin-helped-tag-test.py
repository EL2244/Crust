#!/usr/bin/env python3
"""The survivors choose the coin or the masks of the tag test: a toy of helped Moulin's resharing (Algorithms 4 and 5 of
specs/moulin-helped.md) over a 14-bit prime, from T honest old parties to 2f' + 1 new ones. The old committee has T = f' + 2
and the bound T - 1, so each dealing gives one value and each new party gets a forwarded entry.

Run:  python3 adaptive-moulin-helped-tag-test.py [f' runs seed]      (default 5 3000 1; about a minute)

The prime stands for the two fields of the test, which have more than 2^350 elements in the specification. Streams, pads and tags on
echoes are ideal: the coordinator can add to a forwarded entry and to a sum, and cannot change a listed point of an honest
party. The old sharing is dealt. A run counts if all tests of fit and the last test pass, and the survivors then hold a
block that differs from the true one.
  coin    the coordinator adds +d and -d to two blocks M apart, so the error has the roots r^M = 1 and 0, and it shifts forwarded
          entries of the coin. It reads the shares of the coin, and then picks the f' + 1 parties that stay honest.
  masks   it shifts forwarded entries of the masks of these two blocks, so that each set of f' + 1 parties has an error
          polynomial of its own. It reads the true coin, and then picks.
Controls: static, the same lies with the f' corrupt parties fixed before the run; fitting, an adaptive pick while all
shares of the coin lie on one polynomial.
"""
import itertools, random, sys
from math import comb

f, RUNS, seed = (int(x) for x in (sys.argv[1:4] if len(sys.argv) > 3 else (5, 3000, 1)))
p, M, BLOCKS, FIRST = 12289, 4, 10, 3
assert all(p % d for d in range(2, 111)) and (p - 1) % M == 0
rnd, new, old = random.Random(seed), list(range(1, 2 * f + 2)), list(range(1, f + 3))
HELD = 2 * BLOCKS + 1                       # x_0 and the blocks, the MAC key, the tags
A1, B1, M1, A2, B2, M2, BLIND, COIN = range(HELD, HELD + 8)


def lag(points, x):
    out = []
    for a in points:
        w = 1
        for b in points:
            if b != a:
                w = w * (x - b) * pow(a - b, -1, p) % p
        out.append(w)
    return out


def dot(a, b): return sum(x * y for x, y in zip(a, b)) % p


SETS = [(H, lag(H, 0)) for H in itertools.combinations(new, f + 1)]
ALL, BASE = lag(new, 0), {x: lag(new[:f + 1], x) for x in [0] + new}
SEEDED = {i: [new[(i + k) % len(new)] for k in range(f + 1)] for i in old}
SPREAD = {i: {j: lag(SEEDED[i], j) for j in [0] + new} for i in old}
FORWARDED = [j for j in new if any(j not in SEEDED[i] for i in old)]


def opened(points):
    """The value at 0, if the listed points lie on a polynomial of degree f'."""
    base = [points[j] for j in new[:f + 1]]
    return dot(BASE[0], base) if all(dot(BASE[j], base) == points[j] for j in new) else None


def run(move, pick):
    x, key = [rnd.randrange(p) for _ in range(BLOCKS)], rnd.randrange(p)
    stored = x + [key] + [key * v % p for v in x]
    # Rounds 2 and 3. Each value is the sum of the dealt ones.
    points, secrets = {j: [0] * (COIN + 1) for j in new}, [0] * (COIN + 1)
    for k in range(COIN + 1):
        for i in old:
            seeds = [rnd.randrange(p) for _ in range(f + 1)]
            secrets[k] = (secrets[k] + dot(SPREAD[i][0], seeds)) % p
            for j in new:
                points[j][k] = (points[j][k] + dot(SPREAD[i][j], seeds)) % p
    shifted = {"coin": [COIN], "masks": [FIRST, FIRST + M]}.get(move, []) if pick != "fitting" else []
    errors = {k: {j: rnd.randrange(p) if j in FORWARDED else 0 for j in new} for k in shifted}
    for k in shifted:
        for j in new:
            points[j][k] = (points[j][k] + errors[k][j]) % p
    # Round 4: the stored values less their masks, and the sums of the triples.
    d = [(s - m) % p for s, m in zip(stored, secrets)]
    if move == "coin":
        e = rnd.randrange(1, p)
        d[FIRST], d[FIRST + M] = (d[FIRST] + e) % p, (d[FIRST + M] - e) % p
    sums = [dot(ALL, [points[j][a] * points[j][a + 1] - points[j][a + 2] for j in new]) for a in (A1, A2)]
    # Round 5: all shares of the coin reach the coordinator, which then corrupts.
    def wins(H, lam):
        r = dot(lam, [points[j][COIN] for j in H])
        if move == "masks":
            a, b = (dot(lam, [errors[k][j] for j in H]) for k in shifted)
            return (a + b * pow(r, M, p)) % p == 0
        return r == 0 or pow(r, M, p) == 1
    allowed = SETS[:1] if pick == "static" else SETS
    H = next((H for H, lam in allowed if move != "none" and wins(H, lam)), allowed[0][0])
    for i in set(new) - set(H):             # the fallen parties move onto the survivors' polynomials, by the known errors
        w = lag(H, i)
        for k in shifted:
            points[i][k] = (points[i][k] - errors[k][i] + dot(w, [errors[k][j] for j in H])) % p
    held = {j: [(m + v) % p for m, v in zip(points[j], d)] for j in new}
    r = opened({j: points[j][COIN] for j in new})
    w = [pow(r, k + 1, p) for k in range(BLIND)]
    o1 = opened({j: (held[j][BLOCKS] - points[j][A1]) % p for j in new})
    o2 = opened({j: (dot(w, held[j][:BLOCKS]) - points[j][B1]) % p for j in new})
    fit = opened({j: (points[j][BLIND] + dot(w, points[j][:BLIND])) % p for j in new})
    if None in (o1, o2, fit):
        return False, False
    o3 = opened({j: (o1 * (o2 + points[j][B1]) + o2 * points[j][A1] + points[j][M1] + sums[0]
                     - dot(w, held[j][BLOCKS + 1:]) - points[j][B2]) % p for j in new})
    last = opened({j: (o3 * points[j][A2] + points[j][M2] + sums[1]) % p for j in new})
    return last == 0, [dot(lag(H, 0), [held[j][k] for j in H]) for k in range(HELD)] != stored


honest = [run("none", "static") for _ in range(20)]
print(f"f' = {f}, no lie: {sum(a for a, _ in honest)} of 20 pass, {sum(a and b for a, b in honest)} on a false block")
SETS_N, LUCK = comb(2 * f + 1, f), 2 / p    # a false run also passes if the MAC key or a_2 is 0
for move, pick, rate in (("coin", "adaptive", 1 - (1 - (M + 1) / p) ** SETS_N), ("coin", "static", (M + 1) / p), ("coin", "fitting", (M + 1) / p),
                         ("masks", "adaptive", 1 - (1 - 1 / p) ** SETS_N), ("masks", "static", 2 / p)):
    n = sum(all(run(move, pick)) for _ in range(RUNS))
    print(f"f' = {f}, {move}, {pick}: {n} of {RUNS} pass on a false block, {(rate + LUCK) * RUNS:.1f} expected", flush=True)
