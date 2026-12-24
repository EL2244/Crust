"""The pool of short masks on subset seeds (proofs/adaptive-robust.md, Theorem 1, Short masks), on one coefficient.

Run: python3 adaptive_robust_pool.py   (about two minutes)

A seed is named by the f parties that lack it, and gives a short part m and a uniform value a. The list L = sum (m + a) phi opens whole, and a(0) = sum a
shows too, so the view holds the sum of all parts, and only the upper coefficients of a are a pivot. Parties fall one by one, each by a rule that reads
the whole view so far, and show their seeds. The outcome is the view with the part v of the one seed that stays hidden.
The solver names no set. It draws a pool and v, opens L at their sum, hands out pool parts in the order of exposure and solves one value a at each fall.
Part 1 counts both games over all coins, for small fields and parts of two or three values. With two falls it has four parties, where the signer has seven.
Part 2 samples runs of the solver at N = 3f + 1 modulo q. Streams are ideal, and the circuit, the checks and the MLWE step are not modelled.
"""
import random
import sys
from fractions import Fraction
from itertools import combinations, permutations
from math import prod

import numpy as np

bad = []


def check(text, ok):
    print("ok  " if ok else "FAIL", text, flush=True)
    bad.extend([] if ok else [text])


def weights(N, f, p):
    return {B: [prod((k - x) * pow(k, -1, p) for k in B) % p for x in range(N + 1)] for B in combinations(range(1, N + 1), f)}


def grid(sizes):
    return list(np.indices(sizes, dtype=np.int64).reshape(len(sizes), -1))


def pick(rule, view, left):
    """The next party to fall, as a function of the view that the number rule selects."""
    h = np.full(len(view[0]), rule, dtype=np.int64)
    for x in view:
        h = (h * 1000003 + x + 1) % 2147483647
    return np.array(left)[(h * 48271 % 2147483647 >> 8) % len(left)]


def play(N, f, p, laws, rule, solver, pivot):
    """The weight of each outcome. laws lists the law of each part: by seed in the real game, and by place in the pool, with v last, for the solver."""
    phi, out = weights(N, f, p), {}
    n, size = len(phi), len(laws[0])
    coins = grid([size] * n + [p] * (n if pivot else f + 1 if solver else 1))
    m, u = coins[:n], coins[n:]
    weight = np.prod([np.array(law)[x] for law, x in zip(laws, m)], axis=0)
    if solver:      # L by its values at 0 to f
        at = [(sum(m) + u[0]) % p] + u[1:f + 1]
        L = [sum(y * (prod((x - j) * pow(i - j, -1, p) for j in range(f + 1) if j != i) % p) for i, y in enumerate(at)) % p for x in range(N + 1)]
        top = u[0]
    else:
        a = u if pivot else [0] * n
        L = [(sum((x + y) * phi[B][k] for B, x, y in zip(phi, m, a)) + (0 if pivot else u[0])) % p for k in range(N + 1)]
        top = sum(u) % p
    for order in permutations(range(1, N + 1), f):
        view, on, shown, used, spare = L[:f + 1] + [top], np.ones(len(weight), bool), {}, 0, f + 1
        for i, k in enumerate(order):
            on &= pick(rule, view, [j for j in range(1, N + 1) if j not in order[:i]]) == k
            new = [B for B in phi if k not in B and B not in shown]
            for B in new:
                if not solver:
                    shown[B] = m[list(phi).index(B)], a[list(phi).index(B)]
                elif not pivot:
                    shown[B], used = (m[used], 0), used + 1
                elif B != new[-1]:
                    shown[B], used, spare = (m[used], u[spare]), used + 1, spare + 1
                else:
                    rest = L[k] - sum((x + y) * phi[A][k] for A, (x, y) in shown.items() if k not in A)
                    shown[B], used = (m[used], (rest * pow(phi[B][k], -1, p) - m[used]) % p), used + 1
                view = view + [x + 0 * weight for x in shown[B]]
        v = m[-1] if solver else m[list(phi).index(tuple(sorted(order)))]
        key = np.zeros(on.sum(), dtype=np.int64)
        for x in view + [v]:
            key = key * p + x[on]
        keys, where = np.unique(key, return_inverse=True)
        out.update(zip(((order, x) for x in keys.tolist()), np.bincount(where, weight[on]).astype(np.int64).tolist()))
    return out


def distance(x, y):
    sx, sy = sum(x.values()), sum(y.values())
    return Fraction(sum(abs(x.get(k, 0) * sy - y.get(k, 0) * sx) for k in x.keys() | y.keys()), 2 * sx * sy)


print("1. Statistical distance of the outcomes, over all coins, for eight rules of falling: least and most")
for N, f, p, law, odd in ((4, 1, 7, (1, 2, 1), (3, 1, 1)), (4, 2, 5, (1, 2), (2, 1))):
    n = len(weights(N, f, p))
    run = lambda laws, pivot: [distance(play(N, f, p, laws, r, False, pivot), play(N, f, p, laws, r, True, pivot)) for r in range(8)]
    same, bare, unlike = run([law] * n, True), run([law] * n, False), run([odd] + [law] * (n - 1), True)
    orders = {len({k[0] for k in play(N, f, p, [law] * n, r, False, True)}) for r in range(8)}
    check(f"N = {N}, f = {f}, {n} seeds, modulo {p}, parts with weights {law}: {min(same)}, {max(same)}; orders of falling that each rule reaches: {orders}", max(same) == 0)
    check(f"  control, no pivot: {float(min(bare)):.3f}, {float(max(bare)):.3f}", min(bare) > 0)
    check(f"  control, one part has weights {odd}: {float(min(unlike)):.3f}, {float(max(unlike)):.3f}", min(unlike) > 0)

print("\n2. Runs of the solver modulo q, with parts in [-4, 4]. A run fits if real coins give its view, with v at the hidden seed. Both games draw one uniform value for each seed")
q, rng = 8380417, random.Random(1)
for f in (1, 2, 3, 4):
    N = 3 * f + 1
    phi = weights(N, f, q)

    def fits(solve):
        pool, v, top = [rng.randint(-4, 4) for _ in range(len(phi) - 1)], rng.randint(-4, 4), rng.randrange(q)
        c = [sum(pool) + v + top] + [rng.randrange(q) for _ in range(f)]
        L, shown, fallen, drawn = [sum(y * x**e for e, y in enumerate(c)) % q for x in range(N + 1)], {}, [], 1 + f
        for _ in range(f):
            left = [j for j in range(1, N + 1) if j not in fallen]
            k = left[(sum(L) + sum(x * x + y for x, y in shown.values())) % len(left)]
            new = [B for B in phi if k not in B and B not in shown]
            shown.update({B: (pool.pop(0), rng.randrange(q)) for B in new})
            x, y = shown[new[-1]]
            miss = L[k] - sum((x + y) * phi[B][k] for B, (x, y) in shown.items())
            shown[new[-1]] = x, (y + solve * miss * pow(phi[new[-1]][k], -1, q)) % q
            fallen, drawn = fallen + [k], drawn + len(new) - 1
        shown[tuple(sorted(fallen))] = v, top - sum(y for _, y in shown.values())
        return drawn == len(phi) == len(shown) and all(sum((x + y) * phi[B][k] for B, (x, y) in shown.items()) % q == L[k] for k in range(N + 1))

    good, control = sum(fits(1) for _ in range(200)), sum(fits(0) for _ in range(200))
    check(f"N = {N}, {len(phi)} seeds: {good} of 200 fit; control, with no value solved at a fall: {control}", good == 200 and control == 0)
sys.exit(1 if bad else 0)
