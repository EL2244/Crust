"""An efficient test for generators of degree two (proofs/lower-bounds/squares.md, section 7): its formula, its steps and a toy.

Run: python3 squares-cycles.py

The test is <u, grad f(z)> as in Lemma 7.3, with a public polynomial f in place of the part h_i: the sums over 4-cycles, 6-cycles
and pairs of triangles with a common vertex, and the fourth powers, which are the terms that Lemma 7.2 counts. Part 1 writes the
gradient with products of m by m matrices and compares it with plain enumeration. Part 2 counts its multiplications over 2^59
passes at the signs and blocks of squares-quadratic.py, by schoolbook products on a complete graph. Part 3 plays the exact test
of section 1 with real numbers and Gaussian shifts, on complete graphs with random W. In its last rows a seed feeds many attempts
on shared edges and the failed ones stay hidden, as in the blocks of part 2. The second order takes the masses of Lemma 7.1 on
the shown coordinates. On small blocks the columns of W are far from orthogonal, which raises both the mean and the variance of
the test. That the drift keeps its second-order size on large blocks and for all W is a heuristic step.
"""
from collections import Counter
from importlib import import_module
from itertools import permutations
from math import erf, factorial, log2, prod, sqrt
from multiprocessing import Pool

import numpy as np

# A shape lists its edges apart from the marked edge {0, 1}, and the number of its symmetries that fix 0 and 1.
SQUARE = ([(0, 2), (2, 3), (3, 1)], 1)
HEXAGON = ([(0, 2), (2, 3), (3, 4), (4, 5), (5, 1)], 1)
INNER = ([(0, 2), (1, 2), (0, 3), (0, 4), (3, 4)], 2)  # two triangles at 0
OUTER = ([(0, 2), (1, 2), (2, 3), (2, 4), (3, 4)], 2)  # two triangles at 2


def partitions(items):
    if not items:
        yield []
        return
    for rest in partitions(items[1:]):
        yield [[items[0]]] + rest
        for i in range(len(rest)):
            yield rest[:i] + [[items[0]] + rest[i]] + rest[i + 1:]


# Expressions: "Y", ("had", A, B, ...) entrywise, ("mul", A, v, B) = A diag(v) B. Vectors: ("vec", (A, v), ...) = the product of all A v.
def flip(a):
    return a if a == "Y" else join(*map(flip, a[1:])) if a[0] == "had" else ("mul", flip(a[3]), a[2], flip(a[1]))


def join(*parts):
    flat = sorted((q for p in parts for q in (p[1:] if p[0] == "had" else [p])), key=repr)
    return flat[0] if len(flat) == 1 else ("had", *flat)


def reduce(edges):
    """The sum over all places of the unmarked vertices, as (vector at 0, matrix or None, vector at 1)."""
    link, vec = {}, {v: ("vec",) for e in edges + [(0, 0), (1, 1)] for v in e}

    def put(a, b, x):
        link[a, b] = join(link[a, b], x) if (a, b) in link else x
        link[b, a] = flip(link[a, b])
    for a, b in edges:
        put(a, b, "Y")
    while len(vec) > 2:
        near = {v: sorted(b for a, b in link if a == v) for v in vec if v > 1}
        v = min(near, key=lambda x: (len(near[x]), len(repr([link[x, w] for w in near[x]])), x))
        first, *second = near[v]
        if second:
            (other,) = second  # no quotient of these shapes needs a third neighbour
            put(first, other, ("mul", link[first, v], vec[v], link[v, other]))
        else:
            vec[first] = ("vec", *sorted(vec[first][1:] + ((link[first, v], vec[v]),), key=repr))
        link = {k: x for k, x in link.items() if v not in k}
        del vec[v]
    return vec[0], link.get((0, 1)), vec[1]


def plan(shape, distinct=True):
    """Inclusion and exclusion over the vertices that coincide. Neighbours never do, since Y has a zero diagonal."""
    edges, terms = shape[0], Counter()
    for parts in partitions(sorted({v for e in edges for v in e})):
        name = {v: min(p) for p in parts for v in p}
        if all(name[a] != name[b] for a, b in edges + [(0, 1)]) and (distinct or len(set(name.values())) == len(name)):
            terms[reduce([(name[a], name[b]) for a, b in edges])] += prod((-1) ** (len(p) - 1) * factorial(len(p) - 1) for p in parts)
    return terms, shape[1]


def gradients(y, plans):
    """For a stack of symmetric matrices with zero diagonal, the derivative of each sum by each entry, and the products used."""
    memo, used = {"Y": y, ("vec",): np.ones(y.shape[:2], y.dtype)}, [0]

    def value(x):
        if x not in memo:
            if x[0] == "vec":
                memo[x] = prod(np.einsum("jab,jb->ja", value(a), value(v)) for a, v in x[1:])
            elif flip(x) in memo:
                memo[x] = memo[flip(x)].transpose(0, 2, 1)
            elif x[0] == "had":
                memo[x] = prod(value(a) for a in x[1:])
            else:
                memo[x] = (value(x[1]) * value(x[2])[:, None, :]) @ value(x[3])
                used[0] += 1
        return memo[x]
    off = 1 - np.eye(y.shape[1], dtype=y.dtype)
    sums = [sum(c * value(a)[:, :, None] * (1 if m is None else value(m)) * value(b)[:, None, :] for (a, m, b), c in terms.items()) * off / same
            for terms, same in plans]
    memo.clear()
    return sums[0], sums[1] + sums[2] + sums[2].transpose(0, 2, 1) + sums[3], used[0]


PLANS = [plan(s) for s in (SQUARE, HEXAGON, INNER, OUTER)]


def formula():
    rng, n = np.random.default_rng(1), 7
    y = np.triu(rng.integers(-9, 10, size=(3, n, n)), 1)
    y = y + y.transpose(0, 2, 1)
    want = [np.zeros(y.shape), np.zeros(y.shape)]
    closed = ((0, 4, [(0, 1), (1, 2), (2, 3), (3, 0)], 8), (1, 6, [(i, (i + 1) % 6) for i in range(6)], 12),
              (1, 5, [(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 0)], 8))
    for out, size, edges, same in closed:
        for v in permutations(range(n), size):
            for a, b in edges:
                rest = prod(y[:, v[c], v[d]] for c, d in edges if (c, d) != (a, b)) / same
                want[out][:, v[a], v[b]] += rest
                want[out][:, v[b], v[a]] += rest
    four, six, used = gradients(y, PLANS)
    walks = gradients(y, [plan(s, False) for s in (SQUARE, HEXAGON, INNER, OUTER)])
    good = np.allclose(four, want[0]) and np.allclose(six, want[1]) and not np.allclose(walks[0], want[0]) and not np.allclose(walks[1], want[1])
    print("1.", "ok  " if good else "FAIL", f"the gradients by {used} products of matrices meet enumeration on three weighted graphs with 7 vertices;",
          "the control, which lets vertices coincide, misses")
    return used


def steps(products):
    q = import_module("squares-quadratic")
    count = lambda block, k: q.IN["passes"] + log2(q.K) + 2 * block + log2(products * k ** 3 + k ** 2)
    print("2. log2 of the multiplications for all passes. A block of H coordinates from m = kH signs takes", products, "m^3 for the products")
    print("   and H m^2 for the two maps by W, and there are 2^59 * 2816 / H blocks")
    for key, bare in q.BARE.items():
        for t in q.DECRYPT:
            block, best = q.least_block(t, bare)[0], q.chance(t, bare, (q.RATIOS[-1], q.RATIOS[-1]))
            most = (q.bound_bits(t, bare) - (q.IN["cell"] + q.IN["opened"]) / best) / (q.IN["cell"] + q.DECRYPT[t])
            print(f"   {key}, {t} signers: most signs {most:.2f}, at H = 2^35 {count(35, most):.1f}, at the least block 2^{block:.1f} {count(block, most):.1f}")
    print(f"   One nat at second order is a drift of sqrt 2 deviations, which a threshold at half of it tells with advantage {erf(0.5):.2f}")


def play(row):
    """Seeds of m signs feed r attempts of h coordinates each. Gives the mean of shown coordinates, the second-order sum, the sum
    of the test and its variance on the true passes, with fresh public signs in the test and on a Gaussian nonce, and the clips."""
    m, r, h, p0, chi, seeds = row
    rng, alpha, (a, b) = np.random.default_rng([m, r, h]), 0.9, np.triu_indices(m, 1)
    w = np.linalg.qr(rng.normal(size=(len(a), r * h)))[0].T

    def sums(values):
        y = np.zeros((len(values), m, m))
        y[:, a, b] = y[:, b, a] = values
        four, six, _ = gradients(y, PLANS)
        return four[:, a, b], six[:, a, b]

    def rate(g):  # 4 M_4 + 6 M_6
        four, six = sums(g)
        return alpha ** 4 * ((four * g).sum() + 4 * (g ** 4).sum() / 6) + alpha ** 6 * (six * g).sum()
    whole = rate((w * w).sum(axis=0)[None])
    found, second, shown, clipped = np.zeros((3, 2)), 0.0, [], 0
    for gaussian in (False, True):
        for _ in range(seeds // 200):
            public, seed = rng.choice((-1.0, 1.0), size=(200, len(a))), rng.choice((-1.0, 1.0), size=(200, m))
            x = sqrt(alpha) * (rng.normal(size=(200, r * h)) if gaussian else (public * seed[:, a] * seed[:, b]) @ w.T)
            shift = alpha * sqrt(chi) * rng.normal(size=x.shape)
            chance = p0 * np.exp(-((2 * x + shift) * shift).reshape(200, r, h).sum(axis=2) / (2 * alpha))
            clipped += int((chance > 1).sum())
            seen = np.repeat(rng.random(chance.shape) < chance, h, axis=1)
            z, kept = x + shift + sqrt(1 - alpha) * rng.normal(size=x.shape), seen.any(axis=1)
            seen, public, u, y, g = seen[kept], public[kept], -shift[kept] / alpha, (seen * z)[kept] @ w, seen[kept] @ (w * w)
            if not gaussian:
                second += chi * (whole * len(g) if r == 1 else rate(g))
                shown += list(seen.sum(axis=1))
            for i, signs in ((2, public),) if gaussian else ((0, public), (1, rng.choice((-1.0, 1.0), size=public.shape))):
                four, six = sums(signs * y)
                grad = seen * ((signs * (alpha ** 2 * four + alpha ** 3 * six) - alpha ** 2 * (y ** 3 - 3 * g * y) / 3) @ w.T)
                found[i] += (u * grad).sum(), chi * (grad * grad).sum()
    return np.mean(shown), second, found, clipped


def plays():
    print("3. The drift is the sum of the test over its deviation under views that are free of the shifts, with standard error 1. alpha = 0.9.")
    print("   A row holds if the drift is over half of its second-order value and both controls are under 4.")
    rows = [(16, 1, 8, 1 / 4, 0.02, 160000), (32, 1, 16, 1 / 4, 0.01, 160000), (64, 1, 32, 1 / 4, 0.005, 128000), (24, 1, 8, 1 / 4, 0.02, 400000),
            (48, 1, 16, 1 / 4, 0.01, 400000), (32, 32, 1, 1 / 2, 0.04, 10000), (64, 64, 1, 1 / 2, 0.04, 8000), (48, 32, 1, 1 / 2, 0.04, 30000),
            (64, 128, 1, 1 / 4, 0.16, 4000)]
    with Pool() as pool:
        for (m, r, h, p0, chi, seeds), (shown, second, found, clipped) in zip(rows, pool.map(play, rows, 1)):
            drift, *controls = found[:, 0] / np.sqrt(found[:, 1])
            share = drift / sqrt(second)
            print("  ", "ok  " if share > 0.5 and max(map(abs, controls)) < 4 else "FAIL",
                  f"{seeds} seeds of {m} signs, {r} x {h} coordinates, p0 = {p0}, {shown:.1f} shown, chi sqrt(shown) = {chi * sqrt(shown):.2f}:",
                  f"drift {drift:.1f}, {share:.2f} +- {second ** -0.5:.2f} of second order (sum {found[0, 0] / second:.1f} times, variance {found[0, 1] / second:.1f} times);",
                  "controls: fresh public signs {:.1f}, a Gaussian nonce {:.1f};".format(*controls), f"clipped {clipped} of {2 * seeds * r}")


if __name__ == "__main__":
    steps(formula())
    plays()
