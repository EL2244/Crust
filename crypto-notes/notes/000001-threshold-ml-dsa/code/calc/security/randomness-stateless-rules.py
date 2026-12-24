#!/usr/bin/env python3
"""For proofs/stateless-rules.md: a slot that a signer keeps empty, and the chance that a challenge meets given slots.
Run: python3 randomness-stateless-rules.py

The play is Lemma 2 modulo p = 7681, where X^256 + 1 splits, on one polynomial with coefficients in [-4, 4]."""
import hashlib
import itertools
import math

import numpy as np

p, n, tau, B = 7681, 256, 49, 4
psi = next(x for x in (pow(g, (p - 1) // 512, p) for g in range(2, p)) if pow(x, 256, p) == p - 1)
roots = [pow(psi, 2 * k + 1, p) for k in range(n)]
V = np.array([[pow(r, i, p) for i in range(n)] for r in roots], dtype=np.int64)
W = np.array([[pow(r, -i % 512, p) for r in roots] for i in range(n)], dtype=np.int64) * pow(n, -1, p) % p
ntt = lambda a: V @ (a % p) % p
centred = lambda a: (a + p // 2) % p - p // 2
draw = lambda *x: np.random.default_rng(list(hashlib.sha256(repr(x).encode()).digest()))


def ball(*x):
    r, c = draw("c", *x), np.zeros(n, dtype=np.int64)
    c[r.choice(n, tau, replace=False)] = r.choice([-1, 1], tau)
    return c


def fill(slots, empty):
    """The short polynomials with the given values outside the empty slots, by (2B + 1)^k trials."""
    k, base = len(empty), W @ slots % p
    found = []
    for head in itertools.product(range(-B, B + 1), repeat=k):
        rows = [[int(W[i][j]) for j in empty] + [int(head[i] - base[i]) % p] for i in range(k)]
        for a in range(k):  # the matrix is a Vandermonde matrix, so each pivot is a unit after a swap
            b = next(i for i in range(a, k) if rows[i][a])
            rows[a], rows[b] = rows[b], rows[a]
            rows[a] = [x * pow(rows[a][a], -1, p) % p for x in rows[a]]
            for i in range(k):
                if i != a:
                    rows[i] = [(x - rows[i][a] * y) % p for x, y in zip(rows[i], rows[a])]
        s = centred((base + sum(rows[a][k] * W[:, empty[a]] for a in range(k))) % p)
        if np.abs(s).max() <= B:
            found.append(s)
    return found


def replays(seed, block):
    """Three rows y0 + rho u + c s, with y0, u and the unit rho uniform, so that sums wrap. Vectors are held by slots.
    With block, the signer passes only challenges that vanish in slot 0."""
    r, rows = draw("keys", seed), []
    s, y0, u = r.integers(-B, B + 1, n), r.integers(0, p, n), r.integers(0, p, n)
    for k in itertools.count():
        r = draw("answer", seed, k)
        rho, own = r.integers(1, p, n), r.integers(0, p, n)
        c = ball(seed, ((y0 + rho * u + own) % p).tobytes())
        if not block or V[0] @ c % p == 0:
            rows.append((rho, ntt(c), (y0 + rho * u + ntt(c) * ntt(s)) % p))
        if len(rows) == 3:
            break
    weights = [rows[(i + 1) % 3][0] - rows[(i + 2) % 3][0] for i in range(3)]  # they cancel y0 and u in each slot
    d, b = (sum(w * row[e] for w, row in zip(weights, rows)) % p for e in (1, 2))
    empty = [int(i) for i in np.flatnonzero(d == 0)]
    found = fill(np.array([int(y) * pow(int(x), -1, p) % p if x else 0 for x, y in zip(d, b)]), empty)
    return len(empty), len(found) == 1 and bool((found[0] == s).all())


r = [replays(i, True) for i in range(6)]
print("three replays, a signer that keeps slot 0 empty: empty slots", [k for k, _ in r], "; key after the trials", sum(w for _, w in r), "of 6")
r = [replays(i, False) for i in range(100)]
print("control, no such rule: no empty slot in", sum(k == 0 for k, _ in r), "of 100; key", sum(w for _, w in r), "of 100")
lq, ks = math.log2(8380417), range(1, 9)
even = math.log2(math.comb(128, tau) / math.comb(256, tau))
print("ML-DSA-65, log2 of the chance that a challenge has only even exponents:", round(even, 1))
print("bits by which this chance times q^-ceil(k/2) exceeds q^-k, k = 1 to 8:", [round(even + (k // 2) * lq, 1) for k in ks])
