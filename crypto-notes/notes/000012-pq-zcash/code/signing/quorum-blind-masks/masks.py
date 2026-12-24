"""Answer sizes for quorum-blind masks, and Theorem 1 checked in small cases."""

import random
from functools import lru_cache
from itertools import combinations
from math import ceil, comb, log2

import numpy as np


class Field:
    """GF(256) or a small prime field, by tables."""

    def __init__(self, q):
        self.q = q
        a, b = np.indices((q, q))
        if q == 256:
            self.add = self.sub = a ^ b
            self.mul = np.zeros_like(a)
            for k in range(8):
                self.mul ^= a * (b >> k & 1)
                a = (a << 1) ^ (a >> 7) * 0x11B
        else:
            self.add, self.sub, self.mul = (a + b) % q, (a - b) % q, a * b % q
        self.inv = (self.mul == 1).argmax(axis=1)

    def dot(self, xs, ys):
        s = 0
        for x, y in zip(xs, ys):
            s = self.add[s, self.mul[x, y]]
        return s

    def at(self, p, x):
        """Evaluate a polynomial, given with its constant term first."""
        s = 0
        for c in reversed(p):
            s = self.add[self.mul[s, x], c]
        return s

    def vanishing(self, roots):
        p = [1]
        for r in roots:
            p = [self.sub[a, self.mul[r, b]] for a, b in zip([0] + p, p + [0])]
        return p

    def rank(self, M):
        M, r = M.copy(), 0
        for k in range(len(M)):
            cols = M[k].nonzero()[0]
            if len(cols):
                c = cols[0]
                row = self.mul[self.inv[M[k, c]], M[k]]
                M[k + 1 :] = self.sub[M[k + 1 :], self.mul[M[k + 1 :, c, None], row]]
                r += 1
        return r


def check(K, N, t, g):
    e, points = N - t, range(1, N + 1)
    sets = list(combinations(points, g))
    entries = list(combinations(range(e, -1, -1), g - 1))  # d_1 > ... > d_(g-1)
    secrets = [d[1:] for d in entries if d[0] == e]
    o, L = len(entries), len(secrets)
    assert o * (g - 1) == L * (e + 1)

    weight = {}
    for i in points:
        p = K.vanishing(j for j in points if j != i)
        weight[i] = K.mul[p[0], K.inv[K.at(p, i)]]

    @lru_cache(None)
    def det(ds, G):
        """det[j^d] for d in ds and j in G."""
        if not ds:
            return 1
        return K.dot([K.at([0] * ds[0] + [1], j) for j in G], [cofactor(j, ds[1:], G) for j in G])

    def cofactor(i, ds, G):
        """The coefficient of w_G in W(delta_i, X^d for d in ds)."""
        if i not in G:
            return 0
        x = det(ds, tuple(j for j in G if j != i))
        return K.sub[0, x] if G.index(i) % 2 else x

    M = {i: np.array([[cofactor(i, d, G) for G in sets] for d in entries]) for i in points}

    # Open: random shares and masks, every quorum.
    w = [random.randrange(K.q) for _ in sets]
    f = {u: [random.randrange(K.q) for _ in range(t)] for u in secrets}
    y = {(i, d): K.dot(row, w) for i in points for d, row in zip(entries, M[i])}
    for i in points:
        for u in secrets:
            y[i, (e,) + u] = K.add[y[i, (e,) + u], K.mul[weight[i], K.at(f[u], i)]]

    def answer(i, d, u):
        if d in u:
            return 0
        ds = tuple(sorted(u + (d,), reverse=True))
        return K.sub[0, y[i, ds]] if ds.index(d) % 2 else y[i, ds]

    for S in combinations(points, t):
        pi = K.vanishing(k for k in points if k not in S)
        for u in secrets:
            ys = [K.dot(pi, [answer(i, d, u) for d in range(e + 1)]) for i in S]
            assert K.dot([K.at(pi, i) for i in S], ys) == K.mul[pi[0], f[u][0]]

    # With t - 1 corruptions one answer makes a quorum, and f(0) determines f.
    for c in range(t - 1):
        for C in combinations(points, c):
            honest = [i for i in points if i not in C]
            unknown = [k for k, G in enumerate(sets) if not set(G) & set(C)]

            def masks(A):
                return np.vstack([M[i][:, unknown] for i in A])

            # One answer short of a quorum, the unknown masks have full rank.
            for A in combinations(honest, t - c - 1):
                assert K.rank(masks(A)) == o * len(A)

            # If everyone answers, they absorb each change to f that is zero at 0 and on C.
            hs = [K.vanishing(C + (0,) * k) for k in range(1, t - c)]
            shifts = np.array(
                [
                    [K.mul[weight[i], K.at(h, i)] * (d == (e,) + u) for i in honest for d in entries]
                    for h in hs
                    for u in secrets
                ]
            )
            span = masks(honest).T
            assert K.rank(np.vstack([span, shifts])) == K.rank(span)


def size(t, N, g):
    """Bytes in one answer for a 32-byte secret, in whole blocks of one-byte elements."""
    e = N - t
    return ceil(32 / comb(e, g - 2)) * comb(e + 1, g - 1)


print("Bytes per answer (seeds per member): g = 2, g = 3, g = e + 2, named masks")
for t, N in (3, 5), (7, 10), (14, 20):
    cells = [f"{size(t, N, g)} ({comb(N - 1, g - 1)})" for g in (2, 3, N - t + 2)]
    print(f"{t} of {N}:", ", ".join(cells + [str(32 * comb(N - 1, t - 1))]))

print(
    "Seeds at 14 of 20, g = 2, 3, 8: bytes kept",
    [32 * comb(19, g - 1) for g in (2, 3, 8)],
    "dealt at g = 8",
    comb(20, 8),
)
for t, N in (7, 10), (14, 20):
    e, bits = N - t, ceil(256 / (N - t))  # g = 3: one block of e secrets and C(e + 1, 2) entries
    one, rate = ceil(bits * comb(e + 1, 2) / 8), 32 * (e + 1) // 2
    print(f"{t} of {N}, g = 3: one block over 2^{bits} elements {one} bytes, the rate alone {rate}")
for lam, q in (256, 64), (256, 126), (256, 128), (384, 128):
    print(f"Quantum bound (b), {lam}-bit seeds, 2^{q} queries: 2^{1 + q - lam // 2}")
for g in 2, 8:
    loss = 2 * sum(comb(20, c) * comb(20 - c, g) for c in range(14))
    print(f"Adaptive corruptions with a PRF, 14 of 20, g = {g}: factor 2^{log2(loss):.2f}")

random.seed(1)
for q in 11, 256:
    K = Field(q)
    cases = [(N, t, g) for N in range(2, 8) for t in range(2, N + 1) for g in range(2, N - t + 3)]
    for case in cases:
        check(K, *case)
    print(f"GF({q}): all {len(cases)} choices of (N, t, g) with N <= 7 pass")
