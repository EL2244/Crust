#!/usr/bin/env python3
"""Helped Moulin at f = T - 1: what clones of the signer that is never corrupted give to a later corruption of the others.

Run: python3 resets-helped-clones.py        (under a minute)
No helper is cloned (one clone of the signer and of each helper gives the key outright), and the same f signers serve all batches.
A snapshot of the signer on a ready batch is resumed many times before the batch and the approval expire. Each process gets
another reply to round 1 on all attempts, picks other challenges c and sends its padded shares of v(c), under the same E + r.
One process gets the true replies. Its accepted attempts show z, and z' = w - A z + c t, since w opens whole modulo q.
A later corruption of the other signers shows their stored shares and pairwise keys, which give the pads and, through the run
keys and the recorded deal, f more shares. So each v(c) shows.
Part 1 solves 384 values v(c) modulo P for u and for Gamma_1 to Gamma_127. Part 2 reads
u + 2 c Gamma = sum of 2 g^2 (z - e) s* as noisy equations in s, root by root, with Gamma_0 at its mean. Then A s1 = t - s2 gives s1.
A batch of 32 gives about 19 accepted attempts, and u is new in each, so each batch takes at most 384 resumptions (257 after the first).
Nonces are normal at the width of the specification. The test is not run: the identity does not read it, and it moves x by
under 0.053 of its width. The unknown variance of the dither is that of the parameter set if the corrupt signers are
rounding parties, which the coordinator can choose, and under twice that on other sets.
"""
import numpy as np

N, P, TAU, CAP = 256, 16476570255361, 49, 1250
SX = 472433829120 ** 0.5
G = np.array([5] * 5 + [20] * 6)
SE = np.array([11432] * 5 + [1810] * 6)
rng = np.random.default_rng(1)
ROOTS = np.exp(1j * np.pi * (2 * np.arange(N) + 1) / N)
V = ROOTS[:, None] ** np.arange(N)[None, :]
VI = np.linalg.inv(V.T)
ev = lambda a: a @ V.T


def times_conj(a, b):
    """a times the conjugate of b in Z[X]/(X^256 + 1), on Python integers."""
    out = [0] * N
    for j in range(N):
        if b[j]:
            for i in range(N):
                k = i - j
                out[k % N] += a[i] * b[j] if k >= 0 else -a[i] * b[j]
    return out


def challenge():
    while True:
        c = np.zeros(N, dtype=np.int64)
        c[rng.choice(N, TAU, replace=False)] = rng.choice([-1, 1], TAU)
        cc = np.rint((abs(ev(c.astype(float))) ** 2 @ VI).real).astype(np.int64)
        if (cc[1:128] ** 2).sum() <= CAP:
            return c, cc


def solve(rows):
    n = len(rows)
    for k in range(n):
        p = next((i for i in range(k, n) if rows[i][k]), None)
        if p is None:
            return None
        rows[k], rows[p] = rows[p], rows[k]
        inv = pow(rows[k][k], -1, P)
        rk = rows[k] = [x * inv % P for x in rows[k]]
        for i in range(n):
            m = rows[i][k]
            if i != k and m:
                rows[i] = rows[i][:k] + [(x - m * y) % P for x, y in zip(rows[i][k:], rk[k:])]
    return [r[n] for r in rows]


def part_one():
    s = rng.integers(-4, 5, (11, N)).tolist()
    x = np.rint(rng.normal(0, SX, (11, N))).astype(np.int64).tolist()
    u, gam = [0] * N, [0] * N
    for j in range(11):
        g = int(G[j])
        u = [a + g * b for a, b in zip(u, times_conj(x[j], s[j]))]
        gam = [a + g * g * b for a, b in zip(gam, times_conj(s[j], s[j]))]
    mask = int(rng.integers(0, P))
    rows = []
    for _ in range(384):
        c, cc = challenge()
        c, cc = c.tolist(), cc.tolist()
        v = (-12 * (sum(a * b for a, b in zip(c, u)) + TAU * gam[0] + 2 * sum(cc[j] * gam[j] for j in range(1, 128))) + mask) % P
        rows.append([-12 * a % P for a in c] + [-24 * cc[j] % P for j in range(1, 128)] + [1, v])
    got = solve(rows)
    return got is not None and got[:N] == [a % P for a in u] and got[N:N + 127] == [a % P for a in gam[1:128]]


def part_two(n, doses):
    s = rng.integers(-4, 5, (11, N)).astype(float)
    S = ev(s)
    x = rng.normal(0, SX, (n, 11, N))
    e = rng.normal(0, 1, (n, 11, N)) * (SE * doses ** 0.5)[None, :, None]
    C = ev(np.array([challenge()[0] for _ in range(n)], dtype=float))
    Z = ev(x / (2 * G)[None, :, None] + e) + C[:, None, :] * S[None]
    U = np.einsum("njk,jk->nk", ev(x) * G[None, :, None], S.conj())
    gam = (G[:, None] ** 2 * abs(S) ** 2).sum(0)
    gam += (G ** 2).sum() * N * 20 / 3 - gam.mean()
    left = U + 2 * C * gam[None]
    est = np.array([np.linalg.lstsq(Z[:, :, k] * (2 * G ** 2)[None, :], left[:, k], rcond=None)[0].conj() for k in range(N)]).T
    guess = (est @ VI).real
    return int((np.rint(guess[5:]) != s[5:]).sum()), (guess[5:] - s[5:]).std()


if __name__ == "__main__":
    print("384 challenges give u and Gamma_1 to Gamma_127:", "yes" if part_one() else "no")
    print("accepted attempts; unknown variance of the dither over that of the set; keys of 10 with all of s2 right; deviation of the estimate")
    for doses in (1, 2):
        for n in (19, 38, 57, 76, 114):
            runs = [part_two(n, doses) for _ in range(10)]
            print(f"{n}; {doses}; {sum(w == 0 for w, _ in runs)}; {np.mean([d for _, d in runs]):.2f}")
