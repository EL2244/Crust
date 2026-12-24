#!/usr/bin/env python3
# tags as a bad coin on random provers, and the search of Wr. l=4 tag cells (values 0..2, tag = 0), t=2 strata, R=1, a=2
# or 1; coin cell = 8 pairs (O,C); register o logs a coin.
import numpy as np, itertools as it

rng = np.random.default_rng(5)
d = 3
l = 4
rho = [(O, c) for O in it.product((0, 1), (2, 3)) for c in O]
nr = 8
wd = 2


def haar(n):
    q, r = np.linalg.qr(rng.standard_normal((n, n)) + 1j * rng.standard_normal((n, n)))
    return q


F = np.array([[np.exp(2j * np.pi * i * j / d) for j in range(d)] for i in range(d)]) / np.sqrt(d)
I = np.eye(d)


def kron(*a):
    r = np.eye(1)
    for x in a:
        r = np.kron(r, x)
    return r


H = np.array(list(it.product(range(d), repeat=l)))
nh = len(H)
na = nr * wd  # order: coin, A=(o,work), tags


def bound(a):
    P = np.ones((d, d)) / d
    best = 9
    for th in (1, 1.5, 2, 3, 4, 8):
        acc = np.zeros(nh)
        for O, c in rho:
            off = [j for j in range(l) if j not in O]
            w = th ** np.maximum((H[:, off] == 0).sum(1) - a + 1, 0)
            acc += (H[:, c] == 0) / w
        N = kron(*[P if j in off else I for j in range(l)])
        if a == 2:
            N = np.eye(nh) - kron(*[I - P if j in off else I for j in range(l)])
        best = min(best, np.linalg.eigvalsh(N @ np.diag(w) @ N)[-1] * acc.max() / nr)
    return best


def step(v, U):
    return np.einsum('chab,cbhk->cahk', U, v)  # controlled on coin and tag values


def Rb(v, inv=0):
    o = v.copy()
    for x, (O, c) in enumerate(rho):
        M = kron(*[I if j == c else (F if inv else F.conj().T) for j in range(l)])
        o[:, x * wd : (x + 1) * wd] = np.einsum('gh,cahk->cagk', M, v[:, x * wd : (x + 1) * wd])
    return o


for a in (2, 1):
    e = bound(a)
    D = np.zeros((nr, na, nh))
    for x, (O, c) in enumerate(rho):
        D[x, x * wd : (x + 1) * wd] = ((H[:, c] == 0) & ((H[:, [j for j in range(l) if j not in O]] != 0).sum(1) < a))[
            None
        ]
    out = []
    ctl = []
    for rep in range(6):
        for bad in (0, 1):
            U = np.array(
                [
                    [
                        np.kron(np.roll(np.eye(nr), c, 0), np.eye(wd))
                        @ (np.kron(np.eye(nr), haar(wd)) if rep % 2 else np.eye(na))
                        for h in range(nh)
                    ]
                    for c in range(nr)
                ]
            )

            def A(v, inv=0):  # bad: the prover may rewrite tag cell C after the coin (control)
                if not inv:
                    v = step(v, U)
                    if bad:
                        v = Rb(
                            np.stack([np.einsum('gh,ahk->agk', kron(*[F.conj().T] * l), v[c]) for c in range(nr)]), 1
                        )
                    return Rb(v)
                v = Rb(v, 1)
                if bad:
                    v = Rb(v)
                    v = np.stack([np.einsum('gh,ahk->agk', kron(*[F] * l), v[c]) for c in range(nr)])
                return step(v, U.conj().transpose(0, 1, 3, 2))

            v = rng.standard_normal((nr, na, nh, 1)) + 0j
            for _ in range(60):
                v = D[..., None] * v
                v = A(v, 1)
                v = np.repeat(v.mean(0, keepdims=True), nr, 0)
                v = D[..., None] * A(v)
                n = np.linalg.norm(v)
                v /= n
            (ctl if bad else out).append(round(n, 4))
    print('a', a, 'bound', round(e, 4), '|D A P|^2', out, 'control', ctl)
# Wr as exact searches over counts: one marked key is found surely, two keys need not be
from math import *


def run(g, keys):  # keys: list of numbers of true entries; chance that all runs miss
    M = 2 ** ceil(log2(comb(g, 2)))
    k = sum(comb(c, 2) for c in keys)
    miss = 1
    for c in range(2, g + 1):
        th = asin(sqrt(comb(c, 2) / M))
        j = ceil(pi / 4 / th - 0.5)
        s = sin(pi / 2 / (2 * j + 1)) / sin(th)
        t = asin(min(1, s * sqrt(k / M)))
        miss *= cos((2 * j + 1) * t) ** 2
    return miss


print(
    'miss, one key',
    max(run(g, [c]) for g in range(3, 60) for c in range(2, g + 1)),
    'two keys',
    max(run(g, [2, 2]) for g in range(4, 60)),
    'none',
    run(20, [1]),
)
