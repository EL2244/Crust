#!/usr/bin/env python3
# pairs of shares at true sizes (GF(2^16), t=128, 8 polynomials); SHAKE256 stands for h. Reader only; no prover.
import numpy as np, hashlib, itertools as it

rng = np.random.default_rng(2)
E = np.zeros(131072, np.int64)
L = np.zeros(65536, np.int64)
x = 1
for i in range(65535):
    E[i] = E[i + 65535] = x
    L[x] = i
    x <<= 1
    if x >> 16:
        x ^= 0x1100B
mul = lambda a, b: np.where((a == 0) | (b == 0), 0, E[L[a] + L[b]])
inv = lambda a: E[65535 - L[a]]


def pw(a, n):
    r = np.ones_like(a)
    for _ in range(n):
        r = mul(r, a)
    return r


X = np.arange(65536)
sg = pw(X, 8) ^ pw(X, 4) ^ pw(X, 2) ^ X
b = pw(sg, 16)
t = 128


def ev(c, P):
    r = np.zeros((c.shape[0], len(P)), np.int64)
    for k in range(c.shape[1] - 1, -1, -1):
        r = mul(r, P[None]) ^ c[:, k : k + 1]
    return r


def lag(O, j):  # weights of the interpolant of degree < t on O at j
    d = O ^ j
    D = O[:, None] ^ O[None]
    np.fill_diagonal(D, 1)
    return E[(L[d].sum() - L[d] - L[D].sum(1)) % 65535]


red = lambda v: np.bitwise_xor.reduce(v, axis=-1)
ch = lambda k: hashlib.shake_256(k.astype('<u2').tobytes()).digest(64)


def prep(O, sO, j, s):  # s - I(j) = k0 u + k1 w, u, w the defects of b, Xb
    w = lag(O, j)
    return s ^ red(mul(sO, w[None])), b[j] ^ red(mul(b[O], w)), mul(b[j], j) ^ red(mul(mul(b[O], O), w))


def key(p, q):
    det = mul(p[1], q[2]) ^ mul(p[2], q[1])
    i = inv(det)
    return np.stack([mul(mul(p[0], q[2]) ^ mul(q[0], p[2]), i), mul(mul(p[0], q[1]) ^ mul(q[0], p[1]), i)])


def dec(O, sO, ent, c):
    P = [(j, prep(O, sO, j, s)) for j, s in ent]
    for (j, p), (k, q) in it.combinations(P, 2):
        if j != k and ch(key(p, q)) == c:
            return key(p, q)


res = {}
for rep in range(12):
    K = rng.integers(0, 65536, (2, 8))
    low = rng.integers(0, 65536, (8, t))
    O = np.arange(t) * 512 + rng.integers(0, 512, t)
    sh = lambda P, ex=0: ev(low, P) ^ mul(
        K[0][:, None] ^ mul(K[1][:, None], P[None]) ^ mul(ex, mul(P, P)[None]), b[P][None]
    )
    off = rng.choice(np.setdiff1d(X, O), 24, replace=False)
    junk = [(j, rng.integers(0, 65536, 8)) for j in off[2:]] + [(off[0], rng.integers(0, 65536, 8))]
    for nm, g, ex in (('two true', 2, 0), ('one true', 1, 0), ('none', 0, 0), ('degree t+2, all true', 24, 7)):
        ent = [(j, sh(np.array([j]), ex)[:, 0]) for j in off[:g]] + (junk if g < 24 else [])
        r = dec(O, sh(O, ex), ent, ch(K))
        res.setdefault(nm, []).append(r is not None and (r == K).all())
    # hiding: another key fits the same opened shares with degree < t below it
    K2 = rng.integers(0, 65536, (2, 8))
    d = sh(O) ^ mul(K2[0][:, None] ^ mul(K2[1][:, None], O[None]), b[O][None])
    j = off[0]
    s2 = red(mul(d, lag(O, j)[None])) ^ mul(K2[0] ^ mul(K2[1], j), b[j])
    j2 = off[1]
    s3 = red(mul(d, lag(O, j2)[None])) ^ mul(K2[0] ^ mul(K2[1], j2), b[j2])
    res.setdefault('any key fits O', []).append((key(prep(O, sh(O), j, s2), prep(O, sh(O), j2, s3)) == K2).all())
print({k: '%d/%d' % (sum(v), len(v)) for k, v in res.items()})
# search: exact dilution for each count C(i,2) of marks; calls an entry (two a turn, two for the test) against 28
from math import *

turns = lambda c, M: ceil(pi / 4 / asin(sqrt(c / M)) - 0.5)
T = [(comb(i, 2), M) for M in (2**10, 2**19, 2**30) for i in range(2, 46)]
print('angle only lowered', all(pi / 2 / (2 * turns(c, M) + 1) <= asin(sqrt(c / M)) + 1e-15 for c, M in T))
calls = lambda g: sum(
    2 * turns(comb(i, 2), 2 ** (comb(g, 2) - 1).bit_length()) + 2 for i in range(2, min(g, 2**16) + 1)
)
print('calls / g', [(g, round(calls(g) / g, 1)) for g in (2**k + 1 for k in (4, 10, 14, 16, 20, 40))])
# constants of the tag game
for a in (1, 2):
    print(
        'constant of the tag game, a =',
        a,
        max(
            a * sum(comb(i, k) * comb(a - 1, k) * 2.0 ** (-16 * (a - 1 - k)) / factorial(i - k) for k in range(a))
            for i in range(a, 40)
        ),
    )
