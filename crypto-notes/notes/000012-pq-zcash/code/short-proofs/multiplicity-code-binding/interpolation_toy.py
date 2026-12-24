# The interpolation of Theorem 1 over small fields. Builds the conditions (substitute, then clear a+v.b<mu), checks
# their support and their count per point, and solves for a nonzero Psi (here Q). Checks that the covered words are
# roots (all of them if p^k is small, else the planted ones), and counts the roots among 50 random words.
import random, itertools
from math import comb, factorial, prod
from fractions import Fraction as Fr
import numpy as np


def run(p, k, m, s, j0, l, W, A, N, seed):
    random.seed(seed)
    D = l * (k - 1)
    mu = D // A + 1
    om = [max(0, j - j0) for j in range(s)]
    v = [m + s - 1 - 2 * j if j < m else 0 for j in range(s)]
    u = [a + b for a, b in zip(om, v)]
    C = [[0] * s for _ in range(s)]
    for i in range(s):
        if i >= m:
            C[i][i] = 1
            continue
        pi = lambda e: prod(e - a for a in list(range(i)) + list(range(m, m + s - 1 - i))) % p
        n = pow(pi(i), -1, p)
        for j in range(s):
            C[i][j] = sum((-1) ** (j - e) * comb(j, e) * pi(e) * n for e in range(j + 1)) % p
    Ci = [[int(i == j) for j in range(s)] for i in range(s)]
    for i in range(s - 1, -1, -1):
        for j in range(i + 1, s):
            Ci[i] = [(x - C[i][j] * y) % p for x, y in zip(Ci[i], Ci[j])]
    bs = [
        b for b in itertools.product(range(l + 1), repeat=s) if sum(b) <= l and sum(o * x for o, x in zip(om, b)) <= W
    ]
    mons = [(a, b) for b in bs for a in range(D - (k - 1) * sum(b) + 1)]
    wt = lambda t: t[0] + sum(x * y for x, y in zip(v, t[1:]))

    def mul(P, Q):
        R = {}
        for a, x in P.items():
            for b, y in Q.items():
                t = tuple(i + j for i, j in zip(a, b))
                if wt(t) < mu:
                    R[t] = (R.get(t, 0) + x * y) % p
        return R

    jet = lambda f, x: tuple(sum(comb(e, j) * f[e] * pow(x, e - j, p) for e in range(j, k)) % p for j in range(m))
    fs = [tuple(random.randrange(p) for _ in range(k)) for _ in range(N // A)]
    pts = set()
    for f in fs:
        for x in random.sample(range(p), A):
            pts.add((x, jet(f, x)))
    while len(pts) < N:
        pts.add((random.randrange(p), tuple(random.randrange(p) for _ in range(m))))
    rows = []
    mx = 0
    z = (0,) * s
    for x, y in pts:
        Y = []
        for i in range(s):
            P = {(e - i,) + z: comb(e, i) * y[e] % p for e in range(i, m)}
            for j in range(i, s):
                if Ci[i][j]:
                    P[(j - i,) + tuple(int(t == j) for t in range(s))] = Ci[i][j]
            Y.append({t: c for t, c in P.items() if wt(t) < mu})
        Xp = {(0,) + z: x, (1,) + z: 1}
        loc = {}
        memo = {z: {(0,) + z: 1}}

        def yb(b):
            if b not in memo:
                i = next(t for t in range(s) if b[t])
                memo[b] = mul(yb(b[:i] + (b[i] - 1,) + b[i + 1 :]), Y[i])
            return memo[b]

        col = 0
        for b in bs:
            P = yb(b)
            for a in range(D - (k - 1) * sum(b) + 1):
                for t, c in P.items():
                    if c:
                        assert sum(o * q for o, q in zip(om, t[1:])) <= W + t[0]
                        loc.setdefault(t, {})[col] = c
                col += 1
                P = mul(P, Xp)
        mx = max(mx, len(loc))
        rows += list(loc.values())
    bound = Fr((mu + W + sum(u)) ** (s + 1), factorial(s + 1) * prod(u))
    assert mx <= bound
    M = np.zeros((len(rows), len(mons)), dtype=np.int64)
    for i, r in enumerate(rows):
        for c, x in r.items():
            M[i, c] = x
    rk = 0
    piv = []
    for c in range(M.shape[1]):
        nz = np.nonzero(M[rk:, c])[0]
        if len(nz) == 0:
            continue
        q = rk + nz[0]
        M[[rk, q]] = M[[q, rk]]
        M[rk] = M[rk] * pow(int(M[rk, c]), -1, p) % p
        f = M[:, c].copy()
        f[rk] = 0
        M = (M - np.outer(f, M[rk])) % p
        piv.append(c)
        rk += 1
        if rk == M.shape[0]:
            break
    free = [c for c in range(M.shape[1]) if c not in set(piv)]
    if not free:
        print('no Q', len(mons), len(rows), rk)
        return
    Q = np.zeros(len(mons), dtype=np.int64)
    for c in free:
        Q[c] = random.randrange(1, p)
    for r, c in enumerate(piv):
        Q[c] = -(M[r, free] @ Q[free]) % p
    Qb = {}
    for (a, b), c in zip(mons, Q):
        Qb.setdefault(b, []).append(int(c))

    def P0(f):
        H = [np.array([comb(e, j) * f[e] % p for e in range(j, k)] or [0]) for j in range(s)]
        tot = np.zeros(D + 1, dtype=np.int64)
        memo = {z: np.array([1])}

        def hb(b):
            if b not in memo:
                i = next(t for t in range(s) if b[t])
                memo[b] = np.convolve(hb(b[:i] + (b[i] - 1,) + b[i + 1 :]), H[i]) % p
            return memo[b]

        for b, cf in Qb.items():
            t = np.convolve(hb(b), cf) % p
            tot[: len(t)] += t
        return not (tot % p).any()

    cov = (
        [f for f in itertools.product(range(p), repeat=k) if sum((x, jet(f, x)) in pts for x in range(p)) >= A]
        if p**k < 2e5
        else fs
    )
    rnd = sum(P0(tuple(random.randrange(p) for _ in range(k))) for _ in range(50))
    print(
        (p, k, m, s, j0, l, W, A, N),
        'mu',
        mu,
        'mons',
        len(mons),
        'conds/pt',
        mx,
        'bound %.0f' % bound,
        'rank',
        rk,
        'covered',
        len(cov),
        'all roots',
        all(P0(f) for f in cov),
        'random roots',
        rnd,
        flush=True,
    )


for a in (
    (11, 4, 1, 2, 0, 6, 2, 10, 22, 1),
    (13, 4, 2, 2, 1, 6, 0, 4, 10, 2),
    (13, 6, 2, 3, 1, 5, 2, 6, 12, 3),
    (13, 6, 2, 3, 0, 5, 3, 7, 16, 4),
    (17, 8, 2, 4, 1, 4, 3, 10, 22, 5),
    (17, 9, 3, 4, 1, 4, 3, 7, 16, 6),
    (17, 9, 2, 5, 1, 3, 4, 13, 28, 7),
):
    run(*a)
