#!/usr/bin/env python3
"""module_toy.py p d A n w trials seed drop: the general bound on modules (repeated factors, shared with the claim), masks, repeated abscissas; s=1, all functionals gamma. Checks duality, whole sets, the four kinds of bad gamma, the weights."""

import numpy as np, itertools, random, sys
from math import comb, factorial, exp

p, d, A, n, w, T = map(int, sys.argv[1:7])
random.seed(int(sys.argv[7]))
Ab = A - d
r = Ab - 1 - int(sys.argv[8])
R = lambda m: random.randrange(m)


def rref(M):
    M = [[int(y) % p for y in x] for x in M]
    k = 0
    for c in range(len(M[0]) if M else 0):
        i = next((i for i in range(k, len(M)) if M[i][c] % p), None)
        if i is None:
            continue
        M[i], M[k] = M[k], M[i]
        s = pow(M[k][c], -1, p)
        M[k] = [x * s % p for x in M[k]]
        for i in range(len(M)):
            if i != k and M[i][c] % p:
                f = M[i][c]
                M[i] = [(x - f * y) % p for x, y in zip(M[i], M[k])]
        k += 1
    return M[:k]


def ker(B, I):
    a = len(I[0])
    return [x[a:] for x in rref([list(i) + list(b) for b, i in zip(B, I)]) if not any(x[:a])]


mul = lambda a, b: [int(x) % p for x in np.convolve(a, b)]
ev = lambda f, x: sum(c * pow(x, i, p) for i, c in enumerate(f)) % p
dg = lambda f: max([i for i, a in enumerate(f) if a], default=-99)


def dm(a, b):
    a = list(a)
    e = dg(b)
    q = [0] * len(a)
    for i in range(len(a) - 1, e - 1, -1):
        f = a[i] * pow(int(b[e]), -1, p) % p
        q[i - e] = f
        for j in range(e + 1):
            a[i - e + j] = (a[i - e + j] - f * b[j]) % p
    return q, a


def gcd(a, b):
    while dg(b) >= 0:
        a, b = b, dm(a, b)[1]
    return a


irr = [[a, b, 1] for a in range(p) for b in range(p) if all(ev([a, b, 1], x) for x in range(p))][:3]


def module(blocks):
    N = sum(len(b) - 1 for b in blocks)
    X = np.zeros((N, N), int)
    o = 0
    for b in blocks:
        m = len(b) - 1
        for i in range(m - 1):
            X[o + i + 1, o + i] = 1
        X[o : o + m, o + m - 1] = [-c % p for c in b[:-1]]
        o += m
    return X


def act(f, v, X):
    s = np.zeros(len(v), int)
    for c in reversed(list(f)):
        s = (X @ s + c * v) % p
    return s


def order(v, X):
    K = []
    while len(rref(K + [list(v)])) > len(K):
        K.append(list(v))
        v = X @ v % p
    return len(K)


def interp(xs, ys):
    o = np.zeros(len(xs), int)
    for x, y in zip(xs, ys):
        f = [1]
        for z in xs:
            if z != x:
                f = mul(f, [-z % p, 1])
        o = (o + y * pow(int(ev(f, x)), -1, p) * np.array(f)) % p
    return [int(x) for x in o]


def red(v):
    g = v[0]
    for f in v[1:]:
        g = gcd(g, f)
    v = [dm(f, g)[0] for f in v]
    s = pow(int(v[0][dg(v[0])]), -1, p)
    return tuple(tuple(int(c) * s % p for c in f[: dg(f) + 1]) if dg(f) >= 0 else () for f in v)


nrm = lambda v: max(dg(v[0]), max(dg(f) for f in v[1:]) - d)
bad = [0] * 8
cnt = [0] * 8
mx = [0] * 8
for it in range(T):
    m = random.choice(irr)
    b1 = random.choice([[mul(m, m)], [m, m], [m, random.choice(irr)], [m]])
    b2 = [random.choice(irr)]
    X = module(b1 + b2)
    N = len(X)
    N1 = N - 2
    O = R(2) if p ** (N + 1) < 2e5 else 0
    ner = random.choice([6, 40])
    D0 = random.choice([[1], [1], [R(p), 1], m])
    fs = [[[R(p) for _ in range(d + len(D0))] for _ in range(w)] for _ in range(2)]
    P = set()
    while len(P) < n:
        x = len(P) if R(5) else R(p)
        f = fs[R(ner) < 2]
        e = ev(D0, x)
        P.add((x, tuple(ev(g, x) * pow(int(e), -1, p) % p if e and R(ner) else R(p) for g in f)))
    P = sorted(P)
    psi = [np.array([R(p) * (R(4) > 0) for _ in range(N)]) for _ in range(w)]
    if w > 1 and R(2):
        psi[-1] = random.choice([0 * psi[-1], act(m, psi[-1], X)])
        P = sorted({(x, u[:-1] + (R(p),)) for x, u in P}) if R(2) else P
    inv = lambda M: np.array([x[N:] for x in rref([list(a) + list(b) for a, b in zip(M % p, np.eye(N, dtype=int))])])
    t = sum(act(f, y, X) for f, y in zip(fs[0], psi)) % p
    DX = np.array([act(D0, y, X) for y in np.eye(N, dtype=int)]).T
    v = inv(DX) @ t % p if len(rref(DX)) == N else t
    v = (
        v + random.choice([0 * v, 0 * v, act(m, np.array([R(p) for _ in range(N)]), X), np.array([0] * N1 + [1, R(p)])])
    ) % p
    df = lambda f: (sum(act(g, y, X) for g, y in zip(f[1:], psi)) - act(f[0], v, X)) % p
    q = {
        z: list(inv(z[0] * np.eye(N, dtype=int) - X) @ df([[1]] + [[u] for u in z[1]]) % p) + list(z[1][:O]) for z in P
    }
    G = np.array(list(itertools.product(range(p), repeat=N + O)))
    sets = lambda j: [S for S in itertools.combinations(P, j) if len({z[0] for z in S}) == j]

    def data(S):
        xs = [z[0] for z in S]
        j = len(S) - d
        lam = [pow(int(np.prod([x - y for y in xs if y != x], dtype=object)) % p, -1, p) for x in xs]
        I = rref(
            [[sum(l * pow(z[0], e, p) * q[z][c] for l, z in zip(lam, S)) % p for c in range(N + O)] for e in range(j)]
        )
        V = [
            [[int(i == e) for i in range(j)]] + [interp(xs, [pow(z[0], e, p) * z[1][i] for z in S]) for i in range(w)]
            for e in range(j)
        ]
        fl = [sum(f, []) for f in V]
        un = lambda K: [[x[:j]] + [x[j + i * len(S) : j + (i + 1) * len(S)] for i in range(w)] for x in K]
        return (
            I,
            un(ker(fl, [list(df(f)) + [g[-1] for g in f[1 : 1 + O]] for f in V])),
            un(ker(fl, [list(df(f)[:N1]) for f in V])),
        )

    kill = lambda I: ~((G @ np.array(I).T % p).any(axis=1)) if I else np.ones(len(G), bool)
    two = lambda K: len({red(f) for f in K}) > 1
    C = {}
    for i in range(r + 1):
        for S in sets(d + i + 1):
            xs = [z[0] for z in S]
            for e in range(i + 1):
                for D in itertools.product(range(p), repeat=e):
                    f = red(
                        [list(D) + [1]] + [interp(xs, [ev(list(D) + [1], z[0]) * z[1][k] for z in S]) for k in range(w)]
                    )
                    if f not in C:
                        C[f] = max(
                            0,
                            A - sum(all(ev(g, z[0]) == ev(f[0], z[0]) * u % p for g, u in zip(f[1:], z[1])) for z in P),
                        )
    E = exp(n / p)
    wt = {f: p ** -(nrm(f) + u) * E * n**u / factorial(u) for f, u in C.items() if nrm(f) + u <= r}
    od = {f: order(np.r_[df(f)[:N1], 0, 0], X) for f in wt}
    st = max(wt, key=lambda f: wt[f] * p ** -od[f], default=None)
    r0 = R(2)
    k = [np.zeros(len(G), bool) for _ in range(5)]
    k3 = {}
    seen = {}
    for S in sets(A):
        I, K, _ = data(S)
        nu = len(I)
        cnt[0] += 1
        bad[0] += nu != Ab - len(K)
        z = kill(I)
        if nu > r:
            k[1] |= z
        elif two(K):
            k[2] |= z
        else:
            f = red(K[0])
            U = tuple(y for y in S if any(ev(g, y[0]) != ev(f[0], y[0]) * u % p for g, u in zip(f[1:], y[1])))
            cnt[5] += 1
            bad[5] += nu < nrm(f) + len(U) + order(df(f), X) or f not in wt or seen.setdefault((f, U), I) != I
            if f != st:
                k3[f] = k3.get(f, False) | z
            elif nrm(f) > r0 or df(f)[N1:].any():
                k[4] |= z
    B = {
        1: p ** -(r + 1) * len(sets(d + r + 1)) / comb(A - r - 1, d),
        4: E * p ** -min(r0 + 1, 2),
        2: sum(
            p**-nu / comb(A - nu - 2, d)
            for nu in range(min(r, Ab - 2) + 1)
            for S in sets(d + nu + 2)
            for K in [data(S)[2]]
            if len(K) >= 2 and two(K)
        ),
    }
    for i, x, y in [(i, k[i].mean(), B[i]) for i in B] + [(3, z.mean(), wt[f] * p ** -od[f]) for f, z in k3.items()]:
        if x:
            cnt[i] += 1
            bad[i] += x > y + 1e-12
            mx[i] = max(mx[i], x / y)
    for f, g in itertools.islice(itertools.combinations(sorted(wt, key=lambda f: od[f])[:14], 2), 60):
        pad = lambda a, b: [(x - y) % p for x, y in itertools.zip_longest(a, b, fillvalue=0)]
        b = [pad(mul(f[0], y or [0]), mul(g[0], x or [0])) for x, y in zip(f[1:], g[1:])]
        cnt[6] += 1
        bad[6] += order(np.r_[(sum(act(h, y, X) for h, y in zip(b, psi)) % p)[:N1], 0, 0], X) > od[f] + od[
            g
        ] or not any(map(any, b))
print(
    sys.argv[1:],
    'bad/cases (max ratio): duality, kinds 1-4, whole sets, pair order:',
    ' '.join('%d/%d (%.2f)' % t for t in list(zip(bad, cnt, mx))[:7]),
    flush=True,
)
