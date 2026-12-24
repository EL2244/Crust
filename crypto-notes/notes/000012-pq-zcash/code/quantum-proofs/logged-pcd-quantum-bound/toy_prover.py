# Toy provers: a leaf with a challenge under a top node (depth 1). K=GF(4), colliding digests and names.
# Ft is the filter of Test, gam the search kernel of the read.
import numpy as np, itertools, sys
from scipy.linalg import expm

mul = np.array([[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]])
tr = np.array([0, 0, 1, 1])
inv = [0, 1, 3, 2]
pre = {0: [1, 2], 1: [3, 0]}
ValL = {0: [1, 2], 1: [3], 2: [2]}
nm1 = {0: 0, 1: 1, 2: 0}


def fun(B, f):
    e, v = np.linalg.eigh(B)
    return (v * f(np.clip(e, 0, 1))) @ v.T


def Ft(tau):
    lam = 1 + 2 * tau - 2 * np.sqrt(tau * (1 + tau))
    e0 = int(np.ceil(5 / -np.log(lam)))
    p = lam ** np.arange(e0)
    p /= p.sum()
    return lambda x: abs(np.exp(2j * np.outer(np.arcsin(np.sqrt(x)), np.arange(e0))) @ p) ** 2


def gam(x, m, n):
    th = np.arcsin(np.sqrt(np.clip(x, 0, 1)))
    j = np.arange(1, n + 1)
    s = np.sin(th)
    S = np.where(s[:, None] > 1e-9, np.sin(2 * np.outer(th, j)) / np.maximum(s, 1e-9)[:, None], 2 * j[None, :])
    C = np.cos(2 * np.outer(th, j))
    c = C @ C.T / n
    g = sum(c**k for k in range(m))
    return 1 + np.outer(np.cos(th), np.cos(th)) * (S @ S.T / n) * g


class Toy:
    def __init__(t, kap, sched, seed, mix):
        rng = np.random.default_rng(seed)
        t.cells = ['L', 'N0', 'N1']
        dims = [3, 4, 4]
        rd = [3, 2, 4, 2]
        t.dims = dims
        t.os = list(itertools.product(*[range(x) for x in rd]))
        ix = {o: i for i, o in enumerate(t.os)}
        D = len(t.os)
        t.Gs = list(itertools.product(*[range(x) for x in dims]))

        def query(k, G):  # permutation of the workspace; address is preserved
            g = dict(zip(t.cells, G))
            P = np.zeros(D, int)
            for i, o in enumerate(t.os):
                r, s, y, f = o
                w = pre[nm1[r]][s]
                if k == 'L':
                    r = (r + g['L']) % 3
                if k == 'N':
                    a = g['N%d' % nm1[r]]
                    y ^= mul[a, w]
                    f = (f + (a == 0)) % rd[3]
                P[i] = ix[(r, s, y, f)]
            return P

        def rot():
            a = rng.normal(size=(D, D))
            return expm(kap * (a - a.T) / np.sqrt(2 * D))

        q = len(sched)
        Us = [rot() for _ in range(q + 1)]
        v0 = np.zeros(D)
        for s in range(2):
            v0[ix[(0, s, 0, 0)]] = [mix, 1][s]
        Pm = np.zeros((D, D))  # after the leaf query flip s at rho=1 so that the honest word is valid
        for i, o in enumerate(t.os):
            Pm[ix[(o[0], o[1] ^ (o[0] == 1)) + o[2:]], i] = 1
        k = sched.index('L')
        Us[k + 1] = Us[k + 1] @ Pm
        v0 = Us[0] @ (v0 / np.linalg.norm(v0))
        t.q = q
        t.T = np.zeros((q + 1, len(t.Gs), D, D))
        phi = np.zeros((len(t.Gs), D))
        for n, G in enumerate(t.Gs):
            M = np.eye(D)
            t.T[q, n] = M
            for i in range(q, 0, -1):
                M = (M @ Us[i])[:, query(sched[i - 1], G)]
                t.T[i - 1, n] = M
            phi[n] = M @ v0
        t.S = []
        t.path = []
        for n, G in enumerate(t.Gs):
            for i, o in enumerate(t.os):
                p = t.acc(o, dict(zip(t.cells, G)))
                if p:
                    t.S.append((n, i))
                    t.path.append(p)
        t.phi = np.array([phi[n, i] for n, i in t.S]) / np.sqrt(len(t.Gs))
        t.b = t.phi @ t.phi

    # returns the path: list of (first point, content, record, symbol, challenge), and the top's body
    def acc(t, o, g):
        r, s, y, f = o
        w = pre[nm1[r]][s]
        if r != g['L']:
            return None
        z = 'N%d' % nm1[r]
        a = g[z]
        nat = 'any' if a == 0 else (mul[y, inv[a]] if mul[y, inv[a]] in ValL[r] else 'rej')
        nv = [w, 'any'][f]
        if nv != nat:
            return None
        return ([('L', 'x', ('L', r), None, r), (z, ('L', r), (z, y, nv), y, a)], w)

    def bodies(t, rec):
        return ValL[rec[1]]

    def B(t, z, idx, w):
        k = t.cells.index(z)
        M = np.zeros((len(idx), len(idx)))
        grp = {}
        for a, i in enumerate(idx):
            G = t.Gs[t.S[i][0]]
            grp.setdefault(G[:k] + G[k + 1 :], []).append(a)
        for g in grp.values():
            for tt in range(t.q + 1):
                R = np.array([t.T[tt, t.S[idx[a]][0], t.S[idx[a]][1]] for a in g])
                M[np.ix_(g, g)] += w[tt] * R @ R.T / t.dims[k]
        return M
