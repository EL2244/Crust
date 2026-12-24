"""Baselines under the same cost unit. A = label slots per compression (5 wide: 96B minus key id; 4 plain).
Cost excludes the message digest call (1 for every scheme). N counts compressions without PRF calls."""

import numpy as np, math, itertools
from scipy.stats import binom
from scipy.special import logsumexp, gammaln

LN2 = math.log(2)


def mix(q, M, f):
    if M == 1:
        return -f(np.array([float(q)]))[0] / LN2
    hi = int(min(q, max(600, 6 * q / M)))
    r = np.arange(1, hi + 1)
    return -logsumexp(binom.logpmf(r, q, 1 / M) + f(r.astype(float))) / LN2


def sizes(A, mx):
    s = set()
    for d in range(0, 14):
        for b in range(1, A + 1):
            for c in range(1, A + 1):
                x = A**d * b * c
                if x <= mx:
                    s.add(x)
    return sorted(s)


dep = lambda x, A: 0 if x == 1 else math.ceil(math.log(x) / math.log(A) - 1e-12)


def fors(q, N, S, A, lam, M0=None):
    best = None
    for M in ([M0] if M0 else sizes(A, N // 64)):
        inst = min(S, N / M) if not M0 else S
        for k in range(6, 130):
            tmax = int(inst / k * (A - 1) / A)
            for d in range(1, 14):
                t = min(A**d, tmax)
                if t <= A ** (d - 1):
                    break
                c = dep(M, A) + math.ceil((k - 1) / (A - 1)) + k * (d + 1)
                if best and c >= best[0]:
                    break
                if mix(q, M, lambda r: k * np.log(-np.expm1(r * np.log1p(-1 / t)))) >= lam:
                    best = (c, M, k, t)
    return best


def octo(A, D, K, V, top):
    """log-free float DP: F[k,v]=#k-subsets of leaves with v inner nodes on their paths (scaled)"""
    F = np.zeros((K + 1, V + 1), dtype=np.longdouble)
    F[0, 0] = 1
    F[1, 0] = 1

    def mul(X, Y):
        Z = np.zeros_like(X)
        for i in range(K + 1):
            if not X[i].any():
                continue
            for j in range(K + 1 - i):
                if Y[j].any():
                    Z[i + j] += np.convolve(X[i], Y[j])[: V + 1]
        return Z

    for l in range(D):
        G = F
        for _ in range((top if l == D - 1 else A) - 1):
            G = mul(G, F)
        H = np.zeros_like(G)
        H[0, 0] = 1
        H[1:, 1:] = G[1:, :-1]
        F = H
    return F


lC = lambda n, k: gammaln(n + 1) - gammaln(k + 1) - gammaln(n - k + 1)
OC = {}


def pors(q, N, S, A, lam, g, credit):
    best = None
    for D in range(3, 9):
        for top in range(2, A + 1):
            t = A ** (D - 1) * top
            if t * A / (A - 1) > min(S, N):
                continue
            M = int(N / (t * A / (A - 1)))
            ks = [
                k
                for k in range(8, 49)
                if mix(q, M, lambda r: np.minimum(0, lC(np.minimum(r * k, t), k) - lC(t, k))) + credit >= lam
            ]
            if not ks:
                continue
            k = ks[0]
            if (A, D, top) not in OC:
                OC[(A, D, top)] = octo(A, D, 48, 260, top)
            cdf = np.cumsum(OC[(A, D, top)][k])
            ok = np.nonzero(np.log(cdf + 1e-300).astype(float) - lC(t, k) >= -g * LN2)[0]
            if len(ok) == 0:
                continue
            c = dep(M, A) + int(ok[0]) + k
            if not best or c < best[0]:
                best = (c, M, k, t)
    return best


def cube(A, lam, Nmax):
    best = None
    for w in (2, 3, 4, 6, 8, 16):
        p = [1] + [0] * 200
        for v in range(1, 400):
            n = [0] * 201
            s = 0
            for d in range(201):
                s += p[d]
                if d >= w:
                    s -= p[d - w]
                n[d] = s
            p = n
            if v * (w - 1) + v / (A - 1) > Nmax:
                break
            for d in range(201):
                if p[d] >= 2**lam:
                    c = d + math.ceil((v - 1) / (A - 1))
                    if not best or c < best[0]:
                        best = (c, v, w, d, v * (w - 1) + math.ceil((v - 1) / (A - 1)))
                    break
    return best


def pm(x, y, V):
    z = [0] * (V + 1)
    for i, a in enumerate(x):
        if a:
            for j in range(V + 1 - i):
                z[i + j] += a * y[j]
    return z


def treecut(costs, K, V):
    """T_k has children T_{k-c}; returns list (nodes, counts by size)"""
    T = {}
    N = {}
    for k in range(0, K + 1):
        p = [1] + [0] * V
        n = 1
        for c in costs:
            if k - c >= 0:
                p = pm(p, T[k - c], V)
                n += N[k - c]
        T[k] = [1] + p[:V]
        N[k] = n
    return T, N


if __name__ == "__main__":
    for A, lam in ((5, 128), (4, 128), (2, 256), (3, 256), (4, 256)):
        v = next(v for v in range(1, 400) if math.comb(A * v, v) // ((A - 1) * v + 1) >= 2**lam)
        print(
            'A', A, 'lam', lam, 'FussCatalan min v', v, 'hypercube', cube(A, lam, 2000), cube(A, lam, 400), flush=True
        )
    for A, lam, V in ((5, 128, 70), (4, 128, 80), (2, 256, 200)):
        fr = {}
        for costs in itertools.combinations_with_replacement(range(1, 6 if A > 2 else 5), A):
            if costs[0] > 2:
                continue
            T, N = treecut(costs, {5: 16, 4: 20, 2: 26}[A] * costs[0], V)
            for k in T:
                if N[k] > 2**16:
                    break
                vs = [v for v in range(V + 1) if T[k][v] >= 2**lam]
                if vs and (vs[0] not in fr or N[k] < fr[vs[0]][0]):
                    fr[vs[0]] = (N[k], costs, k)
        print('treecut OTS A', A, [(v, fr[v]) for v in sorted(fr)][:16], flush=True)
    for A in (5, 4):
        for lq, lN in ((12, 22.3), (12, 26.3)):
            N = int(2**lN)
            q = 2**lq
            for g in (0, 12):
                o = cube(A, 128, 400)
                M1 = int(N / o[4])
                f = fors(q, N, 2**15, A, 128 - g, M0=M1)
                print(
                    'A',
                    A,
                    'lq',
                    lq,
                    'lN',
                    lN,
                    'g',
                    g,
                    'FORS S=2^15',
                    fors(q, N, 2**15, A, 128 - g),
                    'FORS cached',
                    fors(q, N, N, A, 128 - g),
                    'SPHINCS d=1',
                    f and (f[0] + o[0], f),
                    flush=True,
                )
            print(
                '   PORS+FP g=12 nocredit',
                pors(q, N, 2**15, A, 128, 12, 0),
                pors(q, N, N, A, 128, 12, 0),
                'credit',
                pors(q, N, 2**15, A, 128, 12, 12),
                pors(q, N, N, A, 128, 12, 12),
                flush=True,
            )
