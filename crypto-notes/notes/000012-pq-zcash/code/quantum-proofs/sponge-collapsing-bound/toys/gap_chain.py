# whole chain of the gap bound on true permutations, n = 8, one block, three calls; random second stages. usage:
# gap_chain.py c s trials
import itertools as it, numpy as np, scipy.sparse as sp, sys
from math import factorial as F, sqrt

n = 8
c, s = int(sys.argv[1]), int(sys.argv[2])
rng = np.random.default_rng(7)
X = range(n)
Pa = np.array(list(it.permutations(X)))
Pi = np.argsort(Pa, 1)
NP = len(Pa)
nm = n >> c
cut = lambda v: (v >> c) & ((1 << s) - 1)
R = [tuple(zip(a, b)) for k in range(4) for a in it.combinations(X, k) for b in it.permutations(X, k)]
ix = {D: i for i, D in enumerate(R)}
nr = len(R)
V = sp.hstack(
    [
        sp.csr_matrix(
            (np.full(NP, F(n - k) ** -0.5), (np.arange(NP), [m[tuple(r)] for r in Pa[:, list(a)]])), shape=(NP, len(m))
        )
        for k in range(4)
        for m in [{b: i for i, b in enumerate(it.permutations(X, k))}]
        for a in it.combinations(X, k)
    ]
).tocsr()
PR = {}
for k in (1, 2, 3):
    T = list(it.permutations(X, k))
    cs = {}
    A = np.zeros((k * len(T), len(T)))
    for j, t in enumerate(T):
        for i in range(k):
            A[cs.setdefault((i, t[:i] + t[i + 1 :]), len(cs)), j] = 1
    w, U = np.linalg.eigh(A.T @ A)
    U = U[:, w < 1e-8]
    PR[k] = (U @ U.T, np.array([[ix[tuple(sorted(zip(a, b)))] for b in T] for a in T]))
I_, J_, W_ = [], [], []
for j, D in enumerate(R):  # Gram operator G
    k = len(D)
    for i in range(k + 1):
        for A in it.combinations(range(k), i):
            for t in it.permutations(A):
                y = [e[1] for e in D]
                for a, b in zip(A, t):
                    y[a] = D[b][1]
                I_.append(ix[tuple(zip([e[0] for e in D], y))])
                J_.append(j)
                W_.append(F(n - k - i) / F(n - k))
G = sp.csc_matrix((W_, (I_, J_)))
lu = sp.linalg.splu(G)


def inv(Ph):  # harmonic psi with V psi = Ph
    M = V.T @ Ph
    o = np.zeros_like(M)
    o[0] = M[0]
    for k, (P, E) in PR.items():
        for q in range(M.shape[1]):
            o[E, q] = P @ M[E, q] @ P
    o = lu.solve(o)
    assert abs(V @ o - Ph).max() < 1e-10
    return o


val = np.full((2, n, nr), -1)
Ps = {}
for j, D in enumerate(R):
    for x, y in D:
        val[0, x, j] = y
        val[1, y, j] = x
for d in (0, 1):
    for a in X:
        I_, J_, W_ = [], [], []
        for j, D in enumerate(R):
            if val[d, a, j] < 0 and len(D) < 3:
                fr = [v for v in X if val[1 - d, v, j] < 0]
                I_ += [j] + [ix[tuple(sorted(D + (((a, v) if d == 0 else (v, a)),)))] for v in fr]
                J_ += [j] * (len(fr) + 1)
                W_ += [1] + [-len(fr) ** -0.5] * len(fr)
        Ps[d, a] = sp.csr_matrix((W_, (I_, J_)), shape=(nr, nr))
sg = np.array([[(-1) ** bin(e & y).count('1') for y in X] for e in X])
H = sg / sqrt(n)


def Op(d, a, e, v):
    if e == 0:
        return v
    K = lambda u: u - Ps[d, a] @ (Ps[d, a].T @ u)
    return K(np.where(val[d, a] >= 0, sg[e][val[d, a]], 0) * K(v))


dim = nm * n * 2
adr = [
    (q % 2, (q // 2) % n, [0, 1, 6, 7][(q // (2 * n)) % 4] if nm == 4 else [3, 5][(q // (2 * n)) % 2])
    for q in range(dim)
]
eps = 3 / (n - 6)
Zs = list(it.product((1, -1), repeat=nm - 1))
for tr in range(int(sys.argv[3])):
    am = rng.normal(size=nm)
    am /= np.linalg.norm(am)
    pr = np.zeros(len(Zs))
    pq = pr.copy()
    c0 = pr.copy()
    Ie = pr.copy()
    ee = pr.copy()
    sim = pr.copy()
    be = 0
    off = 0
    for d in range(1 << s):
        ty = [tuple(e for e in D if e[0] % (1 << c) == 0 and cut(e[1]) == d) for D in R]
        tid = {}
        lab = np.array([tid.setdefault(t, len(tid)) if len(t) == 1 else -1 for t in ty])
        I = lab >= 0
        O0 = lambda dd, a, e, v: (
            sum((lab == l) * Op(dd, a, e, (lab == l) * v) for l in set(lab[(abs(v) > 1e-14) & I]))
            if (abs(v) > 1e-14).any()
            else v
        )
        U = np.linalg.qr(rng.normal(size=(dim, dim)))[0]
        Q = np.linalg.qr(rng.normal(size=(dim, dim)))[0][:, : dim // 2]
        tru = []
        exa = []
        loc = []
        pin = []
        for m in range(nm):  # by linearity, one input at a time
            x = m << c
            Ph = np.zeros((NP, n))
            Ph[np.arange(NP), Pa[:, x]] = am[m] * (cut(Pa[:, x]) == d) / sqrt(NP)
            ps = inv(Ph)
            hold = np.stack([val[0, x] == v for v in X], 1)
            g = ps * hold * I[:, None]
            be += (ps * hold * ~I[:, None]).__pow__(2).sum()
            off += (ps * ~hold).__pow__(2).sum()

            def st2(S, call):
                S = S @ H
                S = np.stack([call(0, x, e, S[:, e]) for e in X], 1) @ H
                T = S @ U[m * 2 * n : m * 2 * n + n]
                return np.stack([call(*adr[q], T[:, q]) for q in range(dim)], 1)

            tru.append(st2(Ph, lambda dd, a, e, v: sg[e][(Pa, Pi)[dd][:, a]] * v))
            exa.append(inv(tru[-1]))
            loc.append(st2(ps, Op))
            pin.append(st2(g, O0))
        for i, Z in enumerate(Zs):
            f = lambda L: L[0] + sum(z * l for z, l in zip(Z, L[1:]))
            e = f(exa) - f(pin)
            q2 = lambda M: ((M @ Q) ** 2).sum()
            pr[i] += q2(f(tru))
            pq[i] += q2(f(exa))
            c0[i] += q2(f(pin))
            Ie[i] += (e[I] ** 2).sum()
            ee[i] += (e**2).sum()
            sim[i] += ((f(exa) - f(loc)) ** 2).sum()
    gap = abs(pr[0] - pr.mean())
    gq = abs(pq[0] - pq.mean())
    bd = 4 * sqrt(Ie.max()) + ee.max()
    assert np.ptp(c0) < 1e-12 and gq <= bd and (pq <= pr + 1e-12).all() and (pr <= (1 + eps) * pq).all()
    # fmt: off
    print(
        'c',
        c,
        's',
        s,
        'gap %.4f record gap %.4f bound %.3f spread of |QW0Zg|^2 %.0e |Ie| %.3f |e| %.3f beta %.3f off %.3f sim %.3f Pr/|Qpsi|^2 %.3f'
        % (
            gap, gq, bd, np.ptp(c0), sqrt(Ie.max()), sqrt(ee.max()), sqrt(be), sqrt(off), sqrt(sim.max()),
            (pr / pq).max(),
        ),
    )
    # fmt: on
    sys.stdout.flush()
