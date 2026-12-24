# Classical queries in an adaptive order: L steps, a flag string and an own address for each step, later steps diagonal
# in used ones.
import numpy as np, math, itertools
from numpy.linalg import norm, qr, solve, eigh

rng = np.random.default_rng(5)


def haar(n, s=None):
    z = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    if s is None:
        return qr(z)[0]
    w, v = eigh((z + z.conj().T) / 2 / math.sqrt(n))
    return (v * np.exp(1j * s * w)) @ v.conj().T


def case(n, L, q, eps, tau, drop):
    fl = [f for f in itertools.product([0, 1], repeat=L) if f.count(0) == q]
    qc = L - q
    B_ = list(itertools.product(range(n), range(len(fl)), *[range(n)] * L, range(2)))
    W = len(B_)
    G = 1 << n
    F = np.array([fl[b[1]] for b in B_])
    own = np.array([b[2 : 2 + L] for b in B_])
    com = np.array([b[0] for b in B_])
    used = np.where(F == 1, own, com[:, None])
    am = lambda b: math.sqrt(eps if b else 1 - eps)
    ops = []
    for t in range(L):
        key = [tuple(F[i, : t + 1]) + tuple(own[i, : t + 1]) for i in range(W)]
        U = np.zeros((W, W), complex)
        for k in set(key):
            s = [i for i in range(W) if key[i] == k]
            U[np.ix_(s, s)] = haar(len(s), rng.choice([None, 0.6]))
        loc = {(z, b): haar(2) for z in range(n) for b in range(2)}
        o = []
        for g in range(G):
            O = np.zeros((W, W), complex)
            for i in range(0, W, 2):
                O[i : i + 2, i : i + 2] = loc[used[i, t], g >> used[i, t] & 1]
            o.append(U @ O)
        ops.append(o)
    At = [None] * L + [[np.eye(W)] * G]
    for t in range(L - 1, -1, -1):
        At[t] = [At[t + 1][g] @ ops[t][g] for g in range(G)]
    s0 = haar(W)[:, 0]
    phi = np.concatenate([np.prod([am(g >> z & 1) for z in range(n)]) * At[0][g] @ s0 for g in range(G)])
    Lam = 2 * q + math.sqrt(qc + 1)
    tot = 0
    pd = 0
    wd = 0
    for z in range(n):

        def col(t, m):
            S = np.zeros((G * W, G // 2 * W), complex)
            r = 0
            for g in range(G):
                if g >> z & 1:
                    continue
                for b in range(2):
                    gg = g | b << z
                    S[gg * W : (gg + 1) * W, r * W : (r + 1) * W] = am(b) * At[t][gg] * m[None, :]
                r += 1
            return S @ S.conj().T

        J = np.ones(W)
        Ps = 0
        for t in range(L):
            f = J * (F[:, t] == 1) * (own[:, t] == z)
            Ps = Ps + (col(L, f) if drop else col(t, f))
            J = J - f
        fr = [(math.sqrt(qc + 1), Ps + col(L, J))]
        for k in range(1, q + 1):
            m = [(F[:, t] == 0) * ((F[:, : t + 1] == 0).sum(1) == k) * 1.0 for t in range(L)]
            fr += [(1, sum(col(t + s, m[t]) for t in range(L))) for s in (0, 1)]
        pd = max([pd] + [norm(P @ P - P, 2) for _, P in fr])
        Bm = sum(w * P for w, P in fr) / Lam
        keep = np.where((np.tile(com, G) == z) & (rng.random(G * W) < 0.8))[0]
        Bk = Bm[np.ix_(keep, keep)]
        c = phi[keep]
        tot += np.real(c.conj() @ solve(Bk + tau * np.eye(len(c)), c)) / Lam**2
        d = np.where(np.repeat([g >> z & 1 for g in range(G)], W)[keep] == 1)[0]
        wd = max(wd, norm(Bk[np.ix_(d, d)], 2) / eps)
    return tot, pd, wd


for n, L, q in [(2, 2, 1), (3, 2, 1), (2, 3, 1), (2, 3, 2), (2, 3, 0)]:
    r = [case(n, L, q, rng.choice([0.5, 0.1, 0.01]), rng.choice([1e-2, 1e-4, 1e-6]), 0) for _ in range(12)]
    c = [case(n, L, q, 0.5, 1e-6, 1)[0] for _ in range(4)]
    print(
        "cells",
        n,
        "steps",
        L,
        "quantum",
        q,
        "max ratio %.3f projector defect %.0e |DS|^2/eps %.6f; control without rewinding to the first classical query: max ratio %.1f"
        % (*[max(x[j] for x in r) for j in range(3)], max(c)),
        flush=True,
    )
