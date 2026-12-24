#!/usr/bin/env python3
# tag game, one free cell. Alternating maximisation over states and cell-controlled unitaries against the weight bound.
import numpy as np, itertools as it
from math import comb

rng = np.random.default_rng(1)


def run(t, sg, R, d, p=None, free=1, iters=60):
    # value 0 = the tag Y; p: two-point model
    l = t * sg
    plus = np.ones(d) / np.sqrt(d) if p is None else np.array([np.sqrt(p), np.sqrt(1 - p)])
    H = np.array(list(it.product(range(d), repeat=l)))
    m = H == 0
    n = len(H)
    P = np.outer(plus, plus)

    def app(M, F, j):
        return np.moveaxis(np.tensordot(M, F, axes=(1, j)), 0, j)

    def Sp(F, O):
        off = [j for j in range(l) if j not in O]
        F = F.reshape((d,) * l + (-1,))
        G0 = F
        for j in off:
            G0 = app(P, G0, j)
        out = G0.copy()
        if free:
            for j in off:
                G = F
                for k in off:
                    G = app(P if k != j else np.eye(d) - P, G, k)
                out += G
        return out.reshape(n, -1)

    rho = [(O, C) for O in it.product(*[range(s * sg, (s + 1) * sg) for s in range(t)]) for C in it.combinations(O, R)]
    best = 0
    for rep in range(3):
        a = rng.random(n) * (m.sum(1) <= R + 1 + rep)
        a /= np.linalg.norm(a)
        Gs = [rng.standard_normal((n, l + 1)) for _ in rho]
        for _ in range(iters):
            v = 0
            na = np.zeros(n)
            for i, (O, C) in enumerate(rho):
                M = m[:, list(C)].all(1)
                g = np.linalg.norm(Gs[i], axis=1) + 1e-300
                G = Sp((a * M / g)[:, None] * Gs[i], O)
                Gs[i] = G + 1e-12 * rng.standard_normal(G.shape)
                v += (G**2).sum()
                na += np.linalg.norm(G, axis=1) * M
            a = na / np.linalg.norm(na)
        best = max(best, v / len(rho))
    bd = 9
    for th in (1, 1.5, 2, 3, 4, 6, 8, 16, 32, 64):
        acc = np.zeros(n)
        nr = 0
        for k, (O, C) in enumerate(rho):
            I = m[:, [j for j in range(l) if j not in O]].sum(1)
            w = float(th) ** np.maximum(I - free, 0)
            acc += m[:, list(C)].all(1) / w
            if k == 0:
                x = Sp(rng.standard_normal((n, 1)), O)
                for _ in range(200):
                    x = Sp(w[:, None] * x, O)
                    nr = np.linalg.norm(x)
                    x /= nr
        bd = min(bd, nr * acc.max() / len(rho))
    pi = 1 / comb(t, R) / sg**R
    print(
        't',
        t,
        'stratum',
        sg,
        'R',
        R,
        'd',
        d,
        'p',
        p,
        'free',
        free,
        'found %.5f bound %.5f (R+1)^free pi %.5f' % (best, bd, (R + 1) ** free * pi),
        'OK' if best <= bd * (1 + 1e-9) else 'VIOLATION',
        flush=True,
    )


for a in [(2, 2, 1, 3), (2, 2, 1, 5), (2, 3, 1, 3), (2, 3, 2, 3), (3, 2, 1, 3), (3, 2, 2, 3), (2, 3, 1, 4)]:
    run(*a)
    run(*a, free=0)
for p in (0.1, 1e-2, 1e-4):
    for a in [(2, 4, 1), (3, 3, 2), (3, 3, 1), (2, 5, 1)]:
        run(*a, 2, p, iters=40)
