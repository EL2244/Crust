# one run that joins energy, start, epochs, Test gaps and Find (r = 1, exact channel). Checks W <= Psi + z0 + z + 1.623
# sum mu ups + Pr[Co]
# 'ext': coin names one of 4 places, one value each, two filled places decode (eps 1/4). 'eqv': one place, 5 values,
# accept iff value = coin (eps 1/5), equivocal prover
import numpy as np, math, itertools, sys
from numpy.linalg import eigh, qr
from channel import dephase, Ft

rng = np.random.default_rng(1)
e0 = 2.0**-10
near = lambda d, e: qr(np.eye(d) + e * (rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))))[0]


def run(kind, noise, dens, nu=1e4, l0=0.1, J=5):
    d = 4 if kind == 'ext' else 5
    dw = 2 if kind == 'ext' else d
    eps = 1 / d
    n = dw * d
    O = np.zeros((n, n), complex)
    for c in range(d):
        j = [w * d + c for w in range(dw)]
        O[np.ix_(j, j)] = near(dw, noise) @ (np.roll(np.eye(dw), c, 0) if kind == 'eqv' else np.eye(dw))
    P = np.kron(np.eye(dw), np.ones((d, d)) / d)
    pi = [
        j
        for j in range(n)
        if (j // d == j % d if kind == 'eqv' else j // d == 0 or rng.random() < 0.3) and rng.random() < dens
    ]
    m = len(pi)
    if m < 2:
        return None
    SS = (0.9 * O @ P @ O.conj().T + 0.1 * P)[np.ix_(pi, pi)]
    s, V = eigh(SS)
    s = np.clip(s, 0, 1)
    f = lambda x: (V * x) @ V.conj().T
    al = 1 + math.sqrt(nu * eps / (1 + l0))
    G = 1 + nu * eps / (al - 1)
    nj = 1 + al / nu
    c = math.sqrt(al / nu / nj)
    nb = nu + G + 3
    H = np.block(
        [
            [c * c * f(nu * (1 - s) + G), -c * nu * f(np.sqrt(s * (1 - s)))],
            [-c * nu * f(np.sqrt(s * (1 - s))), f(nu * s + G)],
        ]
    ) + e0 * np.eye(2 * m)
    I = np.hstack([np.eye(m) / math.sqrt(nj), np.zeros((m, m))])
    om = [(j % d, 0) if kind == 'ext' else (0, j % d) for j in pi]
    N = 4 if kind == 'ext' else 1
    nv = 1 if kind == 'ext' else d
    lam, W = eigh(H)
    x = W[:, 0]
    psi = lam[0]
    if psi > 0.8:
        return None
    st = {(): np.outer(x, x.conj())}
    z = 0
    gap = 0
    for e in range(J):
        mu = 1.63 ** (e - J)
        m1 = mu / 3
        eta = mu / 1000
        z += eta * (2.24 * N + 2.05)
        new = {}
        for tb, r in st.items():
            emp = [p for p in range(N) if p not in dict(tb)]
            if not emp:
                new[tb] = new.get(tb, 0) + r
                continue
            bx = list(itertools.product(range(-1, nv), repeat=len(emp)))
            ix = {b: i for i, b in enumerate(bx)}
            B = len(bx)
            T = np.zeros((m * B, m * B))
            IB = np.kron(I, np.eye(B))
            for i, (p, v) in enumerate(om):
                if p in emp:
                    k = emp.index(p)
                    for b in bx:
                        T[i * B + ix[b], i * B + ix[b]] += m1 * (3 if b[k] < 0 else 2)
                        if b[k] < 0:
                            q = ix[b[:k] + (v,) + b[k + 1 :]]
                            T[i * B + q, i * B + ix[b]] += m1
                            T[i * B + ix[b], i * B + q] += m1
            l2, W2 = eigh(np.kron(H, np.eye(B)) + IB.T @ T @ IB)
            W0 = W2[0::B]
            cc = W0.conj().T @ r @ W0
            ee, a1, a2, K = dephase(l2, nb, eta)
            R = W2 @ (cc * (a1.T @ a1 + (a2.T @ a2) * K)) @ W2.conj().T
            for b in bx:
                t = tuple(sorted(tb + tuple((p, v) for p, v in zip(emp, b) if v >= 0)))
                new[t] = new.get(t, 0) + R[ix[b] :: B, ix[b] :: B]
            if nv > 1:
                l3, W3 = eigh(H + 2 * m1 * I.T @ I)
                Bq = (W3 * np.sqrt(l3)) @ W3.conj().T
                th = 0.894 * eta / m1
                g = m1 * math.sqrt(th)
                nn = 2 * math.sqrt(nb) + 7
                tau = (m1 * th / nn) ** 2
                Z = lambda a, b: np.zeros((a, b))
                M = 2 * m
                for q in np.where(((a1**2 + a2**2) * np.real(np.diag(cc))).sum(1) > 1e-8)[0]:
                    S = (
                        np.block(
                            [
                                [g * np.eye(m), Z(m, M), Z(m, M)],
                                [Z(m, m), g * I, Z(m, M)],
                                [-m1 * I.T, -ee[q] * np.eye(M), 2 * Bq],
                                [Z(M, m), 2 * Bq, -4 * np.eye(M)],
                            ]
                        )
                        / nn
                    )
                    u, sv, _ = np.linalg.svd(S)
                    L = (2 * u[:m] + u[m:M]) / math.sqrt(5)
                    F = (L * Ft(np.r_[sv**2, np.zeros(len(u) - len(sv))], tau)) @ L.conj().T
                    rr = I @ W0 @ (cc * (np.outer(a1[q], a1[q]) + np.outer(a2[q], a2[q]) * K)) @ W0.conj().T @ I.T
                    gap += mu * np.real(np.trace(F @ rr) - np.diag(F) @ np.diag(rr))
        st = new
    co = 0
    for tb, r in st.items():
        D = np.real(np.diag(I @ r @ I.T))
        t = dict(tb)
        co += sum(D[i] for i, (p, v) in enumerate(om) if p in t and (len(t) >= 2 if kind == 'ext' else t[p] != v))
    return psi, 1 - psi - 1.63**-J - z, co, 1.623 * gap


for kind in ('ext', 'eqv'):
    for noise, dens in ((0, 1), (0.1, 1), (0.3, 1), (0.1, 0.8), (1, 0.9)):
        a = np.array([x for x in (run(kind, noise, dens) for _ in range(4)) if x])
        if len(a):
            k = np.argmin(a[:, 2] + a[:, 3] - a[:, 1])
            print(
                kind,
                noise,
                dens,
                "cases",
                len(a),
                "tightest: start %.3f owed %.3f, Co %.3f, games %.3f" % tuple(a[k]),
                flush=True,
            )
