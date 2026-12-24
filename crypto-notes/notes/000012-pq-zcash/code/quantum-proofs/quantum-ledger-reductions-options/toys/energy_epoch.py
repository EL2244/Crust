# Dephase and one epoch as an exact channel (ratio 1.63; the Test gap enters when a place has several values; boxes
# other than (3,2,1) are controls). E = subspace of ambient (sector 0 of dim D, sector 1 of dim D1); H of norm nb >> 1
# With box (3,2,1), the first ratio printed must be at most 1 (Lemma S4.4). The controls use wrong box weights, and may
# exceed 1.
import numpy as np, math, itertools, sys
from numpy.linalg import eigh, qr

rng = np.random.default_rng(int(sys.argv[1]))
e0 = 2.0**-10
haar = lambda n: qr(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))[0]
from channel import dephase, Ft


def case(kind, nval, mu, box=(3, 2, 1), N=2, D=5, D1=2, nb=1e4):
    om = [{p: (i % nval if p == 0 else 0) for p in range(N) if p == 0 or rng.random() < 0.6} for i in range(D)]
    De = D + D1 - 1
    I = haar(D + D1)[:, :De] if kind != 'sup' else np.eye(D + D1)[:, :De]
    eta = mu / 1000
    m1 = mu / 3
    U = haar(De)
    if kind == 'sup':
        U = np.eye(De, dtype=complex)
        U[:D, :D] = np.exp(2j * np.pi * np.outer(np.arange(D), np.arange(D)) / D) / math.sqrt(D)
    if kind == 'weak':
        om = [om[0]] + [{}] * (D - 1)
        I = np.eye(D + D1)[:, :De]
        U = qr(np.roll(np.eye(De), 1, 0) + 0.12 * rng.random() * haar(De))[0]
    ev = {
        'rand': np.r_[rng.random(De - 1) * 0.6, nb - 3],
        'dense': np.r_[0.1 + np.arange(De - 1) * mu / 4 * rng.random(), nb - 3],
        'sup': np.r_[0, np.ones(De - 2) * 5, nb - 3],
        'weak': np.r_[0.05, 0.05 + rng.random(De - 2) * mu, nb - 3],
        'edge': np.r_[1 - 1.5 * mu + rng.random(De - 1) * 1.5 * mu, nb - 3],
    }[kind] + e0
    H = (U * ev) @ U.conj().T
    bx = list(itertools.product(*[range(-1, nval if p == 0 else 1) for p in range(N)]))
    ix = {b: i for i, b in enumerate(bx)}
    B = len(bx)
    A = D + D1
    act = [mu * len(w) < 1 for w in om]
    IB = np.kron(I, np.eye(B))

    def term(p, flat):
        T = np.zeros((A * B, A * B))
        for i, w in enumerate(om):
            if act[i] and p in w:
                for b in bx:
                    T[i * B + ix[b], i * B + ix[b]] += m1 * (box[1] if flat or b[p] >= 0 else box[0])
                    if b[p] < 0 and not flat:
                        c = ix[b[:p] + (w[p],) + b[p + 1 :]]
                        T[i * B + c, i * B + ix[b]] += m1 * box[2]
                        T[i * B + ix[b], i * B + c] += m1 * box[2]
        return IB.conj().T @ T @ IB

    Vp = np.diag([0.0 if i >= D or act[i] else 1.0 for i in range(A)])
    H0 = np.kron(H + I.conj().T @ Vp @ I, np.eye(B))
    Hp = H0 + sum(term(p, 0) for p in range(N))
    x0 = np.kron(U[:, 0], np.eye(B)[0])
    before = np.real(x0.conj() @ Hp @ x0)
    if before > 1:
        return None
    lam, W = eigh(Hp)
    c = W.conj().T @ x0
    e, a1, a2, K = dephase(lam, nb, eta)
    cc = np.outer(c, c.conj())
    R = W @ (cc * (a1.T @ a1 + (a2.T @ a2) * K)) @ W.conj().T
    pen = np.diag([min(1, 1.63 * mu * sum(b[p] < 0 for p in om[i])) if i < D else 0 for i in range(A) for b in bx])
    after = np.real(np.trace((np.kron(H, np.eye(B)) + IB.conj().T @ pen @ IB) @ R)) + 1 - np.real(np.trace(R))
    wt = a1**2 + a2**2 * np.diag(K)
    res = (wt * (e[:, None] - lam[None, :]) ** 2).sum(0) / (eta**2 * (1 + lam) / 2)
    l4 = (1 - wt.sum(0) + wt.sum(0) * lam - np.minimum(lam, 1)) / (2 * eta)
    ups = 0
    if nval > 1:  # Test gap at place 0, Dirac form
        k = [j for j in range(De * B) if bx[j % B][0] < 0]
        ka = [j for j in range(A * B) if bx[j % B][0] < 0]
        J = IB[np.ix_(ka, k)]
        Hq = (Hp - term(0, 0) + term(0, 1))[np.ix_(k, k)]
        l2, W2 = eigh(Hq)
        Bq = (W2 * np.sqrt(l2)) @ W2.conj().T
        n1, n2 = len(ka), len(k)
        Th = [
            np.diag([1.0 if j // B < D and act[j // B] and om[j // B].get(0) == m else 0 for j in ka])
            for m in range(nval)
        ]
        T = sum(Th)
        th = 0.894 * eta / m1
        g = m1 * math.sqrt(th)
        nn = 2 * math.sqrt(nb) + 7
        tau = (m1 * th / nn) ** 2
        Z = lambda a, b: np.zeros((a, b))
        for q in np.where((wt * abs(c) ** 2).sum(1) > 1e-9)[0]:
            S = (
                np.block(
                    [
                        [g * np.eye(n1), Z(n1, n2), Z(n1, n2)],
                        [Z(n1, n1), g * T @ J, Z(n1, n2)],
                        [-m1 * J.conj().T @ T, -e[q] * np.eye(n2), 2 * Bq],
                        [Z(n2, n1), 2 * Bq, -4 * np.eye(n2)],
                    ]
                )
                / nn
            )
            u, s, _ = np.linalg.svd(S)
            s2 = np.r_[s**2, np.zeros(len(u) - len(s))]
            L = (2 * u[:n1] + u[n1 : 2 * n1]) / math.sqrt(5)
            F = (L * Ft(s2, tau)) @ L.conj().T
            r = W @ (cc * (np.outer(a1[q], a1[q]) + np.outer(a2[q], a2[q]) * K)) @ W.conj().T
            r = J @ r[np.ix_(k, k)] @ J.conj().T
            ups += np.real(np.trace(F @ T @ r @ T) - sum(np.trace(F @ t @ r @ t) for t in Th))
    bd = eta * (2.24 * N + 2.05)  # boxes, Dephase
    return (after - before - 1.623 * mu * ups) / bd, (after - before) / bd, mu * ups, res.max(), l4.max()


for kind, nval, box in [
    ('rand', 1, (3, 2, 1)), ('dense', 1, (3, 2, 1)), ('weak', 1, (3, 2, 1)), ('edge', 1, (3, 2, 1)),
    ('sup', 1, (3, 2, 1)), ('sup', 2, (3, 2, 1)), ('sup', 5, (3, 2, 1)), ('dense', 2, (3, 2, 1)),
    ('rand', 3, (3, 2, 1)), ('dense', 1, (3, 3, 1)), ('dense', 1, (3, 1, 1)), ('weak', 1, (3, 2, 0.02)),
]:
    for mu in (0.1, 0.3, 0.6):
        a = np.array([x for x in (case(kind, nval, mu, box) for _ in range(40 if nval == 1 else 3)) if x])
        if len(a):
            print(
                kind if box == (3, 2, 1) else "control (wrong box weights, may exceed 1): " + kind,
                "values",
                nval,
                "box",
                box,
                "mu",
                mu,
                "cases",
                len(a),
                "max (growth-1.623 mu ups)/bound %.3f, growth/bound %.1f, mu ups %.4f, residual/bound %.3f, stop/2eta %.3f"
                % tuple(a.max(0)),
                flush=True,
            )
