#!/usr/bin/env python3
# numeric checks of the compressed-oracle norm bounds: one cell, sequential step, one slot
import numpy as np, itertools

rng = np.random.default_rng(1)


def cell(w, eta):
    M = 1 << w
    phi = np.r_[np.ones(M) / np.sqrt(M), 0]
    bot = np.zeros(M + 1)
    bot[M] = 1
    a = phi - bot
    S = np.eye(M + 1) - np.outer(a, a)
    O = np.diag([(-1) ** bin(y & eta).count('1') for y in range(M)] + [1])
    U = S @ O @ S
    return phi, U, U - np.outer(phi, phi)


n = lambda A: np.linalg.norm(A, 2)
r3 = r2 = r4 = r5 = r6 = 0
worst = -9
for w in (2, 3, 4, 6):
    M = 1 << w
    for it in range(300):
        eta = rng.integers(1, M)
        phi, U, Uh = cell(w, eta)
        P = np.eye(M + 1) - np.outer(phi, phi)
        k = rng.integers(1, M)
        sub = rng.choice(M, k, replace=False)
        if it % 3 == 0:
            sub = [y for y in sub if bin(y & eta).count('1') % 2 == (it // 3) % 2] or sub
        L = np.zeros((M + 1, M + 1))
        L[sub, sub] = 1
        q = len(sub) / M
        N = np.eye(M + 1) - L
        assert n(Uh) <= 1 + 1e-9 and n(U @ phi - phi) < 1e-9
        r3 = max(r3, n(L @ Uh @ N) ** 2 / q, n(N @ Uh @ L) ** 2 / q)
        r2 = max(r2, n(L @ U @ N @ P) ** 2 / (2 * q + 4 * q * q))
        f = N @ phi / n(N @ phi)
        Pp = N - np.outer(f, f)
        r5 = max(r5, n(Pp @ U @ L) ** 2 / q)
        r6 = max(r6, n(f @ U @ P) ** 2 * (1 - q) / q)
        X = L @ Uh @ L
        r4 = max(r4, n(X - np.diag(np.diag(X))) / q)
        # step inequality X^2 <= (A+e)^2+2e^2 on states orthogonal to phi (with ancilla), optimised a little
        for B in (L, N):
            for lam in (0, 0.5, 1, 2, 8, 64):
                ev, V = np.linalg.eigh(P @ (U.T @ B @ U - lam * B) @ P - 9e3 * np.outer(phi, phi))
                psi = V[:, -1]
                e = np.sqrt(2 * q)
                worst = max(worst, n(B @ U @ psi) ** 2 - (n(B @ psi) + e) ** 2 - 2 * e * e)
print(
    'crossing/q (<=3) %.4f  entry ratio (<=1) %.4f  offdiag/q (<=4) %.4f  step slack (<=0) %.4f  exit (<=2, <=1) %.4f %.4f'
    % (r3, r2, r4, worst, r5, r6)
)
# one slot, k cells, digest = top bits, value has extra bits
for w, dg, k in ((3, 2, 2), (3, 3, 3), (3, 2, 3), (4, 4, 2), (4, 3, 2), (2, 2, 4), (5, 5, 2)):
    M = 1 << w
    p = 2.0**-dg
    best = [0, 0, 0]
    for it in range(12):
        Us = [cell(w, rng.integers(1, M))[2] for _ in range(k)]
        U = Us[0]
        for u in Us[1:]:
            U = np.kron(U, u)
        lab = []
        for t in itertools.product(range(M + 1), repeat=k):
            h = [(i, y) for i, y in enumerate(t) if y < M and y >> (w - dg) == (1 << dg) - 1]
            lab.append(0 if not h else -1 if len(h) > 1 else 1 + h[0][0] * M + h[0][1])
        lab = np.array(lab)
        Q = lab >= 0
        off = lab[:, None] != lab[None, :]
        l0 = np.maximum(lab, 0)
        off0 = l0[:, None] != l0[None, :]
        g = 1 + np.sqrt(6 * k * p)
        th = np.sqrt(3 * k * p)
        best = [
            max(best[0], n((U * off)[Q][:, Q]) / th),
            max(best[1], n(U[Q][:, ~Q]) / (th * 2**0.5)),
            max(best[2], n(U * off0) / (th * 3**0.5)),
        ]
    print('slot', w, dg, k, 'ratios to sqrt(3kp),sqrt(6kp),sqrt(9kp):', np.round(best, 3), 'allowed', round(g, 3))
