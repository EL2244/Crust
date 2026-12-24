#!/usr/bin/env python3
# Floating-point checks of the ladder lemma and of the bound on the weights that rungs leave: scalars, then operators on
# random planes.
import numpy as np
from math import *

rng = np.random.default_rng(1)


def win(tau, x=5.0):
    ka = 2 * asinh(sqrt(tau))
    k = ceil(2 * x / ka)
    c = np.exp(-ka * np.arange(k))
    return c / c.sum(), ka


def ladder(tau, K, rho):
    ts = [tau / rho ** (K - m) for m in range(K + 1)]
    al = [0.0]
    for t in ts:
        al.append(1 - (1 - al[-1]) * (1 - tau / t))
    return ts, np.diff(al)


# scalars
worst = [0, 9, 0, 0, 0, 0]
for tau, K in ((1e-4, 6), (1e-5, 9), (3e-3, 3), (1e-6, 11)):
    ts, pi_ = ladder(tau, K, 1 / e)
    th = np.concatenate([np.linspace(1e-6, pi / 2, 4000), np.logspace(-5, 0, 2000)])
    y = np.sin(th) ** 2
    G = np.cumprod([t / (t + y) for t in ts], 0)
    worst[0] = max(worst[0], abs(pi_ @ G - tau / (tau + y)).max(), abs(pi_.sum() - 1))
    f = []
    for t in ts:
        c, ka = win(t)
        j = np.arange(len(c))
        r = exp(-ka)
        z = np.exp(2j * th)
        f.append(abs(c[0] * (1 - (r * z) ** len(c)) / (1 - r * z)) ** 2)
        worst[4] = max(worst[4], c @ j * 2 * sqrt(t))
        worst[5] = max(worst[5], c @ j**2 * 2 * t)
    Gt = np.cumprod(f, 0)
    q = pi_ @ Gt / (tau / (tau + y))
    worst[1] = min(worst[1], q.min())
    worst[2] = max(worst[2], q.max() / 1.0002 ** (K + 1))
    worst[3] = max(worst[3], (y * sum(G[m - 1] / ts[m] for m in range(1, K + 1))).max() / e)
print(
    'scalars: identity err %.1e; effect/Phi min %.6f (>=1), max/cf %.6f (<=1); telescoped/e %.4f; mean*2 sqrt(tau) %.4f; mean square*2 tau %.4f'
    % tuple(worst)
)
# operators
U = lambda n: np.linalg.qr(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))[0]
bad = 0
mx = 0
for it in range(60):
    n = 5
    th = np.exp(rng.uniform(-5, 0.4, n))
    V = U(2 * n + 2)
    io = V[:, :n]
    Yv = io * np.sin(th) + V[:, n : 2 * n] * np.cos(th)
    W = U(n)
    io = io @ W
    Y = Yv @ Yv.conj().T
    I = np.eye(2 * n + 2)
    Rot = (2 * io @ io.conj().T - I) @ (I - 2 * Y)
    tau = 1e-3
    K = 4
    ts, pi_ = ladder(tau, K, 1 / e)
    X = io.conj().T @ Y @ io
    Phi = tau * np.linalg.inv(X + tau * np.eye(n))
    A = io.copy()
    Ef = 0
    Gs = []
    for m, t in enumerate(ts):
        c, _ = win(t)
        B = np.zeros_like(A)
        v = A.copy()
        for cj in c:
            B += cj * v
            v = Rot @ v
        A = B
        Gs.append(A.conj().T @ A)
        Ef = Ef + pi_[m] * Gs[-1]
    cf = 1.0002 ** (K + 1)
    bad += np.linalg.eigvalsh(Ef - Phi).min() < -1e-9 or np.linalg.eigvalsh(cf * Phi - Ef).min() < -1e-9
    S = io.conj().T @ Yv
    xi = rng.normal(size=n) + 1j * rng.normal(size=n)
    rh = (rng.normal(size=n)) * rng.choice([0, 0.01, 0.1])
    ch = S @ xi + rh
    F = sum(Gs[m - 1] / ts[m] for m in range(1, K + 1))
    mx = max(
        mx,
        (ch.conj() @ F @ ch).real / (cf * (sqrt(e) * np.linalg.norm(xi) + sqrt(1.6 / tau) * np.linalg.norm(rh)) ** 2),
    )
print('operators: violations', bad, 'of 60; weights/bound max %.3f' % mx)
