# The unmeasured (U) and measured (M) bounds of the fill lemma; one epoch as an exact channel; hill climbing; many
# colliding values.
import numpy as np
from scipy.linalg import expm

rng = np.random.default_rng(5)


def iso(K, d):
    a = rng.normal(size=(K, d)) + 1j * rng.normal(size=(K, d))
    return np.linalg.qr(a)[0]


def Ft(tau):
    mu = 1 + 2 * tau - 2 * np.sqrt(tau * (1 + tau))
    k = int(np.ceil(5 / -np.log(mu)))

    def f(x):
        g = np.exp(2j * np.arcsin(np.sqrt(np.clip(x, 0, 1))))
        return abs((1 - mu) * (1 - (mu * g) ** k) / ((1 - mu * g) * (1 - mu**k))) ** 2

    return f


def Fkd(L, Th, io, eps, kap, n2, f):
    K, d = io.shape
    g = eps * np.sqrt(kap)
    B = np.block([[g * np.eye(K), np.zeros((K, K)), -eps * Th @ io], [np.zeros((d, K)), g * io.conj().T @ Th, -L]]) / n2
    assert np.linalg.norm(B, 2) <= 1
    e, U = np.linalg.eigh(B.conj().T @ B)
    return ((U * f(e)) @ U.conj().T)[: 2 * K, : 2 * K]


def dephase(ev, v, n1, n, C, top):
    th = np.arcsin(np.sqrt(0.25 + ev / (2 * n1)))
    j = np.arange(n)
    a = np.sqrt(2 / n) * np.sin(np.pi * j / n)
    c0 = np.fft.fft(a[:, None] * np.cos(np.outer(2 * j + 1, th)), axis=0) / np.sqrt(n)
    c1 = np.fft.fft(a[:, None] * np.sin(np.outer(2 * j + 1, th)), axis=0) / np.sqrt(n)
    e = np.sin(np.pi * j / n) ** 2
    rms = max(((abs(c0) ** 2 + abs(c1) ** 2) * (e[:, None] - np.sin(th) ** 2) ** 2).sum(0)) / (np.pi / 2 / n) ** 2
    assert rms <= 1
    s = np.outer(np.sin(th), np.sin(th))
    c = np.outer(np.cos(th), np.cos(th))
    r = 2 * s * c * sum((s * s + c * c) ** k for k in range(C - 1))
    w = (abs(c0) ** 2 + abs(c1) ** 2) @ abs(v) ** 2
    for g in np.argsort(-w)[:top]:
        yield float(np.clip(2 * n1 * (e[g] - 0.25), 0, n1)), np.outer(c0[g] * v, (c0[g] * v).conj()) * (
            c + s * r
        ) + np.outer(c1[g] * v, (c1[g] * v).conj()) * (s + c * r)


def parts(H, io, val, lam):  # val: -1 rejected, 0 accepted and not opening the place, u>=1 its value
    nv = max(val)
    Tm = [np.diag(1.0 * (val == u)) for u in range(1, nv + 1)]
    Th = sum(Tm)
    Hp = H + io.conj().T @ (np.diag(1.0 * (val < 0)) + lam * Th) @ io
    Ht = np.kron(Hp, np.eye(nv + 1))
    for u in range(nv):
        e = np.zeros((nv + 1, nv + 1))
        e[0, u + 1] = e[u + 1, 0] = 1
        Ht = Ht + lam / 7 * np.kron(io.conj().T @ Tm[u] @ io, e)
    # Xi -> (k_u, d_u)
    I = np.eye(nv + 1)
    Z = [np.vstack([np.kron(t @ io, I[:1]), np.kron(t @ io, I[u + 1 : u + 2])]) for u, t in enumerate(Tm)]
    return Tm, Th, Hp, Ht, Z


# (1) (U) and (M) for any vector and any e
wU = wM = -9
rU = rM = 0
for rep in range(600):
    d = 3
    K = 6
    io = iso(K, d)
    val = np.array([1, 1 + rep % 2, 1 + rep % 3, 0, -1, rng.integers(-1, 2)])
    nu = rng.choice([0, 1.0])
    u = iso(d, d)
    H = (u * (nu * rng.random(d))) @ u.conj().T
    lam = rng.choice([0.1, 0.5, 0.9])
    eps = lam / 7
    kap = rng.choice([0.002, 0.02, 0.16])
    g2 = eps * eps * kap
    n2 = nu + 1.5
    Tm, Th, Hp, Ht, Z = parts(H, io, val, lam)
    ev, W = np.linalg.eigh(Ht)
    E = ev[rng.integers(len(ev))]
    X = W @ (
        np.exp(-(((ev - E) / (eps * kap * rng.choice([0.1, 1, 10, 100]))) ** 2))
        * (rng.normal(size=len(ev)) + 1j * rng.normal(size=len(ev)))
    )
    X /= np.linalg.norm(X)
    T = X.reshape(d, -1)
    S = (E * X - Ht @ X).reshape(d, -1)
    F = Fkd(E * np.eye(d) - Hp, Th, io, eps, kap, n2, Ft((eps * kap / n2) ** 2))
    z = [m @ X for m in Z]
    v = sum(z)
    a = np.linalg.norm(v[:K]) ** 2
    b = np.linalg.norm(v[K:]) ** 2
    c = np.linalg.norm(Th @ io @ T[:, 1:]) ** 2 - b
    eU = kap * np.linalg.norm(T[:, 0]) ** 2 + np.linalg.norm(S[:, 0]) ** 2 / g2
    eM = kap * (a + np.linalg.norm(T[:, 1:]) ** 2) + np.linalg.norm(S[:, 1:]) ** 2 / g2
    rjU = a + b - np.real(v.conj() @ F @ v)
    rjM = a + b - sum(np.real(y.conj() @ F @ y) for y in z)
    wU = max(wU, rjU - eU)
    rU = max(rU, rjU / eU)
    wM = max(wM, 1.264 * a - 0.211 * eM - 0.461 * rjM - (6 / 7 * (a + b) + c))
    rM = max(rM, 0.885 * a / (1.862 * b + 0.458 * (c + eM) + rjM))
print('600 cases: (U) excess %.1e, ratio %.2f; (M) excess %.1e, ratio %.2f' % (wU, rU, wM, rM), flush=True)
# (2) one epoch as an exact channel, zeta=1, N=t=1, J=4, nu=0
z = 1
J = 4
n1 = 8 / 7
n2 = 1.5
n = 512
C = 13


def epoch(io, val, psi, lam):
    d = io.shape[1]
    eps = lam / 7
    kap = z / (3 * J * lam)
    f = Ft((eps * kap / n2) ** 2)
    Tm, Th, Hp, Ht, Z = parts(np.zeros((d, d)), io, val, lam)
    ev, W = np.linalg.eigh(Ht)
    nv = len(Tm)
    vac = np.diag(np.eye(nv + 1)[0])
    aft = tot = De = 0
    A = np.kron(io.conj().T @ np.diag(1.0 * (val < 0)) @ io, np.eye(nv + 1)) + min(1, 1.25 * lam) * np.kron(
        io.conj().T @ Th @ io, vac
    )
    Zs = sum(Z)
    for E, R in dephase(ev, W.conj().T @ np.kron(psi, np.eye(nv + 1)[0]), n1, n, C, 200):
        R = W @ R @ W.conj().T
        F = Fkd(E * np.eye(d) - Hp, Th, io, eps, kap, n2, f)
        tot += np.real(np.trace(R))
        aft += np.real(np.trace(A @ R))
        De += np.real(np.trace(F @ Zs @ R @ Zs.conj().T) - sum(np.trace(F @ y @ R @ y.conj().T) for y in Z))
    return (aft + 1 - tot - np.real(psi.conj() @ Hp @ psi) - 0.461 * lam * De) / (z / 2 / J), De


best = max(
    epoch(np.array([[np.sqrt(x)], [np.sqrt(1 - x)]]), np.array([1, 0]), np.ones(1), lam)[0]
    for x in np.logspace(-3, 0, 40)
    for lam in (0.5, 0.63, 0.78, 0.98)
)
print('scan of 160: loss / allowance <= %.3f' % best, flush=True)
for val in ([1, 0, -1, 1], [1, 2, 0, -1], [1, 2, 3, -1, 0]):
    val = np.array(val)
    K = len(val)
    top = -9
    lo = 9
    for rep in range(2):
        U = iso(K, K)
        cur = epoch(U[:, :2], val, np.array([1, 0]), 0.63)[0]
        for it in range(60):
            a = rng.normal(size=(K, K)) * 0.2
            U2 = expm(a - a.T) @ U
            r, De = epoch(U2[:, :2], val, np.array([1, 0]), 0.63)
            lo = min(lo, De)
            if r > cur:
                cur, U = r, U2
        top = max(top, cur)
    print('values', val, 'climbed loss / allowance %.3f; least advantage %.4f' % (top, lo), flush=True)
for nv in (2, 8, 32, 60):  # one state that opens the place to nv colliding values in superposition
    r, De = epoch(np.ones((nv, 1)) / np.sqrt(nv), np.arange(1, nv + 1), np.ones(1), 0.63)
    print(
        'colliding values',
        nv,
        'advantage %.3f, loss / allowance %.2f with the game, %.2f without' % (De, r, r + 0.461 * 0.63 * De * 2 * J),
    )
lam = 0.63
eps = lam / 7
kap = z / (3 * J * lam)
f = Ft((eps * kap / n2) ** 2)
for nv in (60, 10**3, 10**6):  # the same control on its symmetric subspace
    s = nv**-0.5
    ev, W = np.linalg.eigh(np.array([[lam, eps * s], [eps * s, lam]]))
    a = tot = De = 0
    D = np.diag([1, s])
    zu = np.kron(D, [[1], [0]])
    zm = np.kron(D, [[s], [np.sqrt(1 - s * s)]])
    for E, R in dephase(ev, W[0], n1, n, C, 200):
        R = W @ R @ W.T
        F = Fkd(np.array([[E - lam]]), np.eye(2), np.array([[1.0], [0]]), eps, kap, n2, f)
        a += np.real(R[0, 0])
        tot += np.real(np.trace(R))
        De += np.real(np.trace(F @ zu @ R @ zu.T) - np.trace(F @ zm @ R @ zm.T))
    r = (1.25 * lam * a + 1 - tot - lam) * 2 * J
    print(
        'colliding values',
        nv,
        'empty %.3f, advantage %.3f, loss / allowance %.2f with the game, %.2f without'
        % (a, De, r - 0.461 * lam * De * 2 * J, r),
    )
