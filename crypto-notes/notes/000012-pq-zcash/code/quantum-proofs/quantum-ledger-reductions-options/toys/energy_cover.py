# one energy: cover round by round on small provers (v eliminated exactly), start on random spectra. usage:
# energy_cover.py seed
# With 'drop None' the least eigenvalue must be nonnegative (Lemma S4.1). The other lines are controls that drop one
# ingredient, and may be negative.
import numpy as np, math, sys
from numpy.linalg import eigh, eigvalsh, qr, norm, inv

rng = np.random.default_rng(int(sys.argv[1]))
Q = 16
P = 0b10011
l0 = 0.3


def mul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        if a & Q:
            a ^= P
        b >>= 1
    return r


def tr(a):
    s = 0
    for _ in range(4):
        s ^= a
        a = mul(a, a)
    return s & 1


near = lambda d, e: qr(np.eye(d) + e * (rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))))[0]
u = lambda d: np.ones((d, d)) / d


def ctl(us, dA):
    d = len(us)
    M = np.zeros((dA * d, dA * d), complex)
    for c in range(d):
        r = [y * d + c for y in range(dA)]
        M[np.ix_(r, r)] = us[c]
    return M


# min of <v|nu(1-P)+s|v> under iota* v = c chi
eff = lambda SS, al, nu, s: al / nu * inv(SS / s + (np.eye(len(SS)) - SS) / (nu + s))


def read(nu, noise, dens, lie, drop):
    d = 2 * Q
    n = Q * d
    idx = [(y, c) for y in range(Q) for c in range(d)]
    Om = int(rng.integers(1, Q))
    y0 = rng.integers(Q, size=2)
    true = lambda c: mul(c >> 1, Om) ^ int(y0[c & 1])
    sh = lambda v: np.eye(Q)[[y ^ v for y in range(Q)]]
    O1 = ctl([near(Q, noise) @ sh(true(c) ^ (int(rng.integers(Q)) if rng.random() < lie else 0)) for c in range(d)], Q)
    O2 = ctl([near(Q, noise) for c in range(d)], Q)
    fr = [O2 @ O1, O2, np.eye(n)]
    w = [0.8, 0.1, 0.1]
    P1 = np.kron(np.eye(Q), u(d))
    Pa = np.kron(np.eye(Q), np.kron(u(Q), np.eye(2)))
    b = int(rng.integers(d))
    e = 1 / d
    ok = rng.random(d) < dens
    pi = [j for j, (y, c) in enumerate(idx) if ok[c]]
    I = np.eye(n)[:, pi]
    D = np.array([c == b or y == true(c) for y, c in idx], float)[pi]
    X = 0
    for g in range(1, Q):
        ph = np.array([(-1) ** tr(mul(g, y ^ mul(c >> 1, Om))) for y, c in idx])
        for f in range(3):
            Z = (fr[f].conj().T * ph) @ I
            X = X + w[f] / (Q - 1) * Z.conj().T @ (P1 if drop == 'Pa' else Pa) @ Z
    SS = sum(w[f] * I.T @ fr[f] @ P1 @ fr[f].conj().T @ I for f in range(3))
    al = 1 + math.sqrt(nu * e / (1 + l0))
    e0 = math.sqrt(nu) / Q
    s = nu * e / (al - 1) + 1 / al + e0
    if drop == 'mass':
        s = 1e-3
    return eigvalsh((0 if drop == 'X' else nu) * X + eff(SS, al, nu, s) + e0 * np.eye(len(pi)) - np.diag(D))[0]


def soft(nu, noise, drop):
    d = 24
    A = 6
    n = A * d
    sh = lambda v: np.roll(np.eye(A), v, 0)
    O = ctl([near(A, noise) @ sh(c % A) for c in range(d)], A)
    P1 = np.kron(np.eye(A), u(d))
    B = np.array([[1, 0.5, 0.25, 0.25][c // A] if c % A == y else 0 for y in range(A) for c in range(d)])
    e = 2 / d
    lab = np.repeat(np.arange(A), d)
    pi = np.where(B > 0)[0] if rng.random() < 0.5 else np.arange(n)
    SS = (0.9 * O @ P1 @ O.conj().T + 0.1 * P1)[np.ix_(pi, pi)]
    if drop != 'pinch':
        SS = SS * (lab[pi][:, None] == lab[pi][None, :])
    al = 1 + math.sqrt(nu * e / (1 + l0))
    return eigvalsh(eff(SS, al, nu, nu * e / (al - 1) * (0.3 if drop == 'mass' else 1)) - np.diag(B[pi]))[0]


def start(nu=1e6, r=3, m=5, cheat=1):
    eps = 10.0 ** rng.uniform(-8, -5.3, r)
    al = 1 + np.sqrt(nu * eps / (1 + l0))
    G = 1 + nu * eps / (al - 1)
    G[0] += 1 / al[0]
    nj = 1 + al.sum() / nu
    H = np.zeros(((r + 1) * m,) * 2, complex)
    Fs = 0
    mix = rng.choice([0, 0.1, 3])
    for i in range(r):
        V = near(m, mix)
        s = 10.0 ** rng.uniform(-6.5, -3, m)
        f = lambda x: (V * x) @ V.conj().T
        a = slice((i + 1) * m, (i + 2) * m)
        c = math.sqrt(al[i] / nu / nj)
        H[:m, :m] += c * c * f(nu * (1 - s) + G[i])
        H[a, a] = f(nu * s + G[i])
        H[:m, a] = -c * nu * f(np.sqrt(s * (1 - s)))
        H[a, :m] = H[:m, a].conj().T
        t = (G[i] + l0 * cheat) / nu
        Fs = Fs + al[i] * (1 + 2 * math.sqrt(t)) * f(t / (s + t))
    lam, W = eigh(H)
    o = -9
    for e in np.r_[lam[lam < 1] - 1e-9, 0.5]:
        if e > 0:
            L = W[:m][:, lam <= e]
            o = max(o, eigvalsh((np.eye(m) - Fs / e) / (1 + cheat * e / l0) - L @ L.conj().T)[-1])
    return o


for nu in (4, 16, 40):
    for drop in (None, 'X', 'mass', 'Pa'):
        print(
            "read nu",
            nu,
            "drop",
            drop,
            "least eigenvalue %.4f"
            % min(read(nu, z, de, li, drop) for z in (0, 0.03, 0.3) for de in (1, 0.4) for li in (0, 0.2)),
            flush=True,
        )
    for drop in (None, 'pinch', 'mass'):
        print(
            "soft nu",
            nu,
            "drop",
            drop,
            "least eigenvalue %.4f" % min(soft(nu, z, drop) for z in (0, 0.02, 0.2, 1) for _ in range(4)),
            flush=True,
        )
for ch in (1, 0):
    print(
        "start, lambda0 terms kept" if ch else "start, dropped",
        "largest (bound - low weight) %.4f" % max(start(cheat=ch) for _ in range(3000)),
    )
