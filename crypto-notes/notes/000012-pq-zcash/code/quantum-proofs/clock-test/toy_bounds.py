# Lemmas 3, 5 and 6 on small dense instances: the largest ratio of value to bound (at most 1 if the bound holds).
import math
import numpy as np
from numpy.linalg import eigh, norm, qr

rng = np.random.default_rng(1)


def theta(L):
    return 4 * (L * L - 1) / 3


# Lemma 3: the counter
th = np.linspace(1e-4, math.pi / 2 - 1e-4, 20001)
lam = np.sin(th) ** 2
worst = np.zeros(3)
for L in list(range(2, 40)) + [101, 1000]:
    a = 1 - (np.sin(2 * L * th) / (L * np.sin(2 * th))) ** 2
    worst = np.maximum(
        worst,
        [
            (a / (theta(L) * lam)).max(),
            ((1 - a) * 4 * L * L * lam * (1 - lam)).max(),
            (1 / a / (1 + 1 / (theta(L) * lam * (1 - lam)))).max(),
        ],
    )
print('Lemma 3 (a), (b), (c):', worst.round(4).tolist())


def unitary(n):
    return qr(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))[0]


def potential(spectrum, u):
    l, v = spectrum
    c = abs(v.conj().T @ u) ** 2
    return np.inf if c[l < 1e-11].sum() > 1e-13 else (c[l >= 1e-11] / l[l >= 1e-11]).sum()


# Two points with cells of size 4, of which answers 0 and 1 are valid (g = 1). Registers: point (2), answer (4),
# message (2), two cells. A message survives one valid answer, so epsilon = 1/2. Everything is in the frame of time T_0.
basis = [(y, a, m, c0, c1) for y in range(2) for a in range(4) for m in range(2) for c0 in range(4) for c1 in range(4)]
index = {k: i for i, k in enumerate(basis)}
n, work, cells = len(basis), 16, 16
query = np.zeros((n, n))
for k in basis:
    query[index[(k[0], k[1] ^ k[3 + k[0]]) + k[2:]], index[k]] = 1
valid = np.array([1, 1, 0, 0]) / math.sqrt(2)
P_valid, one = np.outer(valid, valid), np.eye(4)
# with 2p + pg = 0.9, the constant 1000 of Lemma 6 becomes 10
p, pg, varpi, eps, L = 0.4, 0.1, 0.5, 0.5, 7


def counter(l):
    x = 2 * np.arcsin(np.sqrt(np.clip(l, 0, 1))) / math.pi
    return 1 - (np.sinc(L * x) / np.sinc(x)) ** 2


worst = np.zeros(4)
for schedule in ['uququ', 'uqqu', 'uquq'] * 2:  # u: a random unitary on the work registers; q: a query
    T0, q = len(schedule), schedule.count('q')
    T, Tb = T0 + 1, T0 + 2
    steps = [query if s == 'q' else np.kron(unitary(work), np.eye(cells)) for s in schedule]
    phi = np.kron(np.eye(work)[0], np.ones(cells) / 4).astype(complex)
    for U in steps:
        phi = U @ phi
    frame = [np.eye(n)]  # frame[t] moves time t to time T_0
    for U in steps[::-1]:
        frame.insert(0, frame[0] @ U)
    marks = {T0} | {t + d for t in range(T0) if schedule[t] == 'q' for d in (0, 1)}
    bad = {(y, m): rng.integers(2) for y in range(2) for m in range(2)}
    path = np.zeros((Tb, Tb))
    for t in range(T):
        path[t : t + 2, t : t + 2] += [[1, -1], [-1, 1]]
    J = np.kron(np.ones((Tb, 1)) / math.sqrt(Tb), np.eye(n))
    total = b = 0
    for y in range(2):
        win = np.array([float(k[0] == y and k[3 + y] == bad[y, k[2]]) for k in basis])
        H = np.kron(p / 2 * path, np.eye(n)).astype(complex)
        P = np.kron(np.eye(work), np.kron(P_valid, one) if y == 0 else np.kron(one, P_valid))
        for t in marks:
            H[t * n : (t + 1) * n, t * n : (t + 1) * n] += pg * frame[t] @ P @ frame[t].conj().T
        H[T * n :, T * n :] += p * np.diag(1 - win)
        l, v = eigh(H)
        u, s = win * phi, win > 0
        Phi, weight = potential((l, v), J @ u), norm(u) ** 2
        total, b = total + Phi, b + weight
        M = (J.T @ (v * counter(l)) @ v.conj().T @ J)[np.ix_(s, s)]
        worst[1] = max(worst[1], (weight - (u[s].conj() @ M @ u[s]).real) / ((Phi + 10 * weight) / (4 * L * L)))
        worst[2] = max(worst[2], potential(eigh(M), u[s]) / (weight + (Phi + 10 * weight) / theta(L)))
        for m in range(2):
            fixed = np.array([k[2] == m for k in basis])[s]
            worst[3] = max(
                worst[3], eigh(M[np.ix_(fixed, fixed)])[0].max() / min(1, theta(L) * pg * len(marks) / Tb * eps)
            )
    Q = (math.sqrt(q - q * q / (2 * Tb)) + math.sqrt(varpi)) ** 2
    C = 2 * Tb * Q / p + (2 * q + 1) * varpi / pg
    worst[0] = max(worst[0], total / (math.sqrt(Tb * C) + Tb * math.sqrt(2 * b / (3 * p))) ** 2)
print('Lemma 5; Lemma 6 (a), (b), (c):', worst.round(4).tolist())
