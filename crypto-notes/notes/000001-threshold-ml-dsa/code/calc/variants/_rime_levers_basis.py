"""The lattice of places fixed by a basis: reduction, tests of a basis, Klein's sampler with its normalisers."""
import ctypes
import os
import subprocess
import tempfile
from math import exp, log, pi, sqrt

import numpy as np
from numba import njit

Q, CELL = 8380417, 523776
_folder = tempfile.TemporaryDirectory(); _so = os.path.join(_folder.name, "b.so")
subprocess.check_call(["cc", "-O2", "-shared", "-fPIC", "-o", _so, os.path.join(os.path.dirname(os.path.abspath(__file__)), "_rime_levers_bkz.c"), "-lm"])
_c = ctypes.CDLL(_so)
ripple = lambda rho: 2 * sum(exp(-2 * pi * pi * n * n * rho * rho) for n in range(1, 8))


def block(a_cols, places, cols):
    """The rows of A at the first places of polynomial 0, on the first columns; a_cols holds the polynomials A[0][s]."""
    full = np.hstack([np.stack([np.concatenate([-a[256 - i:], a[:256 - i]]) for i in range(256)], axis=1) for a in a_cols])
    return full[:places, :cols] % Q
def start(A):
    k, m = A.shape; B = np.zeros((k + m, k + m), np.int64); B[:k, m:] = Q * np.eye(k, dtype=np.int64); B[k:, :m] = np.eye(m, dtype=np.int64)
    B[k:, m:] = (-16 * A.T + Q // 2) % Q - Q // 2; return B
def weights(A, s1, sc): return np.concatenate([np.full(A.shape[1], 1 / s1), np.full(A.shape[0], 1 / (16 * sc))])
def lower(B, w): R = np.linalg.qr((B * w).T, mode="r"); return np.ascontiguousarray((R * np.sign(np.diag(R))[:, None]).T)
def _mul(X, B):
    if abs(X).max() * abs(B).max() * X.shape[1] < 2.0**52: return (X.astype(float) @ B.astype(float)).astype(np.int64)
    return X.astype(np.int64) @ B
def seysen(L, B):
    h = len(L) // 2
    if h == 0: return
    seysen(L[:h, :h], B[:h]); seysen2(L, B, h)
def seysen2(L, B, h):
    n = len(L); U = np.eye(n - h); sub = L[h:, h:].copy(); _rec(sub, U); L[h:] = U @ L[h:]; B[h:] = _mul(np.rint(U), B[h:])
    X = np.rint(np.linalg.solve(L[:h, :h].T, L[h:, :h].T).T); L[h:, :h] -= X @ L[:h, :h]; B[h:] -= _mul(X, B[:h])
def _rec(L, U):
    h = len(L) // 2
    if h == 0: return
    U1, U2 = np.eye(h), np.eye(len(L) - h); _rec(L[:h, :h], U1); s = L[h:, h:].copy(); _rec(s, U2); L[h:] = U2 @ L[h:]
    X = np.rint(np.linalg.solve(L[:h, :h].T, L[h:, :h].T).T); L[h:, :h] -= X @ L[:h, :h]
    V = np.zeros_like(U); V[:h, :h], V[h:, h:], V[h:, :h] = U1, U2, -X @ U1; U[:] = V @ U
def reduce(B, w, plan, seg=48, report=None):
    """Passes of LLL or BKZ on segments; plan lists (block size, passes)."""
    d, t = len(B), 0
    for beta, passes in plan:
        for _ in range(passes):
            L = lower(B, w); seysen(L, B); L = lower(B, w); t += 1
            for a in range(-(seg // 2) * (t % 2), d, seg):
                a, e = max(a, 0), min(a + seg, d); k = e - a
                if k < 2: continue
                S = np.ascontiguousarray(np.hstack([L[a:e, a:e] / L[a, a], np.eye(k)])); _c.segment(S.ctypes.data_as(ctypes.c_void_p), k, beta, 1)
                B[a:e] = _mul(np.rint(S[:, k:]), B[a:e])
            if report and t % report == 0: g = np.diag(L); print("   pass %d, block %d: top %.2f, draws %.3g" % (t, beta, g.max(), bound(g)), flush=True)
    L = lower(B, w); seysen(L, B); return B
def bound(g):
    """The product of the bounds on the normalisers, for Gram-Schmidt lengths g in the norm of the covariance."""
    return exp(min(700, sum(log(1 + ripple(1 / x)) for x in g if x > 0.3)))
@njit
def nearest(L, t, top):
    """Nearest plane on the first rows: coefficients x with t - x L short."""
    x = np.zeros(len(t))
    for i in range(top - 1, -1, -1):
        x[i] = np.rint(t[i] / L[i, i])
        if x[i] != 0: t[:i + 1] -= x[i] * L[i, :i + 1]
    return x
def valid(A, B, w, det=(0.5, 1.5), least=2.0**-20):
    """Some of the signer's tests, in floating point: each row lies in the lattice, the determinant lies between 0.5 and 1.5 times q^places,
    and no Gram-Schmidt length is under 2^-20. This floor is absolute, so a copied row times 2^32 beside a few doubled rows can pass, and if it passes under both weights of installs() in rime_levers_basis_toy.py, that function raises LinAlgError at the inverse of the singular matrix in most cases, and else refuses it by the other tests of (I4). Other values of det and least serve controls."""
    m = A.shape[1]; member = not ((16 * ((B[:, :m] % Q) @ A.T % Q) + B[:, m:]) % Q).any(); g = np.diag(lower(B, w))
    x = exp(np.clip(np.log(np.maximum(g, 1e-300)).sum() - np.log(w).sum() - len(A) * log(Q), -700, 700))
    return bool(member and det[0] < x < det[1] and g.min() >= least)
@njit
def klein(L, t, top):
    """Coefficients x with weight exp(-|t + x L|^2 / 2), and the product of the normalisers over their bounds."""
    d = len(t); x = np.zeros(d); keep = 1.0; p = np.empty(90)
    for i in range(d - 1, -1, -1):
        c, s = -t[i] / L[i, i], 1 / L[i, i]
        if s > 3: x[i] = np.rint(c + s * np.random.randn())
        else:
            lo, n, z = np.floor(c - 12 * s - 1), int(24 * s + 4), 0.0
            for j in range(n): p[j] = exp(-(lo + j - c)**2 / (2 * s * s)); z += p[j]
            keep *= z / (s * sqrt(2 * pi)) / top[i]; r, j = np.random.random() * z, 0
            while j < n - 1 and r >= p[j]: r -= p[j]; j += 1
            x[i] = lo + j
        t[:i + 1] += x[i] * L[i, :i + 1]
    return x, keep
@njit
def best(x, table, score):
    """The row of the table with the least score, and that score."""
    low, at = 1 << 60, 0
    for e in range(len(table)):
        s, t = 0, table[e]
        for i in range(len(x)): s += score[x[i] + t[i]]
        if s < low: low, at = s, e
    return at, low
def level(score, chance, n):
    """The least bound that a sum of n scores of uniform indices meets with this chance."""
    m, th = 1 << 19, 0.0015; p = np.bincount(score) * np.exp(-th * np.arange(score.max() + 1)) / len(score); z = p.sum()
    f = np.maximum(np.fft.irfft(np.fft.rfft(p / z, m) ** n, m), 0); f[f < 1e-13] = 0; top = int(n * score.mean())
    return int(np.searchsorted(np.cumsum(f[:top] * np.exp(th * np.arange(top) + n * np.log(z))), chance))
@njit
def factor(M):
    """M = L Q^T with L lower triangular and a positive diagonal, by reflections in a fixed order, so that all processors agree."""
    d = len(M); L, Qt = M.copy(), np.eye(d)
    for k in range(d):
        v = L[k, k:].copy(); s = 0.0
        for x in v: s += x * x
        v[0] += sqrt(s) if v[0] >= 0 else -sqrt(s); s = 0.0
        for x in v: s += x * x
        for X, first in ((L, k), (Qt, 0)):
            for i in range(first, d):
                f = 0.0
                for j in range(d - k): f += X[i, k + j] * v[j]
                f *= 2 / s
                for j in range(d - k): X[i, k + j] -= f * v[j]
    for k in range(d):
        L[k, k + 1:] = 0
        if L[k, k] < 0: L[:, k] *= -1; Qt[:, k] *= -1
    return L, Qt
@njit
def along(p, M):
    out = np.zeros(M.shape[1])
    for i in range(len(p)):
        for j in range(M.shape[1]): out[j] += p[i] * M[i, j]
    return out
@njit
def mix(x, B):
    out = np.zeros(B.shape[1], np.int64)
    for i in range(len(x)):
        if x[i] != 0: out += int(x[i]) * B[i]
    return out
