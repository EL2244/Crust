"""Appendix A: read-out weights and conjugate factors; Z[zeta5] arithmetic."""
import numpy as np
from functools import lru_cache
from params import P, P4, QS, Q, TUNED, APPX
from ring import OMEGA0, gpow, gmul
from block import place

Z = [gpow(OMEGA0, 512 * e, P4) for e in range(385)]
_LOG5 = {1: 0, 2: 1, 4: 2, 3: 3}

def z5_matrix(t):
    """Mt[i][a] = coordinate i of t * zeta5^(2^a), coordinates on zeta5^(2^i)."""
    M = [[0] * 4 for _ in range(4)]
    for a in range(4):
        for b in range(4):
            e = (pow(2, a, 5) + pow(2, b, 5)) % 5
            if e == 0:
                for i in range(4): M[i][a] -= t[b]
            else: M[_LOG5[e]][a] += t[b]
    return np.array(M, dtype=object)
M_PI4, M_BAR4 = z5_matrix(APPX['PI4']), z5_matrix(APPX['BAR4'])
PI = (-9, 16, -9, 16); PIBAR = (16, -9, 16, -9)
M_PI, M_PIBAR = z5_matrix(PI), z5_matrix(PIBAR)

def z5_mul(M, x):
    """Product with an element of Z[zeta5] (matrix M) of x: object array (4, ...)."""
    return np.tensordot(M, x, axes=(1, 0))
def z5_T(M, x):
    return np.tensordot(M.T, x, axes=(1, 0))
def near(y): return (2 * y + P4) // (2 * P4)

def reduce_pi4(x):
    """x: object array (4, ...) -> short element congruent mod pi^4."""
    return x - z5_mul(M_PI4, near(z5_mul(M_BAR4, x)))

def Exp(r, m, z=0):
    a, t = divmod(r, 60); b, c = divmod(t, 10)
    return (77 * 2**(1 + 2 * (m // 10) + a) % 385, 55 * 3**(2 * z + b) % 385, 35 * 2**(m % 10 + c) % 385)

@lru_cache(None)
def Weights(k, j):
    w, m = place(k, j); part = w % 2
    K = TUNED['K1'] if j < 5 else TUNED['K2']
    f = -Q * K * pow(APPX['C'] * APPX['F'] * APPX['D']**part, -1, P4) % P4
    x = np.array([Z[sum(Exp(r, m)) % 385][part] * f % P4 for r in range(240)], dtype=object).reshape(4, 60)
    x = x - z5_T(M_PI4, near(z5_T(M_BAR4, x)))
    return x.reshape(240).astype(np.int64)

@lru_cache(None)
def ConjFactor(i, j):
    w, m = place(i if i < 3 else 6, j); part = w % 2
    if i >= 3 and w // 2 != i - 3: return np.zeros(240, dtype=np.int64)
    val = Q * QS[7] * TUNED['u_weight'] * (1 if j < 5 else TUNED['rho']) * pow(APPX['C'] * APPX['F'] * 385 * (7 * APPX['D'])**part, -1, P4) % P4
    x = []
    for r in range(240):
        t = (val, 0) if part == 0 else (0, val)
        for e in Exp(r, m):
            zz = Z[(-e) % 385]; t = gmul(t, ((zz[0] - 1) % P4, zz[1]), P4)
        x.append(t[0])
    x = reduce_pi4(np.array(x, dtype=object).reshape(4, 60))
    return x.reshape(240).astype(np.int64)
