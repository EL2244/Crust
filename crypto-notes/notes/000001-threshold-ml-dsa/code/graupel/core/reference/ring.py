"""Rings R, R2, R1; primes; evaluation form (section 4); G_e = Z_{P^e}[sqrt7]; slots."""
import numpy as np
from functools import lru_cache
from params import P, P4, QS, Q, QP
from mldsa import ntt_mod, intt_mod, brv8

def factor_small(n):
    f = []; d = 2
    while d * d <= n:
        while n % d == 0:
            f.append(d); n //= d
        d += 1
    if n > 1: f.append(n)
    return sorted(set(f))

def matinv_mod(M, p):
    n = len(M); A = [[int(x) % p for x in row] + [int(i == j) for j in range(n)] for i, row in enumerate(M)]
    for c in range(n):
        piv = next(r for r in range(c, n) if A[r][c] % p)
        A[c], A[piv] = A[piv], A[c]
        inv = pow(A[c][c], -1, p)
        A[c] = [x * inv % p for x in A[c]]
        for r in range(n):
            if r != c and A[r][c]:
                f = A[r][c]; A[r] = [(x - f * y) % p for x, y in zip(A[r], A[c])]
    return [row[n:] for row in A]

def apply_small(Mat, x, axis, p):
    """y[..i..] = sum_j Mat[i][j] x[..j..] mod p along axis, without int64 overflow."""
    x = np.moveaxis(x, axis, 0)
    n = len(Mat)
    out = np.zeros_like(x)
    for j in range(n):
        col = np.array([Mat[i][j] for i in range(n)], dtype=np.int64).reshape((n,) + (1,) * (x.ndim - 1))
        out = (out + col * x[j][None]) % p
    return np.moveaxis(out, 0, axis)

class PrimeCtx:
    def __init__(self, qi):
        self.q = qi
        assert (qi - 1) % 197120 == 0
        g = 2
        while any(pow(g, (qi - 1) // r, qi) == 1 for r in (2, 5, 7, 11)):
            g += 1
        self.g = g
        self.w = pow(g, (qi - 1) // 197120, qi)
        self.psi = pow(self.w, 385, qi)
        self.zetas = np.array([pow(self.psi, brv8(m), qi) for m in range(256)], dtype=np.int64)
        t5, t7, t11 = pow(self.w, 39424, qi), pow(self.w, 28160, qi), pow(self.w, 17920, qi)
        self.M5 = [[pow(t5, pow(2, a + ap, 5), qi) for ap in range(4)] for a in range(4)]
        self.M7 = [[pow(t7, pow(3, b + bp, 7), qi) for bp in range(6)] for b in range(6)]
        self.M11 = [[pow(t11, pow(2, c + cp, 11), qi) for cp in range(10)] for c in range(10)]
        self.M5i, self.M7i, self.M11i = (matinv_mod(m, qi) for m in (self.M5, self.M7, self.M11))

@lru_cache(None)
def ctx(i):
    return PrimeCtx(QS[i])

# Shapes: R2 element (..., 60, 256) components 10b+c; R1 element (..., 240, 256) components 60a+10b+c.
def eval_R2(c, i):
    k = ctx(i); p = k.q
    x = ntt_mod(np.asarray(c) % p, p, k.zetas)
    sh = x.shape
    x = x.reshape(sh[:-2] + (6, 10, 256))
    x = apply_small(k.M11, x, -2, p)
    x = apply_small(k.M7, x, -3, p)
    return x.reshape(sh)

def coef_R2(e, i):
    k = ctx(i); p = k.q
    sh = e.shape
    x = np.asarray(e).reshape(sh[:-2] + (6, 10, 256)) % p
    x = apply_small(k.M7i, x, -3, p)
    x = apply_small(k.M11i, x, -2, p)
    return intt_mod(x.reshape(sh), p, k.zetas)

def eval_R1(c, i):
    k = ctx(i); p = k.q
    x = ntt_mod(np.asarray(c) % p, p, k.zetas)
    sh = x.shape
    x = x.reshape(sh[:-2] + (4, 6, 10, 256))
    x = apply_small(k.M11, x, -2, p)
    x = apply_small(k.M7, x, -3, p)
    x = apply_small(k.M5, x, -4, p)
    return x.reshape(sh)

def coef_R1(e, i):
    k = ctx(i); p = k.q
    sh = e.shape
    x = np.asarray(e).reshape(sh[:-2] + (4, 6, 10, 256)) % p
    x = apply_small(k.M5i, x, -4, p)
    x = apply_small(k.M7i, x, -3, p)
    x = apply_small(k.M11i, x, -2, p)
    return intt_mod(x.reshape(sh), p, k.zetas)

def ntt_R(a, i):
    """An element of R at prime i in evaluation form (256 values); it acts on each component."""
    k = ctx(i)
    return ntt_mod(np.asarray(a) % k.q, k.q, k.zetas)

# ---------- RNS helpers ----------
def to_rns(vals, primes):
    """vals: object or int array of integers -> int64 array (len(primes), ...)."""
    v = np.asarray(vals, dtype=object)
    return np.stack([np.array((v % QS[i]).astype(np.int64), dtype=np.int64) for i in primes])

def crt(res, primes):
    """res: int64 array (len(primes), ...) -> object array of integers in [0, prod)."""
    M = 1
    for i in primes: M *= QS[i]
    out = np.zeros(res.shape[1:], dtype=object)
    for k, i in enumerate(primes):
        Mi = M // QS[i]; c = Mi * pow(Mi, -1, QS[i])
        out = out + res[k].astype(object) * c
    return out % M

def centred(x, M):
    x = np.asarray(x, dtype=object) % M
    return np.where(x > M // 2, x - M, x)

# ---------- G_e arithmetic (pairs a + b sqrt7) with Python ints ----------
def gmul(x, y, m):
    return ((x[0] * y[0] + 7 * x[1] * y[1]) % m, (x[0] * y[1] + x[1] * y[0]) % m)

def gpow(x, e, m):
    r = (1, 0)
    while e:
        if e & 1: r = gmul(r, x, m)
        x = gmul(x, x, m); e >>= 1
    return r

def gadd(x, y, m): return ((x[0] + y[0]) % m, (x[1] + y[1]) % m)

OMEGA0 = gpow((7, 1), 3 * P**6, P4)

def e_a(a):
    return pow(5, a, 512) if a < 128 else 512 - pow(5, a - 128, 512)

def rot(a, i):
    return 128 * (a // 128) + (a + i) % 128

def slot_roots(z, m, a, mod=P4):
    """(X, zeta5, zeta7, zeta11) at slot (z, m, a) as elements of G_e (mod = P^e)."""
    w = OMEGA0 if mod == P4 else (OMEGA0[0] % mod, OMEGA0[1] % mod)
    return (gpow(w, 385 * e_a(a), mod), gpow(w, 39424 * pow(2, 1 + 2 * (m // 10)), mod),
            gpow(w, 28160 * pow(3, 2 * z), mod), gpow(w, 17920 * pow(2, m % 10), mod))

# zeta-monomial basis: component 60a+10b+c multiplies zeta5^(2^a) zeta7^(3^b) zeta11^(2^c)
def comp_exponents(r):
    a, rem = divmod(r, 60); b, c = divmod(rem, 10)
    return pow(2, a, 5), pow(3, b, 7), pow(2, c, 11)

def zeta_slot_values(z, m, mod=P4):
    """Values of the 240 zeta-monomials at slot row (z, m): list of G_e pairs."""
    _, z5, z7, z11 = slot_roots(z, m, 0, mod)
    out = []
    for r in range(240):
        e5, e7, e11 = comp_exponents(r)
        out.append(gmul(gmul(gpow(z5, e5, mod), gpow(z7, e7, mod), mod), gpow(z11, e11, mod), mod))
    return out

XI = None
def xi_table():
    """xi_a with X = xi_a sqrt7 mod P at slot position a."""
    global XI
    if XI is None:
        w1 = (OMEGA0[0] % P, OMEGA0[1] % P)
        XI = []
        for a in range(256):
            x = gpow(w1, 385 * e_a(a), P)
            assert x[0] == 0
            XI.append(x[1])
    return XI

def slots_mod_P(coefs):
    """Evaluate R1 elements (..., 240, 256) integer coefficients at the 15360 slots mod P.
    Returns (re, im) arrays (..., 3, 20, 256) with value re + im sqrt7 in G1."""
    c = np.asarray(coefs) % P
    xi = xi_table()
    # powers of X_a = xi sqrt7 : X^n = xi^n 7^(n//2) sqrt7^(n%2)
    Ve = np.zeros((256, 256), dtype=np.int64); Vo = np.zeros((256, 256), dtype=np.int64)
    for a in range(256):
        for nn in range(256):
            v = pow(xi[a], nn, P) * pow(7, nn // 2, P) % P
            (Ve if nn % 2 == 0 else Vo)[a, nn] = v
    pe = (c @ Ve.T) % P    # (..., 240, 256a) rational part of comp(X_a)
    po = (c @ Vo.T) % P    # sqrt7 part
    sh = c.shape[:-2]
    re = np.zeros(sh + (3, 20, 256), dtype=np.int64); im = np.zeros_like(re)
    for z in range(3):
        for m in range(20):
            zv = zeta_slot_values(z, m, P)
            A0 = np.array([v[0] for v in zv], dtype=np.int64); A1 = np.array([v[1] for v in zv], dtype=np.int64)
            # sum_r (pe + po s7)(A0 + A1 s7)
            re[..., z, m, :] = (np.einsum('...ra,r->...a', pe, A0) + 7 * np.einsum('...ra,r->...a', po, A1)) % P
            im[..., z, m, :] = (np.einsum('...ra,r->...a', pe, A1) + np.einsum('...ra,r->...a', po, A0)) % P
    return re, im
