"""SPEC section 4: F, K, NTT, slots, lifts, compression, cosines."""
import numpy as np

U64, I64, F64 = np.uint64, np.int64, np.float64


def brv(i, b):
    return int(format(i, "0%db" % b)[::-1], 2) if b else 0


def prime_factors(n):
    out, f = [], 2
    while f * f <= n:
        if n % f == 0:
            out.append(f)
            while n % f == 0:
                n //= f
        f += 1 if f == 2 else 2
    return out + [n] if n > 1 else out


class Field:
    """F = Z/qZ on uint64 arrays with entries in 0..q, and K = F[Z]/(Z^e - beta) with the plane axis first."""

    def __init__(self, q, e, beta):
        assert q < 1 << 62
        self.q, self.qb, self.e, self.beta = q, q.bit_length(), e, beta
        self.Q = U64(q)
        fs = prime_factors(q - 1)
        self.gen = next(g for g in range(2, q) if all(pow(g, (q - 1) // f, q) != 1 for f in fs))
        self._pt, self._zeta = {}, {}

    # ---- F
    def of(self, a):
        """Signed integers to F."""
        return np.mod(np.asarray(a, dtype=I64), I64(self.q)).astype(U64)

    def cent(self, a):
        a = a.astype(I64)
        return np.where(a > (self.q - 1) // 2, a - self.q, a)

    def add(self, a, b):
        s = a + b
        return np.where(s >= self.Q, s - self.Q, s)

    def sub(self, a, b):
        return self.add(a, self.Q - b)

    def neg(self, a):
        return np.where(a == 0, a, self.Q - a)

    def _reduce(self, wrapped, estimate):
        """x mod q from x mod 2^64 and a float estimate of x, when x / q < 2^50."""
        quo = (estimate * (1.0 / self.q)).astype(U64)
        return np.mod((wrapped - quo * self.Q).view(I64), I64(self.q)).view(U64)

    def mul(self, a, b):
        a, b = np.asarray(a, U64), np.asarray(b, U64)
        if a.ndim == 0 and b.ndim == 0:
            return U64(int(a) * int(b) % self.q)
        af = a.astype(F64)
        if self.qb <= 50:
            return self._reduce(a * b, af * b.astype(F64))
        hi, lo = b >> U64(32), b & U64(0xFFFFFFFF)
        t = self._reduce(a * hi, af * hi.astype(F64))
        return self._reduce((t << U64(32)) + a * lo, t.astype(F64) * 2.0**32 + af * lo.astype(F64))

    def sum(self, a, axis):
        lo = (a & U64(0xFFFFFFFF)).sum(axis=axis) % self.Q
        hi = (a >> U64(32)).sum(axis=axis) % self.Q
        return self.add(np.atleast_1d(lo), self.mul(np.atleast_1d(hi), U64((1 << 32) % self.q))).reshape(np.shape(lo))

    def _limbs(self, a):
        return [((a >> U64(16 * i)) & U64(0xFFFF)).astype(F64) for i in range((self.qb + 15) // 16)]

    def mm(self, A, B):
        """Matrix product over F by 16-bit limbs; float64 products are exact below 2^53."""
        out = np.zeros((A.shape[0], B.shape[1]), U64)
        for o in range(0, A.shape[1], 1 << 16):
            la, lb = self._limbs(A[:, o:o + (1 << 16)]), self._limbs(B[o:o + (1 << 16)])
            for s in range(len(la) + len(lb) - 1):
                acc = sum(la[i] @ lb[s - i] for i in range(len(la)) if 0 <= s - i < len(lb))
                out = self.add(out, self.mul(acc.astype(U64) % self.Q, U64(pow(2, 16 * s, self.q))))
        return out

    def small_mm(self, R, B):
        """R @ B for a matrix R over {-1, 0, 1}."""
        out = np.zeros((R.shape[0], B.shape[1]), U64)
        lb = self._limbs(B)
        for o in range(0, R.shape[0], 4096):
            for o2 in range(0, R.shape[1], 8192):
                r = R[o:o + 4096, o2:o2 + 8192].astype(F64)
                for s, limb in enumerate(lb):
                    part = self.of((r @ limb[o2:o2 + 8192]).astype(I64))
                    out[o:o + 4096] = self.add(out[o:o + 4096], self.mul(part, U64(pow(2, 16 * s, self.q))))
        return out

    def powers(self, x, n):
        """Matrix with entry (c, i) = x_i^c, c in 0..n."""
        out = np.ones((n, len(x)), U64)
        for c in range(1, n):
            out[c] = self.mul(out[c - 1], x)
        return out

    # ---- NTT
    def root(self, M):
        assert (self.q - 1) % (2 * M) == 0
        return pow(self.gen, (self.q - 1) // (2 * M), self.q)

    def pt(self, M, i):
        return pow(self.root(M), 2 * brv(i, M.bit_length() - 1) + 1, self.q)

    def zeta(self, M):
        """zeta[i] = root(M)^brv(i)."""
        if M not in self._zeta:
            w, b, pw = self.root(M), M.bit_length() - 1, [1]
            for _ in range(M - 1):
                pw.append(pw[-1] * w % self.q)
            self._zeta[M] = np.array([pw[brv(i, b)] for i in range(M)], U64)
        return self._zeta[M]

    def ntt_block(self, a, M, block):
        """Entries block m .. (block + 1) m of NTT_M(a), for a with m coefficients on the last axis."""
        m, z, lead = a.shape[-1], self.zeta(M), a.shape[:-1]
        nb = 1
        while nb < m:
            first = (M // m + block) * nb
            a = a.reshape(lead + (nb, 2, m // (2 * nb)))
            t = self.mul(a[..., 1, :], z[first:first + nb].reshape(nb, 1))
            a = np.stack([self.add(a[..., 0, :], t), self.sub(a[..., 0, :], t)], axis=-2)
            nb *= 2
        return a.reshape(lead + (m,))

    def ntt(self, a, M=None):
        M = M or a.shape[-1]
        if a.shape[-1] < M:
            a = np.concatenate([a, np.zeros(a.shape[:-1] + (M - a.shape[-1],), U64)], axis=-1)
        return self.ntt_block(a, M, 0)

    def intt(self, a):
        """a_j = M^-1 sum_c v_c pt_c^-j, by undoing the butterflies."""
        M, lead = a.shape[-1], a.shape[:-1]
        z, nb = self.zeta(M), a.shape[-1] // 2
        while nb >= 1:
            a = a.reshape(lead + (nb, 2, M // (2 * nb)))
            zi = self.neg(z[nb:2 * nb][::-1]).reshape(nb, 1)  # zeta[nb + i]^-1 = -zeta[2 nb - 1 - i]
            a = np.stack([self.add(a[..., 0, :], a[..., 1, :]),
                          self.mul(self.sub(a[..., 0, :], a[..., 1, :]), zi)], axis=-2)
            nb //= 2
        return self.mul(a.reshape(lead + (M,)), U64(pow(M, -1, self.q)))

    def inv(self, a):
        return np.array([pow(int(x), -1, self.q) for x in a.reshape(-1)], U64).reshape(a.shape)

    # ---- K: scalars are tuples of e Python integers
    def kmul(self, a, b):
        out = [0] * self.e
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                out[(i + j) % self.e] += int(x) * int(y) * (self.beta if i + j >= self.e else 1)
        return tuple(v % self.q for v in out)

    def kadd(self, a, b):
        return tuple((int(x) + int(y)) % self.q for x, y in zip(a, b))

    def ksub(self, a, b):
        return tuple((int(x) - int(y)) % self.q for x, y in zip(a, b))

    def kconst(self, c):
        return (c % self.q,) + (0,) * (self.e - 1)

    def kinv(self, a):
        out, base, n = self.kconst(1), a, self.q**self.e - 2
        while n:
            if n & 1:
                out = self.kmul(out, base)
            base, n = self.kmul(base, base), n >> 1
        assert self.kmul(out, a) == self.kconst(1)
        return out

    def kscale(self, a, v):
        """Scalar a times the vector v, shape (e, ...)."""
        cols = [self.kmul(a, tuple(int(i == j) for i in range(self.e))) for j in range(self.e)]
        return self.mm(np.array(cols, U64).T.copy(), v.reshape(self.e, -1)).reshape(v.shape)

    def kdot(self, u, v):
        """Inner product over K of two vectors of shape (e, ...)."""
        g = self.mm(u.reshape(self.e, -1), v.reshape(self.e, -1).T)
        out = [0] * self.e
        for i in range(self.e):
            for j in range(self.e):
                out[(i + j) % self.e] += int(g[i, j]) * (self.beta if i + j >= self.e else 1)
        return tuple(x % self.q for x in out)


def zmul(a, b):
    """Product in Z[X]/(X^n + 1) of small polynomials."""
    n = len(a)
    c = np.append(np.convolve(a, b), 0)
    return c[:n] - c[n:]


def conj(a):
    return np.concatenate([a[:1], -a[:0:-1]])


def negacyclic_matrix(t):
    """T with T @ a = t a."""
    d = len(t)
    return np.array([[t[i - j] if i >= j else -t[d + i - j] for j in range(d)] for i in range(d)], I64)


def norm2(a):
    return sum(int(x) * int(x) for x in np.asarray(a).reshape(-1))


class Prf:
    """F_p and R_d for one d."""

    def __init__(self, p, l, g, t, tp, y0):
        self.p, self.l, self.g, self.t, self.tp, self.y0, self.d = p, l, g, t, tp, y0, len(t)
        self.T = negacyclic_matrix(t)
        self.Tobj = self.T.astype(object)
        self.ypow = [pow(y0, c, p) for c in range(self.d)]

    def pi(self, a):
        return sum(int(x) * y for x, y in zip(a, self.ypow)) % self.p

    def frac(self, mu):
        return [((mu * c % self.p) << 128) // self.p for c in self.tp]

    def lift(self, mu):
        n = [mu * c % self.p for c in self.tp]
        n = np.array([x if 2 * x < self.p else x - self.p for x in n], dtype=object)
        prod = self.Tobj.dot(n)
        assert all(x % self.p == 0 for x in prod)
        return np.array([x // self.p for x in prod], I64)

    def chi(self, z):
        return pow(z, self.g, self.p)


def embed(a, N):
    out = np.zeros(N, I64)
    out[::N // len(a)] = a
    return out


def slots(a, d):
    """(..., N) to (..., s, d): entry (i, c) is a[i + s c]."""
    s = a.shape[-1] // d
    return np.swapaxes(a.reshape(a.shape[:-1] + (d, s)), -1, -2)


def unslots(a):
    return np.swapaxes(a, -1, -2).reshape(a.shape[:-2] + (-1,))


def Compress(x, b, q):
    return np.array([((int(v) << (b + 1)) + q) // (2 * q) % (1 << b) for v in x.reshape(-1)], U64).reshape(x.shape)


def Decompress(y, b, q):
    return np.array([(q * int(v) + (1 << (b - 1))) >> b for v in y.reshape(-1)], U64).reshape(y.shape)


def cos_table():
    """round(2^9 cos(pi u / 512)); float64 is enough because no value is near a tie."""
    x = 512 * np.cos(np.pi * np.arange(257) / 512)
    assert np.abs(np.abs(x - np.round(x)) - 0.5).min() > 1e-6
    return [int(v) for v in np.round(x)]


def T(COS, N, u):
    v = (512 // N) * u % 1024
    if v > 512:
        v = 1024 - v
    return COS[v] if v <= 256 else -COS[512 - v]
