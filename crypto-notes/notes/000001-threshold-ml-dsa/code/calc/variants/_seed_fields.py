"""The rings of proofs/seed-engine.md. Points: GF(32), GR(16, 5), F_q. Check rings: GF(2^320), GR(16, 260), F_(q^11).

GF(2^320) is GF(2^64)[x] modulo x^5 + x^2 + 1, and GR(16, 260) is GR(16, 5)[y] modulo y^52 + y^3 + 1, so each holds its ring of points.
"""
import numpy as np
from numba import njit

Q = 8380417
U = np.uint64
EM = np.zeros((32, 32), np.uint8)
for _a in range(32):
    for _b in range(32):
        _p = 0
        for _i in range(5):
            _p ^= (_a << _i) * (_b >> _i & 1)
        for _i in (8, 7, 6, 5):
            _p ^= (0b100101 << _i - 5) * (_p >> _i & 1)
        EM[_a, _b] = _p


@njit(inline="always")
def _raw(a, b, T, lo, hi):
    for j in range(5):
        T[j, 0, 0] = T[j, 0, 1] = T[j, 1, 1] = U(0)
        T[j, 1, 0] = b[j]
        for t in range(2, 16, 2):
            T[j, t, 0] = T[j, t >> 1, 0] << U(1)
            T[j, t, 1] = T[j, t + 1, 1] = (T[j, t >> 1, 1] << U(1)) | (T[j, t >> 1, 0] >> U(63))
            T[j, t + 1, 0] = T[j, t, 0] ^ b[j]
    for s in range(9):
        lo[s] = hi[s] = U(0)
    for k in range(15, -1, -1):
        for s in range(9):
            hi[s] = (hi[s] << U(4)) | (lo[s] >> U(60))
            lo[s] <<= U(4)
        for i in range(5):
            nb = (a[i] >> U(4 * k)) & U(15)
            for j in range(5):
                lo[i + j] ^= T[j, nb, 0]
                hi[i + j] ^= T[j, nb, 1]


@njit(inline="always")
def _cut(lo, hi, o):
    for s in range(8, 4, -1):
        lo[s - 3] ^= lo[s]
        lo[s - 5] ^= lo[s]
        hi[s - 3] ^= hi[s]
        hi[s - 5] ^= hi[s]
    for s in range(5):
        h = hi[s] ^ (hi[s] >> U(63)) ^ (hi[s] >> U(61)) ^ (hi[s] >> U(60))
        o[s] = lo[s] ^ h ^ (h << U(1)) ^ (h << U(3)) ^ (h << U(4))


@njit
def kmul(a, b):
    n = max(len(a), len(b))
    o, T, lo, hi = np.empty((n, 5), U), np.empty((5, 16, 2), U), np.empty(9, U), np.empty(9, U)
    for i in range(n):
        _raw(a[i % len(a)], b[i % len(b)], T, lo, hi)
        _cut(lo, hi, o[i])
    return o


@njit
def kdot(a, b):
    o, T, lo, hi = np.empty((1, 5), U), np.empty((5, 16, 2), U), np.empty(9, U), np.empty(9, U)
    sl, sh = np.zeros(9, U), np.zeros(9, U)
    for i in range(len(a)):
        _raw(a[i], b[i], T, lo, hi)
        for s in range(9):
            sl[s] ^= lo[s]
            sh[s] ^= hi[s]
    _cut(sl, sh, o[0])
    return o


@njit
def ksc(p, a):
    n = max(len(p), len(a))
    o = np.zeros((n, 5), U)
    for i in range(n):
        e, x = p[i % len(p)], a[i % len(a)]
        a0, a1, a2, a3, a4 = x[0], x[1], x[2], x[3], x[4]
        for t in range(5):
            if e >> t & 1:
                o[i, 0] ^= a0
                o[i, 1] ^= a1
                o[i, 2] ^= a2
                o[i, 3] ^= a3
                o[i, 4] ^= a4
            a0, a1, a2, a3, a4 = a4, a0, a1 ^ a4, a2, a3
    return o


@njit
def kexp(table, e):
    """The product of table[w, byte w of the exponent]: a power of a fixed base."""
    o, T, lo, hi = np.empty((len(e), 5), U), np.empty((5, 16, 2), U), np.empty(9, U), np.empty(9, U)
    for i in range(len(e)):
        o[i] = table[0, e[i, 0]]
        for w in range(1, e.shape[1]):
            _raw(table[w, e[i, w]], o[i], T, lo, hi)
            _cut(lo, hi, o[i])
    return o


@njit
def kpack(p):
    """Points of 320 bits as the point of one element, on the basis x^a y^b."""
    o = np.zeros((len(p), 5), U)
    for i in range(len(p)):
        for t in range(320):
            e = EM[p[i, t], 1 << (t >> 6)]
            for s in range(5):
                o[i, s] ^= U(e >> s & 1) << U(t & 63)
    return o


@njit(inline="always")
def _rraw(a, b, w):
    for i in range(5):
        for s in range(52):
            c = np.uint16(a[i, s])
            if c:
                for j in range(5):
                    for t in range(52):
                        w[i + j, s + t] += c * np.uint16(b[j, t])


@njit(inline="always")
def _rcut(w, o):
    for i in range(8, 4, -1):
        for s in range(103):
            w[i - 3, s] -= w[i, s]
            w[i - 5, s] -= w[i, s]
    for i in range(5):
        for s in range(102, 51, -1):
            w[i, s - 49] -= w[i, s]
            w[i, s - 52] -= w[i, s]
        for s in range(52):
            o[i, s] = w[i, s] & 15


@njit
def rmul(a, b):
    n = max(len(a), len(b))
    o, w = np.empty((n, 5, 52), np.uint8), np.empty((9, 103), np.uint16)
    for i in range(n):
        w[:] = 0
        _rraw(a[i % len(a)], b[i % len(b)], w)
        _rcut(w, o[i])
    return o


@njit
def rdot(a, b):
    o, w = np.empty((1, 5, 52), np.uint8), np.zeros((9, 103), np.uint16)
    for i in range(len(a)):
        _rraw(a[i], b[i], w)
    _rcut(w, o[0])
    return o


@njit
def fmul(a, b):
    n = max(len(a), len(b))
    o, w = np.empty((n, 11), np.int64), np.empty(21, np.int64)
    for i in range(n):
        w[:] = 0
        for s in range(11):
            for t in range(11):
                w[s + t] += a[i % len(a), s] * b[i % len(b), t]
        for s in range(11):
            o[i, s] = (w[s] + (2 * w[s + 11] if s < 10 else 0)) % Q
    return o


def zmul(a, b):
    o = np.zeros(np.broadcast_shapes(a.shape, b.shape)[:-1] + (9,), np.uint8)
    for i in range(5):
        o[..., i:i + 5] += a[..., i:i + 1] * b
    for i in (8, 7, 6, 5):
        o[..., i - 3] -= o[..., i]
        o[..., i - 5] -= o[..., i]
    return o[..., :5] & 15


def residues(raw, n):
    b = np.frombuffer(raw, np.uint8).astype(np.int64)
    v = b[0::3] + (b[1::3] << 8) + ((b[2::3] & 127) << 16)
    v = v[v < Q][:n]
    assert len(v) == n
    return v


class Ring:
    """mod is the modulus of a value's digits. A wire is an array of points, and a message an array of values."""

    def __init__(s, name, fam, mod, tail, dtype, mul, whole=False):
        s.name, s.fam, s.mod, s.tail, s.dtype, s.mul, s.whole = name, fam, mod, tail, dtype, mul, whole
        s.vtail = tail if whole else ()

    def zero(s, n): return np.zeros((n,) + s.tail, s.dtype)
    def add(s, a, b): return a ^ b if s.fam == 0 else (a + b) & 15 if s.fam == 1 else (a + b) % Q
    def sub(s, a, b): return a ^ b if s.fam == 0 else (a - b) & 15 if s.fam == 1 else (a - b) % Q
    def total(s, a): return np.bitwise_xor.reduce(a, 0)[None] if s.fam == 0 else (a.sum(0, dtype=np.int64)[None] % s.mod).astype(s.dtype)
    def dot(s, a, b): return kdot(a, b) if s is K else rdot(b, a) if s is R else s.total(s.mul(a, b))
    def size(s, n): return {"B": -(-n // 8), "Z": n, "Q": 3 * (n + n // 200 + 40), "K": 40 * n, "R": 260 * n, "F": 3 * (11 * n + n // 16 + 40)}[s.name]

    def values(s, raw, n, mod=None):
        if s.fam == 2:
            return residues(raw, n * (11 if s.whole else 1)).reshape((n,) + s.vtail)
        if s is K:
            return np.frombuffer(raw, U).reshape(n, 5).copy()
        b = np.frombuffer(raw, np.uint8)
        return np.unpackbits(b)[:n] if s is B else (b & (mod or 16) - 1).reshape((n,) + s.vtail)

    def const(s, v):
        if s is not Z:
            return v.astype(s.dtype)
        o = s.zero(len(v))
        o[:, 0] = v & 15
        return o

    def pr(s, a, mod=None): return a & 1 if s is B else a[:, 0] & (mod or 16) - 1 if s is Z else a

    def sc(s, p, a):
        """Points of the family's own ring of points times a wire."""
        if not s.whole:
            return s.mul(p, a)
        return ksc(p, a) if s is K else rmul(s.up(p), a) if s is R else p[:, None] * a % Q

    def up(s, p):
        """A wire over the ring of points as a wire over the check ring."""
        if p.shape[1:] == s.tail and p.dtype == s.dtype:
            return p
        o = s.zero(len(p))
        if s is K:
            o[:] = p[:, None] >> np.arange(5, dtype=np.uint8) & 1
        else:
            o[..., 0] = p
        return o

    def power(s, a, e):
        o = s.up(POINT[s.fam].at(1)) if s.whole else s.at(1)
        for bit in bin(e)[2:]:
            o = s.mul(o, o)
            o = s.mul(o, a) if bit == "1" else o
        return o

    def inv(s, a): return s.power(a, {"B": 31, "Z": 31 * 8, "Q": Q - 1, "K": 2**320 - 1, "F": Q**11 - 1}[s.name] - 1)
    def at(s, j): return np.array([[j >> i & 1 for i in range(5)]] if s is Z else [j], s.dtype)

    def weight(s, x, node, nodes):
        """The Lagrange weight of one node at x, in a ring of points."""
        top = low = s.at(1)
        for m in nodes:
            if m != node:
                top, low = s.mul(top, s.sub(s.at(x), s.at(m))), s.mul(low, s.sub(s.at(node), s.at(m)))
        return s.mul(top, s.inv(low))

    def basis(s, n, z):
        """The Lagrange weights of the nodes 0 .. n - 1 at an element of a check ring."""
        P, out = POINT[s.fam], []
        d = [s.sub(z, s.up(P.at(m))) for m in range(n)]
        for m in range(n):
            top, low = s.up(P.at(1)), P.at(1)
            for i in range(n):
                if i != m:
                    top, low = s.mul(top, d[i]), P.mul(low, P.sub(P.at(m), P.at(i)))
            out.append(s.sc(P.inv(low), top))
        return out

    def node(s, z): return any(not (s.sub(z, s.up(POINT[s.fam].at(m))) & (1 if s is R else -1 if s is F else U(2**64 - 1))).any() for m in range(15))


B = Ring("B", 0, 2, (), np.uint8, lambda a, b: EM[a, b])
Z = Ring("Z", 1, 16, (5,), np.uint8, zmul)
P = Ring("Q", 2, Q, (), np.int64, lambda a, b: a * b % Q)
K = Ring("K", 0, 2, (5,), U, kmul, True)
R = Ring("R", 1, 16, (5, 52), np.uint8, rmul, True)
F = Ring("F", 2, Q, (11,), np.int64, fmul, True)
POINT, CHECK = (B, Z, P), (K, R, F)
ORDER = 2**320 - 1
PRIMES = (3, 5, 5, 11, 17, 31, 41, 257, 641, 61681, 65537, 414721, 3602561, 4278255361, 6700417, 44479210368001, 94455684953484563055991838558081)
ONE = K.up(B.at(1))


def irreducible(poly, n):
    """Rabin's test over GF(2), for a polynomial given as an integer."""
    def square(a):
        a = int("0".join(bin(a)[2:]), 2)
        while a.bit_length() > n:
            a ^= poly << a.bit_length() - n - 1
        return a

    def gcd(a, b):
        while b:
            while a.bit_length() >= b.bit_length():
                a ^= b << a.bit_length() - b.bit_length()
            a, b = b, a
        return a
    x = [2]
    for _ in range(n):
        x.append(square(x[-1]))
    return x[n] == 2 and all(gcd(poly, x[n // p] ^ 2) == 1 for p in (2, 3, 5, 13) if n % p == 0 and n > p)


def generator():
    for t in range(2, 99):
        w = np.array([[t, 1, 0, 0, 0]], U)
        if all((K.power(w, ORDER // p) != ONE).any() for p in set(PRIMES)):
            return w


def table(w):
    out = np.empty((40, 256, 5), U)
    for i in range(40):
        row = ONE
        while len(row) < 256:
            row, w = np.concatenate([row, kmul(row, w)]), kmul(w, w)
        out[i] = row
    return out
