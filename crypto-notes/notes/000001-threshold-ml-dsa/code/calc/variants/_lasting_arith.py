"""Arithmetic for full-size runs of the lasting engine: big residues as Python integers, ring products on small primes, and sums over rows on 16-bit limbs."""
import hashlib

import numpy as np

from _lasting_pool import P

U = np.uint64
obj = lambda x: np.array([int(v) for v in x], object)
cen = lambda x, m: (x + m // 2) % m - m // 2
near = lambda x, y: x + cen(y - x, P)
flip = lambda x: np.concatenate([x[..., :1], -x[..., :0:-1]], -1)  # const(u v) = <flip(u), v>


def limbs(x, count):
    """Non-negative integers as 16-bit limbs, in floats."""
    raw = b"".join(int(v).to_bytes(2 * count, "little") for v in x.flat)
    return np.frombuffer(raw, np.uint16).reshape(*x.shape, count).astype(float)


def join(x, bits=16):
    """The integers that limbs of any size below 2^62 stand for."""
    return x.astype(np.int64).astype(object).dot(np.array([1 << bits * i for i in range(x.shape[-1])], object))


def stream(w, count, *label):
    """Limbs of count values of w bits from a hash. A value of Q or more has chance under 2^-117, so no draw is refused."""
    size = -(-w // 16)
    x = np.frombuffer(hashlib.shake_128(repr(label).encode()).digest(2 * size * count), np.uint16).reshape(count, size).astype(np.int64)
    x[:, -1] &= (1 << w - 16 * (size - 1)) - 1
    return x


def small(count, *label): return np.frombuffer(hashlib.shake_128(repr(label).encode()).digest(8 * count), U) % U(P)


def fast(w, shape, seed):
    """The same from a fast generator, for the tags of lasting rows."""
    size = -(-w // 16)
    x = np.random.Generator(np.random.Philox(key=int.from_bytes(seed[:16], "little"))).integers(0, 1 << 16, (*shape, size), np.uint16)
    x[..., -1] &= (1 << w - 16 * (size - 1)) - 1
    return x.astype(float)


def columns_dot(w, x):
    """w: (columns, lists, limbs, rows), x: (columns, rows, limbs). For each list and column the sum over rows of the products, as integers."""
    c, k, size, r = w.shape
    y = (w.reshape(c, k * size, r) @ x).reshape(c, k, size, -1).astype(np.int64)
    out = np.zeros((c, k, 2 * size - 1), np.int64)
    for i in range(size):
        out[:, :, i:i + size] += y[:, :, i]
    return join(out).T


def small_dot(g, x, size=6):
    """An integer matrix with entries under 2^11 times a vector of signed integers under 2^(16 size - 1)."""
    off = 1 << 16 * size - 1
    return join(g.astype(float) @ limbs(x + off, size)) - off * obj(g.sum(1))


def mul_p(a, b):
    p = U(P)
    r = a * (b >> U(30)) % p
    r = ((r << U(15)) + a * (b >> U(15) & U(32767))) % p
    return ((r << U(15)) + a * (b & U(32767))) % p


class Transform:
    """Values at the odd powers of a root of order 2n, in natural order, for one modulus or for a column of moduli."""

    def __init__(t, n, mods, roots, mul):
        t.n, t.m, t.mul = n, np.array(mods, U), mul
        power = lambda e: np.array([[pow(r, e * k % (2 * n), m) for k in range(n)] for r, m in zip(roots, mods)], U)
        t.up, t.down, t.inv = power(1), power(-1), np.array([pow(n, -1, m) for m in mods], U)
        t.rev = np.array([int(format(i, "0%db" % (n.bit_length() - 1))[::-1], 2) for i in range(n)])

    def cyclic(t, a, table):
        g, n = len(t.m), t.n
        a, h, m = a[..., t.rev].reshape(g, -1, n), 1, t.m[:, None, None, None]
        while h < n:
            b = a.reshape(g, a.shape[1], -1, 2, h)
            u, v = b[:, :, :, 0], t.mul(b[:, :, :, 1], table[:, None, None, 0:n:n // h][..., :h], m)
            a, h = np.stack([(u + v) % m, (u + m - v) % m], 3).reshape(g, -1, n), 2 * h
        return a

    def forward(t, a):
        m = t.m[:, None, None]
        return t.cyclic(t.mul(a.reshape(len(t.m), -1, t.n), t.up[:, None], m), t.up).reshape(a.shape)

    def backward(t, a, scale=True):
        m = t.m[:, None, None]
        b = t.mul(t.cyclic(a.reshape(len(t.m), -1, t.n), t.down), t.down[:, None], m)
        return (t.mul(b, t.inv[:, None, None], m) if scale else b).reshape(a.shape)


def prime(x): return all(x % d for d in range(3, int(x**0.5) + 1, 2))


class Ring:
    """Z[X]/(X^n + 1): exact sums of products below 2^(30 g - 4), read modulo a number of choice, and slots modulo P."""

    def __init__(r, n, g):
        r.n, r.ps, x = n, [], (1 << 30) + 1
        while len(r.ps) < g:
            x -= 2048
            r.ps += [x] * prime(x)
        root = lambda p: next(y for y in (pow(a, (p - 1) // (2 * n), p) for a in range(2, 99)) if pow(y, n, p) == p - 1)
        r.t = Transform(n, r.ps, [root(p) for p in r.ps], lambda a, b, m: a * b % m)
        r.tp = Transform(n, [P], [pow(7, (P - 1) // (2 * n), P)], lambda a, b, m: mul_p(*np.broadcast_arrays(a, b)))
        r.m, r.M = np.array(r.ps, U), int(np.prod(np.array(r.ps, object)))
        r.cof, r.tables = np.array([pow(r.M // p, -1, p) for p in r.ps], U), {}

    def mods(r, x): return r.m.reshape(-1, *[1] * (x.ndim - 1))

    def to(r, x, bits=176):
        """Signed integers under 2^(bits - 1), with the ring on the last axis."""
        size, off = bits // 16, 1 << bits - 1
        table = np.array([[pow(2, 16 * i, p) for p in r.ps] for i in range(size)], float)
        y = np.moveaxis((limbs(x + off, size) @ table).astype(U), -1, 0)
        return r.t.forward((y + (r.m - np.array([off % p for p in r.ps], U)).reshape(r.mods(y).shape)) % r.mods(y))

    def mul(r, a, b): return a * b % r.mods(a if a.ndim >= b.ndim else b)
    def add(r, a, axis): return a.sum(axis) % r.mods(a.sum(axis))

    def back(r, y, mod):
        y = r.t.backward(y)
        c = (y * r.cof.reshape(r.mods(y).shape) % r.mods(y)).astype(float)
        k = np.rint((c / r.mods(y).astype(float)).sum(0))
        if mod not in r.tables:
            r.tables[mod] = limbs(obj([r.M // p % mod for p in r.ps] + [-r.M % mod]), -(-mod.bit_length() // 16))
        return join(np.moveaxis(np.concatenate([c, k[None]]), 0, -1) @ r.tables[mod]) % mod

    def exact(r, y): return cen(r.back(y, 1 << 207), 1 << 207)
    def slots(r, x): return obj(r.tp.forward(np.array(x % P, U).reshape(1, -1, r.n)).reshape(-1))
    def unslot(r, w): return cen(obj(r.tp.backward(np.array(w % P, U).reshape(1, -1, r.n), False).reshape(-1)), P)


GAUSS = np.arange(-155, 156)
MASS = np.cumsum(np.exp(-GAUSS**2 / (2 * 13.2**2)))


def chain(rng, spec, count):
    """Chain(m; a), on draws from the table of width 13.2 in double precision."""
    a = [1, 6]
    while len(a) < spec[0]:
        a.append(7 * a[-1] - a[-2])
    g = GAUSS[np.searchsorted(MASS, rng.random((count, spec[0] + 1)) * MASS[-1])]
    return join(g.astype(float) @ limbs(obj(a[:spec[0]] + [spec[1]]), 10))
