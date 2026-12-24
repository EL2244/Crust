"""Exact arithmetic in Z[Z]/(Z^256 + 1) for the toy on the engine over modules, with the primes and constants of the text.

A value is an array of Python integers whose last axis holds the 256 coefficients. Products go through balanced limbs of 16 bits and a transform in floating point, whose error stays far under 1/2.
"""
import hashlib
import math

import numpy as np

D = 256
P = 240 * 8380417 * 2**13 + 1
p0, p1, p2, p3 = 2**50 - 591, 2**34 - 143, 2**34 - 207, 2**46 - 1103
Q1, Q2, Q3 = p0 * p1 * p2 * p3, p0 * p1 * p2, p1 * p2
W = 24  # bytes of a value in a message
TWIST = np.exp(1j * np.pi * np.arange(128) / 256)


def obj(x): return x if x.dtype == object else x.astype(object)
def zeros(*shape): return np.zeros(shape + (D,), object)
def cent(x, q): return (x + q // 2) % q - q // 2
def rnd(x, g): return (2 * x + g) // (2 * g)
def near(x, y): return x + cent(y - x, P)
def top(x): return max(int(x.max()), -int(x.min())) if x.size else 0
def within(x, b): return top(x) <= b
def norm2(x): return int((obj(x) * obj(x)).sum())
def enc(x): return b"".join([int(v).to_bytes(W, "little", signed=True) for v in x.flat])


def dec(b, shape):
    out = np.empty(len(b) // W, object)
    out[:] = [int.from_bytes(b[i:i + W], "little", signed=True) for i in range(0, len(b), W)]
    return out.reshape(shape)


def limbs(x):
    """Balanced limbs, on a new axis before the last one."""
    t = top(x)
    if t < 2**15:
        return x.astype(np.float64)[..., None, :]
    n = (t.bit_length() + 17) // 16
    bias = sum(1 << (15 + 16 * i) for i in range(n))
    u = np.frombuffer(b"".join([(int(v) + bias).to_bytes(2 * n, "little") for v in x.flat]), "<u2")
    return np.moveaxis(u.reshape(x.shape + (n,)), -1, -2) - 32768.0


def join(v):
    """The integers behind limbs of any size under 2^53."""
    v = np.rint(v).astype(np.int64)
    v = np.concatenate([v, np.zeros(v.shape[:-2] + (4, v.shape[-1]), np.int64)], -2)
    for i in range(v.shape[-2] - 1):
        v[..., i + 1, :] += v[..., i, :] >> 16
    b, w = np.ascontiguousarray(np.moveaxis(v & 65535, -2, -1).astype("<u2")).tobytes(), 2 * v.shape[-2]
    out = np.empty(len(b) // w, object)
    out[:] = [int.from_bytes(b[i:i + w], "little", signed=True) for i in range(0, len(b), w)]
    return out.reshape(v.shape[:-2] + v.shape[-1:])


class F:
    """A value in the transform, kept for several products."""

    def __init__(s, x, raw=False):
        v = x if raw else limbs(x)
        s.v = np.fft.fft((v[..., :128] + 1j * v[..., 128:]) * TWIST)

    def view(s, v):
        o = F.__new__(F)
        o.v = v
        return o

    def conj(s): return s.view(s.v.conj())
    def __getitem__(s, i): return s.view(s.v[i])


def mm(a, b):
    """The product of an r by k and a k by c matrix of elements, over the integers."""
    a, b = (x.v if isinstance(x, F) else F(x).v for x in (a, b))
    la, lb = a.shape[2], b.shape[2]
    out = np.zeros((a.shape[0], b.shape[1], la + lb - 1, 128), complex)
    if la <= lb:
        for i in range(la):
            out[:, :, i:i + lb] += np.einsum("rkf,kclf->rclf", a[:, :, i], b)
    else:
        for i in range(lb):
            out[:, :, i:i + la] += np.einsum("rklf,kcf->rclf", a, b[:, :, i])
    out = np.fft.ifft(out) / TWIST
    return join(np.concatenate([out.real, out.imag], -1))


def mv(a, x): return mm(a, x[:, None])[:, 0]


def ew(a, b):
    """Products entry by entry of two lists of elements."""
    a, b = (x.v if isinstance(x, F) else F(x).v for x in (a, b))
    la, lb = a.shape[-2], b.shape[-2]
    out = np.zeros(np.broadcast_shapes(a.shape[:-2], b.shape[:-2]) + (la + lb - 1, 128), complex)
    for i in range(la):
        out[..., i:i + lb, :] += a[..., i:i + 1, :] * b
    out = np.fft.ifft(out) / TWIST
    return join(np.concatenate([out.real, out.imag], -1))


def by(ch, x): return ew(F(ch), x.reshape(-1, D)).reshape(x.shape)


def wide(x):
    """An element of the ring of challenges, from its 128 coefficients."""
    out = np.zeros(x.shape[:-1] + (D,), x.dtype)
    out[..., ::2] = x
    return out


def parts(x): return np.stack([x[..., ::2], x[..., 1::2]], -2).reshape(-1, 128)
def unparts(x): return np.stack([x[0::2], x[1::2]], -1).reshape(-1, D)


RT = pow(7, (P - 1) // (2 * D), P)
POW = np.array([pow(RT, e, P) for e in range(2 * D)], object)
EXP = np.outer(2 * np.arange(D) + 1, np.arange(D)) % (2 * D)
TO_SLOTS, FROM_SLOTS = limbs(POW[EXP]), limbs(POW[-EXP % (2 * D)].T)  # [row, limb, column]


def lin(m, x):
    v = limbs(obj(x) % P)
    out = np.zeros(v.shape[:-2] + (v.shape[-2] + m.shape[1] - 1, D))
    for i in range(m.shape[1]):
        out[..., i:i + v.shape[-2], :] += v @ m[:, i].T
    return join(out) % P


def slots(x): return lin(TO_SLOTS, x)
def unslot(w): return cent(lin(FROM_SLOTS, w), P)


def weights(m, last=0):
    a = [1, 6]
    while len(a) < m:
        a.append(7 * a[-1] - a[-2])
    return a[:m] + ([int(last[0] * a[m - 1] // last[1])] if last else [])


def shake(n, *a): return hashlib.shake_256(repr(a).encode()).digest(n)
def normals(count, each, *name): return np.random.default_rng(int.from_bytes(shake(16, *name), "little")).standard_normal((count, each))
def small(count, *name, width=4.2): return np.clip(np.rint(width * normals(count, 1, *name)[:, 0]), -48, 48).astype(np.int64).astype(object)


def chain(law, count, *name):
    """Chain(m) or Chain(m; last), on rounded normal values in place of the table."""
    a = np.array(weights(*law), object)
    return join(limbs(a) @ np.rint(13.2 * normals(count, len(a), *name)).T)


def uniform(q, count, *name):
    """Values modulo q from 32 bytes each, so that one stream gives one value modulo each divisor of q."""
    b, out = shake(32 * count, *name), np.empty(count, object)
    out[:] = [int.from_bytes(b[i:i + 32], "little") % q for i in range(0, len(b), 32)]
    return out


def interval(h, count, *name): return uniform(2 * h, count, *name) - h
def inner(x, h, m): return int(x.min()) >= -h + m and int(x.max()) < h - m


def root(x):
    """The square root below P/2, or None. P - 1 has the factor 2^17."""
    if x % P == 0 or pow(x, (P - 1) // 2, P) != 1:
        return None
    s, q = 17, (P - 1) >> 17
    m, c, t, r = s, pow(7, q, P), pow(x, q, P), pow(x, (q + 1) // 2, P)
    while t != 1:
        i, u = 0, t
        while u != 1:
            u, i = u * u % P, i + 1
        b = pow(c, 1 << (m - i - 1), P)
        m, c, t, r = i, b * b % P, t * b * b % P, r * b % P
    return min(r, P - r)


def divide(y, ch):
    """The short x with ch x = y."""
    v = np.fft.ifft(F(y).v[..., 0, :] / F(ch).v[0]) / TWIST
    return np.rint(np.concatenate([v.real, v.imag], -1)).astype(np.int64).astype(object)


def length(x): return math.isqrt(norm2(x))
