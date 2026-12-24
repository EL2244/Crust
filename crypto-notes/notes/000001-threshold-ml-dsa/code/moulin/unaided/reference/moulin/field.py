"""Arithmetic in F_P, in F = F_P[Y]/(Y^3 - 7), and the slots NTT_P. Arrays are int64."""
import numpy as np

q = 8380417
P = 240 * q * 2**13 + 1
_INV_P = 1.0 / P
HALF = (P + 1) // 2          # the inverse of 2


def arr(x):
    return np.atleast_1d(np.asarray(x, dtype=np.int64))


def mul(a, b):
    """Product modulo P of values in [0, P)."""
    a, b = arr(a), arr(b)
    k = (a.astype(np.float64) * b.astype(np.float64) * _INV_P).astype(np.int64)
    r = a * b - k * P          # exact modulo 2^64, and in (-P, 2P)
    r += (r >> 63) & P
    r -= P
    r += (r >> 63) & P
    return r


def power(a, e):
    a = arr(a)
    r = np.ones_like(a)
    for bit in bin(e)[2:]:
        r = mul(r, r)
        if bit == "1":
            r = mul(r, a)
    return r


def centred(x, m):
    """x mod+- m, in (-m/2, m/2]."""
    r = np.asarray(x) % m
    return np.where(r > m // 2, r - m, r)


def fmul(a, b):
    """Product in F. The last axis holds the three coordinates."""
    a0, a1, a2 = a[..., 0], a[..., 1], a[..., 2]
    b0, b1, b2 = b[..., 0], b[..., 1], b[..., 2]
    c0 = mul(a0, b0) + 7 * (mul(a1, b2) + mul(a2, b1))
    c1 = mul(a0, b1) + mul(a1, b0) + 7 * mul(a2, b2)
    c2 = mul(a0, b2) + mul(a1, b1) + mul(a2, b0)
    shape = np.broadcast_shapes(a.shape, b.shape)
    return (np.stack([c0, c1, c2], axis=-1) % P).reshape(shape)


def embed(a):
    """Values of F_P as elements of F."""
    a = arr(a)
    return np.stack([a, np.zeros_like(a), np.zeros_like(a)], axis=-1)


Y_POWERS = np.eye(3, dtype=np.int64)     # 1, Y, Y^2

# Square roots. P - 1 = 2^17 * _ODD.
_ODD = (P - 1) >> 17
_gen = pow(7, _ODD, P)
_tab = np.ones(1, dtype=np.int64)
while len(_tab) < 2**17:
    _tab = np.concatenate([_tab, mul(_tab, pow(_gen, len(_tab), P))])
_order = np.argsort(_tab)
_sorted = _tab[_order]


def inverse_root(y):
    """(ok, 1/sqrt(y)) for the root below P/2. ok is False if a value is zero or no square."""
    y = arr(y)
    if (y == 0).any():
        return False, None
    w = power(y, (_ODD - 1) // 2)
    t = mul(mul(w, w), y)
    e = _order[np.searchsorted(_sorted, t)]
    if (e & 1).any():
        return False, None
    inv = mul(w, _tab[(-(e >> 1)) % 2**17])
    root = mul(y, inv)
    return True, np.where(root > P // 2, P - inv, inv)


VARPI = pow(7, (P - 1) // 512, P)
_brv = np.array([int(format(i, "08b")[::-1], 2) for i in range(256)])


def _powers(base, n):
    return np.array([pow(base, i, P) for i in range(n)], dtype=np.int64)


def _dft(a, w):
    a = a[..., _brv]
    lead = a.shape[:-1]
    h = 1
    while h < 256:
        a = a.reshape(lead + (256 // (2 * h), 2, h))
        u, v = a[..., 0, :], mul(a[..., 1, :], w[::128 // h][:h])
        a = np.stack([(u + v) % P, (u - v) % P], axis=-2)
        h *= 2
    return a.reshape(lead + (256,))


_tw = _powers(VARPI, 256)
_w = _powers(VARPI * VARPI % P, 128)
_iw = _powers(pow(VARPI, -2, P), 128)
INV256 = pow(256, -1, P)
_itw = mul(_powers(pow(VARPI, -1, P), 256), INV256)


def NTT_P(a):
    """Slot k is the value at varpi^(2k+1). The last axis has 256 entries."""
    return _dft(mul(arr(a) % P, _tw), _w)


def INTT_P(a):
    return mul(_dft(arr(a), _iw), _itw)


def conj_slots(a):
    return a[..., ::-1]


def lagrange(S, m):
    """Weights at 0 for the points of S, modulo the prime m."""
    out = []
    for i in S:
        num = den = 1
        for j in S:
            if j != i:
                num, den = num * j % m, den * (j - i) % m
        out.append(num * pow(den, -1, m) % m)
    return out


def degree_below(points, T, m):
    """Rows of points are values at 0, 1, 2, ... True if the differences of order T vanish."""
    d = np.asarray(points) % m
    for _ in range(T):
        d = (d[1:] - d[:-1]) % m
    return not d.any()
