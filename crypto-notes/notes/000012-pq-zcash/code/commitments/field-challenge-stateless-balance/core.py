"""Bindings to integer_core.c, hashing, and exact arithmetic in Z[X]/(X^d + 1)."""
import ctypes
import hashlib
import os

import numpy as np

from sets import Q

lib = ctypes.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'integer_core.so'))


def ptr(a):
    return a.ctypes.data_as(ctypes.c_void_p)


def ints(x):
    return np.ascontiguousarray(x, dtype=np.int64)


# ---- hashing: SHAKE on an injective encoding, whose first item names the domain

def encode(x):
    if isinstance(x, bytes):
        tag, body = b'b', x
    elif isinstance(x, str):
        tag, body = b's', x.encode()
    elif isinstance(x, np.ndarray):
        tag, body = b'a', encode(x.shape) + ints(x).tobytes()
    elif isinstance(x, (list, tuple)):
        tag, body = b'l', b''.join(map(encode, x))
    elif x is None:
        tag, body = b'n', b''
    else:
        tag, body = b'i', str(int(x)).encode()
    return tag + len(body).to_bytes(4, 'little') + body


def absorb(*items, state=None):
    """A SHAKE256 state that has read the items, after those that state had read."""
    state = state.copy() if state else hashlib.shake_256()
    for x in items:
        state.update(encode(x))
    return state


def H(*items, n=32):
    return absorb(*items).digest(n)


def uniform(state, bound, count):
    """count integers, exactly uniform below bound, by rejection from the output of state."""
    bits = bound.bit_length()
    size, tries = (bits + 7) // 8, 2 * count + 2
    while True:
        out = state.digest(size * tries)
        x = [int.from_bytes(out[i:i + size], 'little') & ((1 << bits) - 1) for i in range(0, len(out), size)]
        x = [y for y in x if y < bound]
        if len(x) >= count:
            return x[:count]
        tries *= 2


def vectors(rows, n, d, *label):
    """rows vectors of R_q^n from one query."""
    need, k = rows * n * d, 2
    while True:
        w = np.frombuffer(hashlib.shake_128(encode(label)).digest(4 * k * need), '<u4') & (2 ** 28 - 1)
        w = w[w < Q]
        if len(w) >= need:
            return ints(w[:need]).reshape(rows, n, d)
        k += 1


# ---- randomness: a key is expanded by ChaCha20

def seed(*items):
    lib.seed(H(*items))


def skip():
    lib.rnd(ptr(np.zeros(1, np.uint64)), 1)


def gauss(count, variance):
    out = np.zeros(count, np.int64)
    lib.dg(ptr(out), count, ctypes.c_uint64(variance.numerator), ctypes.c_uint64(variance.denominator))
    return out


# ---- the ring

def mv(a, b):
    """Inner products of the vectors a[r] with b; a has shape (rows, n, d) and b has shape (n, d)."""
    a, b = ints(a), ints(b)
    out = np.zeros((a.shape[0], a.shape[2]), np.int64)
    lib.mv(ptr(out), ptr(a), ptr(b), *a.shape)
    return out


def mul(a, c):
    """Each ring element of a, times c."""
    return mv(a[:, None, :], c[None, :])


def conj(b):
    return np.concatenate([b[..., :1], -b[..., :0:-1]], -1)


def times_x(x, i):
    d = x.shape[-1]
    return np.concatenate([-x[..., d - i:], x[..., :d - i]], -1)


def product(a, b):
    """Product of two ring elements with Python integers."""
    d = len(a)
    out = [0] * d
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[(i + j) % d] += x * y if i + j < d else -x * y
    return out


def adjugate(g):
    """Norm(g) and Norm(g) / g, down the tower of subrings."""
    if len(g) == 1:
        return g[0], [1]
    h = [x if i % 2 == 0 else -x for i, x in enumerate(g)]
    norm, a = adjugate(product(g, h)[::2])
    spread = [0] * len(g)
    spread[::2] = a
    return norm, product(spread, h)
