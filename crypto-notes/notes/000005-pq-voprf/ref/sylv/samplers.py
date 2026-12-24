"""SPEC section 5: secret samplers."""
from bisect import bisect_right
from itertools import accumulate
import numpy as np

U64, I64 = np.uint64, np.int64


def tables():
    top = 255 * 255  # common denominator 2048^top
    w = [(1 if j == 0 else 2) * 2045**(j * j) << (11 * (top - j * j)) for j in range(256)]
    Z = sum(w)
    a = [(w[j] << 31) // Z if j < 96 else 0 for j in range(256)]
    Rm = (1 << 31) - sum(a)
    b = [(((w[j] << 31) - a[j] * Z) << 127) // (Rm * Z) for j in range(256)]
    b[0] += (1 << 127) - sum(b)
    return list(accumulate(a[:96])), list(accumulate(b[:255])), Rm


FAST, SLOW, RM = tables()
assert RM == 549
_FAST = np.array(FAST, U64)


def Base(st, M):
    assert M <= 1 << 17
    c = st.words(32 + (M + 1) // 2)
    pool = [bisect_right(SLOW, ((int(c[2 * i + 1]) << 64) + int(c[2 * i])) // 2) for i in range(16)]
    x = np.stack([c[32:] & U64(0xFFFFFFFF), c[32:] >> U64(32)], axis=1).reshape(-1)[:M]
    mg = np.searchsorted(_FAST, x >> U64(1), side="right").astype(I64)
    for n, i in enumerate(np.flatnonzero(mg == 96)):
        mg[i] = pool[n] if n < 16 else 0
    return np.where(x & U64(1), -mg, mg)


def Gauss(lad, st, n):
    La = len(lad) + 1
    x = Base(st, n * La).reshape(n, La)
    y = x[:, 0]
    for j, (z1, z2) in enumerate(lad, 1):
        y = z1 * y + z2 * x[:, j]
    bound = 255
    for z1, z2 in lad:
        bound = abs(z1) * bound + abs(z2) * 255
    assert bound < 1 << 62
    return y


def Coset(lad, kb, c, st):
    X = Gauss(lad, st, len(c))
    v = st.words(len(c))
    out = []
    for Xi, vi, ci in zip(X.tolist(), v.tolist(), c):
        top = (ci >> (128 - kb)) - ((ci >> 127) << kb)
        fr = (ci >> (64 - kb)) % (1 << 64)
        out.append((Xi - top - (vi < fr) + (1 << (kb - 1))) >> kb)
    return np.array(out, I64)


def _bits(st, nwords):
    return np.unpackbits(np.frombuffer(st.bytes(8 * nwords), np.uint8), bitorder="little").astype(I64)


def CBD2(st, n):
    b = _bits(st, (n + 15) // 16).reshape(-1, 4)[:n]
    return b[:, 0] + b[:, 1] - b[:, 2] - b[:, 3]


def Bits(st, n):
    return _bits(st, (n + 63) // 64)[:n]


def Shuffle(st, v):
    v = list(v)
    for i, c in enumerate(st.words(len(v)).tolist()):
        j = c * (i + 1) >> 64
        v[i], v[j] = v[j], v[i]
    return v
