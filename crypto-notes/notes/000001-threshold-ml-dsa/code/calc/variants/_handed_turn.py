"""The rotation of ideas/test-hidden/handed-nonces.md: Glaze's vectors, and its second program at 64 bits after the point, rounded at 43.

slow() is the program on Python integers. turn() returns the same integers from 64-bit words.
"""
from math import isqrt

import numpy as np
from numba import int64, njit, uint64

from _shared_fixed import obj, pair, quot

LN2, TURN_, LOW = 195103586505167, 1768559438007110, np.uint64(2**32 - 1)


@njit
def wide(a, b):
    """The product of two unsigned words as (high, low)."""
    a0, a1, b0, b1 = a & LOW, a >> uint64(32), b & LOW, b >> uint64(32)
    x, y, z = a0 * b0, a1 * b0, a0 * b1
    mid = (x >> uint64(32)) + (y & LOW) + (z & LOW)
    return a1 * b1 + (y >> uint64(32)) + (z >> uint64(32)) + (mid >> uint64(32)), (mid << uint64(32)) | (x & LOW)


@njit
def add(h, l, h2, l2):
    s = l + l2
    return h + h2 + uint64(s < l), s


@njit
def neg(h, l): return add(~h, ~l, uint64(0), uint64(1))


@njit
def m48(a, b):
    h, l = wide(uint64(abs(a)), uint64(abs(b)))
    if (a < 0) != (b < 0):
        h, l = neg(h, l)
    h, l = add(h, l, uint64(0), uint64(2**47))
    return int64((h << uint64(16)) | (l >> uint64(48)))


@njit
def cut(a, k): return a // k if a >= 0 else -(-a // k)


@njit
def normals(words):
    """Glaze's normal values at 28 bits, from pairs of words."""
    out, n = np.empty(len(words), np.int64), 0
    for p in range(0, len(words) - 1, 2):
        x, v = words[p], int64(words[p + 1] >> uint64(16))
        if x < uint64(2**28):
            continue
        e, m = 64, int64(2**48)
        if x != ~uint64(0):
            y, e = x + uint64(1), 63
            while not y >> uint64(e):
                e -= 1
            m = int64(y >> uint64(e - 48)) if e >= 48 else int64(y << uint64(48 - e))
        t, rem, den = int64(0), m - 2**48, m + 2**48
        for _ in range(4):
            rem <<= 12
            t, rem = (t << 12) + rem // den, rem % den
        s, u, t2 = int64(0), t, m48(t, t)
        for i in range(16):
            s, u = s + u // (2 * i + 1), m48(u, t2)
        y2 = -2 * (2 * s + (e - 64) * LN2)
        r, h, l = int64(np.sqrt(float(y2)) * 2.0**24) + 4, uint64(y2) >> uint64(16), uint64(y2) << uint64(48)
        while True:
            a, b = wide(uint64(r), uint64(r))
            if a < h or (a == h and b <= l):
                break
            r -= 1
        o = v >> 45
        w = v - (o << 45)
        a0 = m48(2**45 - w if o % 2 else w, TURN_)
        c, s, tc, ts, a2 = int64(2**48), a0, int64(2**48), a0, m48(a0, a0)
        for j in range(1, 9):
            tc, ts = cut(-m48(tc, a2), (2 * j - 1) * 2 * j), cut(-m48(ts, a2), 2 * j * (2 * j + 1))
            c, s = c + tc, s + ts
        if o % 2:
            c, s = s, c
        for _ in range(o // 2):
            c, s = -s, c
        out[n], out[n + 1], n = (m48(r, c) + 2**19) >> 20, (m48(r, s) + 2**19) >> 20, n + 2
    return out[:n]


def vectors(x):
    """The vectors v_t of lengths 256 to 1, their squared norms, their signs, and whether the rotation is void."""
    v, norms, signs, at, total = np.zeros((256, 256), np.int64), [], [], 0, 0
    for t, m in enumerate(range(256, 0, -1)):
        while True:
            y, at = x[at:at + m], at + m + m % 2
            hi, lo = y >> 16, y & 65535
            n = (int(hi @ hi) << 32) + (int(hi @ lo) << 17) + int(lo @ lo)
            if 4 * n >= m << 56:
                break
        assert at <= len(x)
        s, root = 1 if y[0] >= 0 else -1, (isqrt(4 * n) + 1) // 2
        v[t, :m], total = y, total + n
        v[t, 0] += s * root
        norms.append(n + 2 * root * abs(int(y[0])) + root * root)
        signs.append(s)
    return v, norms, signs, total >= 37600 << 56


@njit
def reflect(v, nh, nl, signs):
    """Columns of the identity under the reflections. An entry is big * 2^22 + small."""
    big, small, mask = np.zeros((256, 256), np.int64), np.zeros((256, 256), np.int64), 2**22 - 1
    for t in range(256):
        big[t, t] = -signs[t] * 2**42
    for t in range(255, -1, -1):
        m, size = 256 - t, float(nh[t]) * 2.0**64 + float(nl[t])
        for c in range(t, 256):
            s2, s1, s0 = int64(0), int64(0), int64(0)
            for i in range(m):
                b = big[c, t + i]
                s2, s1, s0 = s2 + (b >> 22) * v[t, i], s1 + (b & mask) * v[t, i], s0 + small[c, t + i] * v[t, i]
            h, l = add(uint64(s2 << 1), uint64(0), uint64(s1 >> 21), uint64(s1) << uint64(43))
            h, l = add(h, l, uint64(s0 >> 43), uint64(s0) << uint64(21))
            minus = int64(h) < 0
            if minus:
                h, l = neg(h, l)
            q = int64(0)
            for _ in range(2):      # two guesses from doubles, each a little low, and then exact steps
                g = max(int64((float(h) * 2.0**64 + float(l)) / size * (1 - 2.0**-50)) - 1, 0)
                a, b2 = wide(uint64(g), nl[t])
                a, b2 = neg(a + uint64(g) * nh[t], b2)
                h, l = add(h, l, a, b2)
                q += g
            while h > nh[t] or (h == nh[t] and l >= nl[t]):
                a, b2 = neg(nh[t], nl[t])
                h, l = add(h, l, a, b2)
                q += 1
            q = -q if minus else q
            q1, q0 = q >> 26, q & (2**26 - 1)
            for i in range(m):
                x = v[t, i] * q1
                y = small[c, t + i] - ((x & 65535) << 6) - ((v[t, i] * q0 + 2**19) >> 20)
                small[c, t + i], big[c, t + i] = y & mask, big[c, t + i] - (x >> 16) + (y >> 22)
    return (2 * big + ((small + 2**20) >> 21)).T


def turn(words):
    """The integer matrix at 43 bits from a string of words, of which the first two are not read; None if the rotation is void."""
    v, norms, signs, void = vectors(normals(words[2:]))
    return None if void else reflect(v, np.array([n >> 64 for n in norms], np.uint64), np.array([n & 2**64 - 1 for n in norms], np.uint64), np.array(signs))


def slow(words, point=64):
    """The same program on Python integers, before its last rounding, with 'point' bits after the point."""
    class Words:
        it = iter(map(int, words[2:]))
        def getrandbits(self, n): return next(self.it)
    rng, vs, cols = Words(), [], np.zeros((256, 256), dtype=object)
    for t, m in enumerate(range(256, 0, -1)):
        while True:
            x = [g + 2**19 >> 20 for _ in range((m + 1) // 2) for g in pair(rng)][:m]
            n = sum(y * y for y in x)
            if 4 * n >= m << 56:
                break
        s = 1 if x[0] >= 0 else -1
        x[0] += s * ((isqrt(4 * n) + 1) // 2)
        vs.append(obj(x))
        cols[t, t] = -s << point
    for t in range(255, -1, -1):
        a = obj(quot(d << 21, vs[t] @ vs[t]) for d in vs[t] @ cols[t:, t:])
        cols[t:, t:] -= np.outer(vs[t], a) + 2**19 >> 20
    return cols
