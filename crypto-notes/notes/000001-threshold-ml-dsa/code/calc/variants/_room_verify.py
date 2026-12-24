"""A verifier for every format of _room.py, on bytes: FIPS 204's Verify with another grid, hint, key packing or bound."""
import hashlib
from math import ceil, log2

import numpy as np

import _fips204 as F

Q = F.Q


def decompose(r, f):
    """FIPS 204's Decompose with cells of width alpha."""
    r = r % Q
    r0 = r % f.alpha
    r0 = np.where(r0 > f.alpha // 2, r0 - f.alpha, r0)
    top = r - r0 == Q - 1
    return np.where(top, 0, (r - r0) // f.alpha), np.where(top, r0 - 1, r0)


def high(r, f):
    return r % Q if f.whole else decompose(r, f)[0]


def use_hint(h, v, f):
    """The h-th nearest cell centre, counted from 0. With two values this is FIPS 204's UseHint."""
    if f.whole:
        return (v + h - f.bu) % Q
    r1, r0 = decompose(v, f)
    side = np.where(r0 > 0, 1, -1)
    return (r1 + np.where(h % 2 == 1, side, -side) * ((h + 1) // 2)) % f.m


def make_hint(w1, v, f):
    """The hint that leads from v to w1. A value of L or more says that w1 is out of reach."""
    if f.whole:
        u = F.centre(w1 - v)
        return np.where(np.abs(u) <= f.bu, u + f.bu, f.L)
    r1, r0 = decompose(v, f)
    side = np.where(r0 > 0, 1, -1)
    step = ((w1 - r1) * side) % f.m
    step = np.where(step > f.m // 2, step - f.m, step)
    return np.where(step > 0, 2 * step - 1, -2 * step)


def unpack(b, bits):
    x = np.unpackbits(np.frombuffer(b, dtype=np.uint8), bitorder="little").reshape(-1, bits).astype(np.int64)
    return (x << np.arange(bits)).sum(axis=1)


def split_key(t, d):
    t0 = t % (1 << d)
    t0 = np.where(t0 > (1 << d) // 2, t0 - (1 << d), t0)
    return (t - t0) >> d, t0


def key_bytes(rho, t, f):
    return rho + F.pack(split_key(t, f.d)[0], 23 - f.d)


def message_rep(pk, msg, byte):
    """mu as in FIPS 204 with an empty context. The first byte of M' names the format: the standard uses 0 and 1."""
    return hashlib.shake_256(hashlib.shake_256(pk).digest(64) + bytes([byte, 0]) + msg).digest(64)


def challenge(mu, w1, f):
    return hashlib.shake_256(mu + F.pack(w1, f.w1bits)).digest(48)


zbits = lambda f: ceil(log2(2 * f.bz + 1))
hbits = lambda f: ceil(log2(f.L))


def sig_bytes(ct, z, h, f):
    if f.omega:
        y, n = bytearray(f.omega + F.K), 0
        for i in range(F.K):
            for j in np.nonzero(h[i])[0]:
                y[n] = j
                n += 1
            y[f.omega + i] = n
        tail = bytes(y)
    else:
        tail = F.pack(h, hbits(f))
    return ct + F.pack((1 << zbits(f) - 1) - z, zbits(f)) + tail


def read_list(y, omega):
    """FIPS 204's HintBitUnpack."""
    h, n = np.zeros((F.K, 256), dtype=np.int64), 0
    for i in range(F.K):
        if y[omega + i] < n or y[omega + i] > omega:
            return None
        first = n
        while n < y[omega + i]:
            if n > first and y[n - 1] >= y[n]:
                return None
            h[i, y[n]] = 1
            n += 1
    return h if not any(y[n:omega]) else None


def verify(pk, msg, sig, f, byte):
    if len(pk) != f.key or len(sig) != f.sig:
        return False
    cut = 48 + 160 * zbits(f)
    ct, z = sig[:48], ((1 << zbits(f) - 1) - unpack(sig[48:cut], zbits(f))).reshape(F.L, 256)
    h = read_list(sig[cut:], f.omega) if f.omega else unpack(sig[cut:], hbits(f)).reshape(F.K, 256)
    if h is None or h.max() >= f.L or np.abs(z).max() > f.bz:
        return False
    t1 = unpack(pk[32:], 23 - f.d).reshape(F.K, 256)
    c = F.ntt(F.sample_in_ball(ct))
    v = F.intt((F.mat(F.expand_a(pk[:32]), F.ntt(z)) - c * F.ntt(t1 << f.d)) % Q)
    return challenge(message_rep(pk, msg, byte), use_hint(h, v, f), f) == ct
