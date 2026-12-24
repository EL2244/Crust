"""Shared parts of the toys on the stored value: streams, the field of q^11 elements, five rows inverted, staged openings."""
import hashlib
import numpy as np
from _fips204 import *
from _ntt_layers import intt, ntt

G = 2 * G2
enc = lambda a: b"".join(len(x).to_bytes(4, "little") + x for x in (y if isinstance(y, bytes) else y.tobytes() if isinstance(y, np.ndarray) else str(y).encode() for y in a))
hashed = lambda *a, n=64: hashlib.shake_256(enc(a)).digest(n)
stream = lambda *a: np.random.default_rng(list(hashed(*a, n=32)))
mod_q = lambda shape, *a: stream(*a).integers(0, Q, shape)
mul = lambda c, v: intt(ntt(c) * ntt(v) % Q)


def fold(m):
    """An array of products, last two axes 11 by 11, as elements of F_q[X]/(X^11 - 2)."""
    out = np.zeros(m.shape[:-1], dtype=np.int64)
    for i in range(11):
        out[..., i:] += m[..., i, :11 - i]
        out[..., :i] += 2 * m[..., i, 11 - i:]
    return out % Q


inner = lambda k, x: fold(k.T @ x % Q)
slotwise = lambda k, v: fold(k[:, :, None] * v[:, None, :] % Q)
packed = lambda a, b: np.concatenate([ntt(a), ntt(b)]).T


def inverse(a):
    r, e, b = np.ones_like(a), Q - 2, a % Q
    while e:
        r, b, e = (r * b % Q if e & 1 else r), b * b % Q, e >> 1
    return r


def five_rows(A):
    """The inverse of the first five rows of A at each NTT slot."""
    m = np.concatenate([A[:5], np.eye(5, dtype=np.int64)[:, :, None] + 0 * A[:5]], axis=1)
    for i in range(5):
        assert m[i, i].all(), "a pivot is zero: take other rows"
        m[i] = m[i] * inverse(m[i, i]) % Q
        for j in range(5):
            if j != i:
                m[j] = (m[j] - m[j, i] * m[i]) % Q
    return m[:, 5:]


def solve(inv, b):
    bh = ntt(b)
    return intt(np.stack([(inv[r] * bh % Q).sum(0) % Q for r in range(5)]))


class Key:
    def __init__(k, rng):
        k.rho = rng.bytes(32); k.A = expand_a(k.rho); k.s1, k.s2 = rng.integers(-4, 5, (5, 256)), rng.integers(-4, 5, (6, 256))
        k.t = (k.mul(k.s1) + k.s2) % Q; k.t1, k.t0 = power2round(k.t); k.pk = pk_encode(k.rho, k.t1); k.inv = five_rows(k.A)
    def mul(k, v): return intt(mat(k.A, ntt(v)))
    def stock(k, y, w1, c, z, h):
        """Is the release the pass of FIPS 204's loop on the nonce y?"""
        y = centre(y); r0 = centre((k.mul(y) - mul(c, k.s2) - G * w1) % Q)
        return bool((high_bits(k.mul(y)) == w1).all() and (z == y + centre(mul(c, k.s1))).all() and np.abs(z).max() < G1 - BETA
                    and np.abs(r0).max() < G2 - BETA and h.sum() <= OMEGA and y.min() > -G1 and y.max() <= G1)


def staged(ask, T, public, lo, hi, stages, k):
    """The coordinator's guide. ask(b) gives the top b bits of each share. Values in [lo, hi) pass, and lo and hi may be arrays.
    Returns whether to go on, and the bits that one signer has sent for each coefficient."""
    live = np.ones(public.shape, bool); have = np.zeros(public.shape, dtype=np.int64)
    mid, half = (hi + Q + lo) / 2 % Q, (Q + lo - hi) / 2
    for i, b in enumerate(stages):
        have[live] = b
        est = (public + sum((s << (23 - b)) + (1 << (22 - b)) for s in ask(b))) % Q
        d = np.abs((est - mid + Q / 2) % Q - Q / 2); m = 0 if i == len(stages) - 1 else k * (T / 12) ** 0.5 * 2 ** (23 - b)
        if (live & (d <= half - m)).any():
            return False, have, i + 1
        live &= d <= half + m
    return True, have, len(stages)
