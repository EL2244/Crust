"""Parts that the plays on falls, refreshes and late names share: draws from SHAKE256, sharings of vectors, and a judge that signs for OpenSSL's verifier."""
import hashlib
import sys

import numpy as np
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey

import _mldsa65 as stock
from _mldsa65 import Q


def H(*parts, size=64):
    """SHAKE256 on fields that each carry their length."""
    h = hashlib.shake_256()
    for p in parts:
        b = p if isinstance(p, bytes) else p.encode() if isinstance(p, str) else np.asarray(p, dtype="<i8").tobytes()
        h.update(len(b).to_bytes(8, "little") + b)
    return h.digest(size)


def uniform(shape, *parts, p=Q):
    """Uniform values modulo p, by rejection on words of 32 bits that are cut to the length of p."""
    n, mask = int(np.prod(shape)), (1 << p.bit_length()) - 1
    more = 2 * n + 64
    while True:
        v = np.frombuffer(H(*parts, size=4 * more), dtype="<u4").astype(np.int64) & mask
        if (v < p).sum() >= n:
            return v[v < p][:n].reshape(shape)
        more *= 2


def at(poly, x, p=Q):
    """The value at x of a polynomial whose coefficients are the rows of poly, the constant first."""
    out = np.zeros_like(poly[0])
    for c in poly[::-1]:
        out = (out * x + c) % p
    return out


def read(points, x=0, p=Q):
    """The value at x of the polynomial through points, a map from places to vectors."""
    return stock.interpolate(list(points), list(points.values()), x, p)


def signs(pk, s1, message=b"never approved"):
    """Signs a fresh message from s1 and the public key alone. True if OpenSSL's verifier accepts.
    The nonce takes half its range, so that a wider s1 passes the bound on z too, and the hint comes from public values."""
    if s1 is None:
        return False
    s1, rng = stock.centre(np.asarray(s1).reshape(stock.L, stock.N)), np.random.default_rng(0)
    if np.abs(s1).max() > 5000:
        return False
    A, t1, mu = stock.expand_a(pk[:32]), stock.unpack(pk[32:], 10).reshape(stock.K, stock.N), stock.message_hash(pk, message)
    for _ in range(300):
        y = rng.integers(-stock.GAMMA1 + 1, stock.GAMMA1 + 1, s1.shape) // 2
        w1 = stock.high(stock.apply(A, y))
        ct, c = stock.challenge(mu, w1)
        sig = stock.finish(A, t1, w1, ct, c, y + stock.zmul(c, s1))
        if sig:
            try:
                MLDSA65PublicKey.from_public_bytes(pk).verify(sig, message)
                return True
            except InvalidSignature:
                return False
    return False


def the_key(key, s1):
    """The judge: s1 is that of the key, and it signs."""
    return s1 is not None and bool((np.asarray(s1).reshape(-1) % Q == key.s1.reshape(-1) % Q).all()) and signs(key.pk, s1)


def report(kind, text, wins, runs, words="the key"):
    """An event works in each run, and a control in none."""
    print(f"{kind:7} | {text} | {words} in {wins} of {runs}", flush=True)
    if wins != (runs if kind == "event" else 0):
        sys.exit(f"unexpected result: {text}")
