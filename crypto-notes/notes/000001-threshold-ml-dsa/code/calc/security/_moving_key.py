"""Parts that the plays on keys for changing committees and on outside makers of commitments share.

FIPS 204's formats and the steering come from ../rime, and the verifier is that of the cryptography package. Vectors are
flat arrays of 256 coefficients for each polynomial. Nothing here is constant-time.
"""
import hashlib
import importlib
import sys
from pathlib import Path

import cryptography  # noqa: F401 (the modules of ../rime need these three)
import numba  # noqa: F401
import numpy as np
import scipy  # noqa: F401

import _mldsa65 as ring
from _mldsa65 import Q, lagrange, report  # noqa: F401

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "rime"))
ml, steering = importlib.import_module("_mldsa"), importlib.import_module("_steer")
steering.FILTER.update({65: 10**9, 87: 10**9})  # No challenge is filtered here.
centred, times, turn = ml.centred, ml.times, steering.turn


def H(*parts, size=32):
    h = hashlib.shake_256()
    for p in parts:
        p = p if isinstance(p, bytes) else p.tobytes() if isinstance(p, np.ndarray) else repr(p).encode()
        h.update(len(p).to_bytes(8, "little") + p)
    return h.digest(size)


def stream(*parts): return np.random.default_rng(list(H(*parts)))
def gauss(rng, width, count): return np.rint(rng.normal(0, width, count)).astype(np.int64)


def divide(a, d, p=Q):
    """a / d in R_q, centred, for a small a that is given modulo p. None if d is no unit."""
    a = ring.centre(a, p)
    got = ring.divide(a.reshape(-1, 256), d)
    return None if got is None else got.ravel()


class Public:
    """A public key in one of FIPS 204's formats. The low part t0 is public too, as in the proofs."""

    def __init__(self, level, rho, s1, s2):
        self.ps, self.A = ml.SETS[level], ml.expand_a(ml.SETS[level], rho)
        self.t = (self.image(s1) + s2) % Q
        self.t1, self.t0 = ml.power2round(self.t)
        self.pk = ml.pk_encode(rho, self.t1)
        self.tr = hashlib.shake_256(self.pk).digest(64)

    def image(self, y): return ml.mat_vec(self.A, y % Q, ml.ZETAS)
    def mu(self, message): return hashlib.shake_256(self.tr + b"\0\0" + message).digest(64)
    def high(self, w): return ml.decompose(self.ps, w % Q)[0]

    def challenge(self, mu, w1):
        ct = hashlib.shake_256(mu + ml.w1_encode(self.ps, w1)).digest(self.ps.ctilde)
        return ct, ml.sample_in_ball(self.ps, ct)

    def steer(self, mu, w, hidden):
        """The offset, the high bits, the hash and the challenge. The score reads the width of the hidden noise."""
        return steering.steer(steering.Key(self.ps, self.A, self.t0, hidden, 8, 0), mu, w % Q)

    def signs(self, message, w1, ct, c, z):
        """Makes the hint from public values. True if the stock verifier accepts."""
        sig = steering.combine(self.ps, self.A, self.t1, w1, ct, c, z)
        return sig is not None and ml.stock_verify(self.ps, self.pk, b"", message, sig)

    def fits(self, s1):
        """The test that anyone can run on a guess of s1: A s1 lies near t1 2^13."""
        return s1 is not None and abs(centred(self.image(s1) - (self.t1 << 13))).max() < 1 << 14

    def forges(self, s1, rng, message=b"never approved"):
        """Signs a message from s1 and the public key alone. True if the stock verifier accepts."""
        if s1 is None or abs(s1).max() > 5000:
            return False
        for _ in range(100):
            y = rng.integers(-self.ps.gamma1 // 2, self.ps.gamma1 // 2, self.ps.n1)
            w1 = self.high(self.image(y))
            ct, c = self.challenge(self.mu(message), w1)
            if self.signs(message, w1, ct, c, y + times(c, s1)):
                return True
        return False


def share(secret, degree, points, rng, p=Q):
    """Shamir shares of a vector modulo p, by point."""
    above = rng.integers(0, p, (degree, len(secret)))
    out = {}
    for x in points:
        acc = np.zeros(len(secret), np.int64)
        for a in above:
            acc = (acc + a) * x % p
        out[x] = (acc + secret) % p
    return out


def at(points, x, p=Q):
    """The value at x of the polynomial of least degree through all given points."""
    return sum(w * y % p for w, y in zip(lagrange(list(points), x, p), points.values())) % p


def first(points, count): return dict(sorted(points.items())[:count])


class Sealing:
    """Ideal public-key encryption. A box opens for the holder of the secret key, or for anyone once the scheme is broken."""

    def __init__(self): self._kept, self.broken = [], False
    def public(self, sk): return H("ek", sk)

    def seal(self, ek, value):
        self._kept.append((ek, value))
        return len(self._kept) - 1

    def open(self, sk, box):
        ek, value = self._kept[box]
        return value if self.broken or (sk is not None and ek == self.public(sk)) else None
