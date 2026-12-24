"""Steering and combining, and the chance that an accepted attempt gives a signature."""
import hashlib
from math import isqrt

import numpy as np
from numba import njit
from scipy.special import ndtr

from _mldsa import Q, ZETAS, centred, columns, decompose, mat_vec, sample_in_ball, sig_encode, times, use_hint, w1_encode

FILTER = {44: 1250, 65: 2048, 87: 3042}  # bound on the squares of coefficients 1 to 127 of c c*


def phase(ps, x):
    """A value's place among the buckets, in units of 1/4096 of a bucket."""
    return (x * (ps.buckets << 12) + Q // 2) // Q % (ps.buckets << 12)


def turn(x, e):
    """Each polynomial of x times X^e."""
    y = x.reshape(-1, 256)
    return np.concatenate([y, -y], axis=1)[:, (np.arange(256) - e) % 512].ravel()


@njit(cache=False)
def least_score(ca, cb, r1, turns):
    best, at = np.int64(1) << 62, 0
    k = cb.shape[0]
    for hi in range(ca.shape[0]):
        for e in range(turns):
            s = np.int32(0)
            for p in range(k):
                a, b = ca[hi, p], cb[p, 512 - e:768 - e]
                for j in range(256):
                    d = np.int32(r1) - abs(((a[j] + b[j]) & 255) - 128)
                    s += d * d * (d > 0)
            if s < best:
                best, at = s, 512 * hi + e
    return at


class Key:
    """The public values that steering reads: the matrix and the low part of the public vector."""

    def __init__(self, ps, ahat, t0, hidden, outer=8, flips=3):
        self.ps, self.ahat, self.t0, self.hidden, self.outer, self.flips = ps, ahat, t0, hidden, outer, flips
        self.a = columns(ahat)
        self.ph = [phase(ps, x) for x in self.a]
        a0 = self.ph[0].reshape(-1, 256)
        self.cb = (((np.concatenate([a0, -a0, a0], axis=1) + 8) >> 4) % 256).astype(np.int32)
        self.r1 = (isqrt(hidden**2 + ps.tau * 2**26 // 12) * 24 // 10 * (ps.buckets << 8) + Q // 2) // Q
        self.r2 = hidden * 24 // 10 * (ps.buckets << 15) // Q
        self.t0s = (t0 * (ps.buckets << 15) + Q // 2) // Q


def excess(r, x): return np.maximum(r - abs(x), 0)


def admissible(ps, c):
    conj = np.concatenate([c[:1], -c[:0:-1]])
    return int(np.sum(times(c, conj)[1:128] ** 2)) <= FILTER[ps.name]


def steer(key, mu, w):
    """The offset, the high bits and the challenge of an attempt, or None."""
    ps, pw = key.ps, phase(key.ps, w)
    ca = np.stack([(((pw + turn(key.ph[1], e) + 8) >> 4) % 256).reshape(-1, 256) for e in range(key.outer)])
    at = least_score(ca.astype(np.int32), key.cb, key.r1, 512)
    v = (pw + turn(key.ph[1], at // 512) + turn(key.ph[0], at % 512) + 2048) % (ps.buckets << 12)
    off, best = 8 * (v % 4096 - 2048), None
    near = np.argsort(-abs(off), kind="stable")[:key.flips]
    for choice in range(2**key.flips):
        s = np.zeros(ps.n2, np.int64)
        for e in range(key.flips):
            s[near[e]] = (choice >> e & 1) * (1 if off[near[e]] >= 0 else -1)
        w1 = ((v >> 12) + s) % ps.buckets
        ctilde = hashlib.shake_256(mu + w1_encode(ps, w1)).digest(ps.ctilde)
        c = sample_in_ball(ps, ctilde)
        x = (off - 32768 * s + times(c, key.t0s) + 32768) % 2**16 - 32768
        d = 16384 - abs(x)
        cost = (excess(key.r2, d) >> 2) ** 2
        score = int(np.sum(np.where(d >= 0, cost, 2 * (key.r2 >> 2) ** 2 - cost)))
        if admissible(ps, c) and (best is None or score < best[0]):
            best = (score, w1, ctilde, c)
    if best is None:
        return None
    shift = np.zeros(ps.n1, np.int64)
    unit = np.zeros(256, np.int64)
    unit[0] = 1
    shift[:256], shift[256:512] = turn(unit, at % 512), turn(unit, at // 512)
    return shift, best[1], best[2], best[3]


def combine(ps, ahat, t1, w1, ctilde, c, z):
    z = centred(z)
    r = (mat_vec(ahat, z, ZETAS) - times(c, t1 << 13)) % Q
    h = decompose(ps, r)[0] != w1
    if abs(z).max() < ps.gamma1 - ps.beta and (use_hint(ps, h, r) == w1).all() and h.sum() <= ps.omega:
        return sig_encode(ps, ctilde, z, h)


@njit(cache=False)
def at_most(p, omega):
    """The chance that independent events of chances p number at most omega."""
    f = np.zeros(omega + 1)
    f[0] = 1.0
    for x in p:
        if x > 1e-12:
            for j in range(omega, 0, -1):
                f[j] = f[j] * (1 - x) + f[j - 1] * x
            f[0] *= 1 - x
    return f.sum()


def hint_rate(ps, hidden, attempts, seed, outer=8, flips=3):
    """The mean chance that the hints fit, for hidden noise of this standard deviation.

    Each steered attempt gives its chance over the hidden noise exactly, so few attempts serve.
    Attempts with no admissible challenge count as failures.
    """
    rng, out = np.random.default_rng(seed), []
    for n in range(attempts):
        if n % 16 == 0:
            ahat = rng.integers(0, Q, (ps.k, ps.l, 256))
            key = Key(ps, ahat, rng.integers(-4095, 4097, ps.n2), hidden, outer, flips)
        w = rng.integers(0, Q, ps.n2)
        pick = steer(key, rng.bytes(64), w)
        if pick is None:
            out.append(0.0)
            continue
        shift, w1, _, c = pick
        u = centred(w + mat_vec(ahat, shift, ZETAS) + times(c, key.t0) - 2 * ps.gamma2 * w1).astype(float)
        g = ps.gamma2
        p = ndtr((u - g) / hidden) + ndtr((-g - u) / hidden)
        far = ndtr((u - 2 * g) / hidden) + ndtr((-2 * g - u) / hidden)
        out.append(at_most(p, ps.omega) * np.prod(1 - far))
    return np.array(out)


def z_rate(ps, sigma):
    """The chance that a centred Gaussian z of this standard deviation fits the verifier's bound."""
    return (1 - 2 * ndtr(-(ps.gamma1 - ps.beta) / sigma)) ** ps.n1
