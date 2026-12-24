"""The rejection test of specs/moulin-signing.md in the clear, at the small set, and the step from most values of s2 to a forgery."""
import math

import numpy as np
from scipy.special import ndtri

import _moulin_unaided_plays as K
from _moulin_unaided_plays import P, q, WHOLE

sg, fips, ps = WHOLE.signing, WHOLE.fips204, WHOLE.params.SMALL
VAR = 472_433_829_120
UNIT, CELL, G = 6 * VAR, 2**37, np.array([5] * 5 + [20] * 6)[:, None]
TWIST = np.exp(1j * np.pi * np.arange(256) / 256)
wave = lambda x: np.fft.fft(x * TWIST)
back = lambda x: (np.fft.ifft(x) / TWIST).real
even = lambda m: 0.5 / -ndtri(math.log(2) / (2 * m))       # the deviation at which all m values round well in half of the cases


def accepts(rng, theta, shift=0):
    """The test on v = 6 sigma_x^2 theta + E + r + shift, with E and r as in sections 5.1 and 5.2. shift None stands for a uniform value."""
    n = len(theta)
    U = rng.integers(0, 2**46, (12, n))
    E = sum((U[min(i, 11)] < ps.th[i]) * 2**min(31 + i, 42) for i in range(13)) + rng.integers(0, 2**31, (4, n)).sum(axis=0)
    r = rng.integers(0, P, n)
    v, lo = (np.rint(UNIT * theta).astype(np.int64) + E + r + (rng.integers(0, P, n) if shift is None else shift)) % P, r // CELL * CELL
    up, dn = (v - lo) % P, (v - np.minimum(lo + CELL, P) + 1) % P
    out = (ps.W_lo <= dn) & (dn <= up) & (up < ps.W_hi)
    assert sg.Admitted(ps, int(v[0]))[r[0] // CELL] == out[0]
    return out


def challenge(rng):
    """A challenge that passes the filter."""
    while True:
        c = fips.SampleInBall(rng.bytes(48))
        if (sg.autocorr(c)[1:] ** 2).sum() <= 1250:
            return c


def forges(key, fit):
    """fit estimates s2. The 1,284 values that lie nearest to integers give s1 from t = A s1 + s2, and the four spare rows test them. True if this s1 signs for the stock verifier."""
    guess, gap = np.clip(np.rint(fit), -4, 4).astype(np.int64), np.arange(256)[:, None] - np.arange(256)
    best, a = np.argsort((np.abs(fit - guess) - 0.5 * (np.abs(fit) > 4)).ravel())[:1284], K.stock.intt(key.A)
    rows = np.block([[np.where(gap >= 0, 1, -1) * a[i, j][gap % 256] for j in range(5)] for i in range(6)]) % q
    s1, agree = K.stock.solve(rows[best], (key.t - guess).ravel()[best])
    return bool(agree) and K.judge_key(key.pk, s1)
