"""Released sums of Pingo in floating point, at the roots of X^256 + 1, and the step from a rounded second part to the key."""
import runpy
from pathlib import Path

import numpy as np

from _mldsa65 import K, L, N, Q, TAU, apply, centre, expand_a, forges, intt, pack, power2round, solve

KEYS = runpy.run_path(str(Path(__file__).resolve().parent.parent / "variants" / "_shared_keys.py"))
CELL, TWIST = KEYS["CELL"], np.exp(-1j * np.pi * np.arange(N) / N)
roots = lambda a: np.fft.fft(a * TWIST)[..., :128]  # one root of each conjugate pair
back = lambda v: (np.fft.ifft(np.concatenate([v, v[..., ::-1].conj()], -1)) / TWIST).real
inner = lambda a, b: (a * b.conj()).real.sum(-1) / 128
row_of = lambda kind, n, active: next(r for r in KEYS["ROWS"] if (r[0], r[2], r[4]) == (kind, n, active))


def white(rng, *shape):
    """Polynomials with standard normal coefficients, at the roots."""
    return rng.standard_normal((*shape, 256), dtype=np.float32).view(np.complex64) * np.float32(128**0.5)


def challenges(rng, count):
    """Challenges that pass the filter of Steer, at the roots, and the powers of X."""
    c = np.zeros((2 * count, N))
    np.put_along_axis(c, np.argsort(rng.random(c.shape))[:, :TAU], rng.choice([-1.0, 1.0], (2 * count, TAU)), 1)
    c = roots(c)
    return c[(abs(c)**2).std(1) <= 44.76][:count].astype(np.complex64), roots(np.eye(N)).astype(np.complex64)


def shape(row, rests):
    """At the roots: the rests, kappa and phi in nats, and whether all pass the key check."""
    v, spare, _ = KEYS["widths"](row)
    x = roots(rests)
    gamma = (abs(x)**2 / np.repeat(v, [L, K])[:, None]).sum(-2)
    kappa = np.sqrt(gamma / (1 - spare)) * 1.001
    good = (TAU * (kappa**2).mean(-1) + 44.76 * (kappa**2).std(-1) <= (row[7] / 10**4)**2).all()
    return x, kappa, 1 / kappa**2 / (1 + np.sqrt(1 - gamma / kappa**2)), good


class Public:
    """The public values of a key whose pieces sum to whole."""

    def __init__(self, rng, whole):
        self.key = np.floor(whole + 1e-9).astype(np.int64)
        self.fraction, rho = whole - self.key, rng.bytes(32)
        self.A = expand_a(rho)
        self.t = (apply(self.A, self.key[:L]) + self.key[L:]) % Q
        self.pk = rho + pack(power2round(self.t)[0], 10)

    def breaks(self, rng, guess, deviation, first=None, unknown=None):
        """Rounds a guess of s2, keeps the surest coefficients, and solves t = A s1 + s2 for the unknown coefficients of s1,
        which are added to first. True if a signature on a new message verifies."""
        unknown = np.arange(L * N) if unknown is None else unknown
        first = np.zeros((L, N), dtype=np.int64) if first is None else first
        near = np.rint(guess)
        sure = ((1 - 2 * abs(guess - near)) / np.maximum(deviation, 1e-9)**2).ravel()
        rows = np.argsort(-sure)[:len(unknown) + 8]
        a, j = intt(self.A), np.arange(N)
        line = lambda p: (a[p // N][:, (p % N - j) % N] * np.where(j <= p % N, 1, -1)).ravel()[unknown]
        right = (self.t - near.astype(np.int64) - apply(self.A, first)).ravel()[rows]
        x, agree = solve(np.array([line(p) for p in rows]), right)
        if not agree:
            return False
        s1 = first.ravel().copy()
        s1[unknown] += centre(x)
        return (s1.reshape(L, N) == self.key[:L]).all() and forges(self.pk, s1.reshape(L, N), rng)
