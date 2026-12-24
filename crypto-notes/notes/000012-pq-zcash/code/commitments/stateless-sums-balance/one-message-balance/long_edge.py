#!/usr/bin/env python3
"""The longer edge of D.1 over an ideal inner edge, which hands Rec the sum of the secrets modulo p.

Runs honest edges, and edges in which one to three coefficients of that sum are placed past the wrap."""
from itertools import combinations
from math import ceil, pi, sqrt
import numpy as np
from scheme import SETS, Scheme, d

TWIST = np.exp(1j * pi * np.arange(d) / d)
rng = np.random.default_rng(1)


def gaussian(width, centre):
    """One discrete Gaussian sample for each centre."""
    r = int(13 * width) + 1
    base = np.floor(centre)
    x = np.arange(-r, r + 1)
    cdf = np.cumsum(np.exp(-(x - (centre - base)[..., None]) ** 2 / (2 * width * width)), axis=-1)
    u = rng.random(centre.shape) * cdf[..., -1]
    return (base + (cdf < u[..., None]).sum(axis=-1) - r).astype(np.int64)


class Edge:
    def __init__(self, s):
        self.s, self.rows = s, s.N3 // d
        self.A = rng.integers(0, s.q3, (self.rows, s.k3, d))
        self.fA = np.fft.fft(self.A * TWIST)
        self.digits = np.repeat([s.pw] * s.l2 + [s.p1, s.p2], d).reshape(self.rows, d)

    def times(self, z):
        f = np.einsum('ijd,jd->id', self.fA, np.fft.fft(z * TWIST))
        return np.rint((np.fft.ifft(f) * TWIST.conj()).real).astype(np.int64)

    def column(self, j, i):
        """A times the monomial X^i in position j."""
        return np.roll(self.A[:, j], i, axis=1) * np.where(np.arange(d) < i, -1, 1)

    def send(self, r, z):
        s = self.s
        e = gaussian(2 * sqrt(2) * s.eta1, np.zeros(r.shape))
        return (self.times(z) + e + gaussian(sqrt(2) * s.eta1, s.q3 * r / self.digits)) % s.q3 >> 5

    def recover(self, wi, wj, residues):
        """The digits, the number of coefficients unwrapped, the residual's root mean square, and the least one refused."""
        s = self.s
        Z = (residues + s.p // 2) % s.p - s.p // 2
        y = 32 * (wi + wj) + 31 - self.times(Z)
        steps = [s.p * np.sign(Z[j, i]) * self.column(j, i) for j, i in np.argwhere(abs(Z) >= ceil(s.near * 4 * s.eta1))]
        least = np.inf
        for count in range(4):
            for chosen in combinations(steps, count):
                x = (y + sum(chosen)) % s.q3 * self.digits / s.q3
                rms = sqrt((((x - np.rint(x)) * s.q3 / self.digits) ** 2).mean())
                if rms <= 1.15 * s.s3:
                    return np.rint(x).astype(np.int64) % self.digits, count, rms, least
                least = min(least, rms)
        return None, None, None, least


for name in SETS:
    s = Scheme(name, 16)
    edge = Edge(s)
    for planted, runs in ((0, 400), (1, 20), (2, 20), (3, 20)):
        good, unwrapped, noise, least = 0, 0, [], np.inf
        for _ in range(runs):
            ri, rj = rng.integers(0, edge.digits), rng.integers(0, edge.digits)
            zi, zj = (gaussian(2 * sqrt(2) * s.eta1, np.zeros((s.k3, d))) for _ in range(2))
            for j in range(planted):
                i = rng.integers(d)
                zj[j, i] = rng.choice([-1, 1]) * (s.p // 2 + 2) - zi[j, i]
            out, count, rms, other = edge.recover(edge.send(ri, zi), edge.send(rj, zj), (zi + zj) % s.p)
            if out is not None and (out == (ri + rj) % edge.digits).all():
                good, unwrapped = good + 1, unwrapped + count
                noise.append(rms)
            least = min(least, other)
        print('%s, %d planted: recovered %d of %d, %d coefficients unwrapped; residual %.2f, predicted %.2f, bound %.2f;'
              % (name, planted, good, runs, unwrapped, np.mean(noise), s.s3, 1.15 * s.s3),
              'least residual of a wrong choice %.1f' % least if least < np.inf else 'no wrong choice tried', flush=True)
