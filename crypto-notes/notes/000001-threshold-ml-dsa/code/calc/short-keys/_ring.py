"""Arithmetic in Z[X]/(X^256 + 1) on floats, challenges, the ledger's charge and Steer, for simulations."""
import numpy as np

from _rows import P65, Q

TWIST = np.exp(1j * np.pi * np.arange(256) / 256)
ROOTS = np.exp(1j * np.pi * (2 * np.arange(256) + 1) / 256)
COS = np.round(2**16 * np.cos(np.pi * np.arange(512) / 256))
_K = np.arange(256)[:, None] * (2 * np.arange(128) + 1)[None]
RE, IM = COS[_K % 512], COS[(_K + 384) % 512]


def values(x):
    """The values at the roots of X^256 + 1."""
    return np.fft.ifft(x * TWIST, axis=-1) * 256


def coefficients(v):
    return (np.fft.fft(v, axis=-1) / 256 * np.conj(TWIST)).real


def challenges(rng, n, tau=49):
    c = np.zeros((n, 256))
    places = np.argsort(rng.random((n, 256)), axis=1)[:, :tau]
    np.put_along_axis(c, places, rng.choice([-1.0, 1.0], (n, tau)), axis=1)
    return c


def charge(c, slack=25):
    """The ledger's upper bound on |c(zeta_j)|^2 at the 128 roots, for a slack of tau/2 or more."""
    return ((np.abs(c @ RE) + slack) ** 2 + (np.abs(c @ IM) + slack) ** 2) / 2**32


def low_bits(w, g):
    r = w % (2 * g)
    r = np.where(r > g, r - 2 * g, r)
    return np.where(w - r == Q - 1, r - 1, r)


def steered(rng, n, radius, offsets=16, p=P65):
    """Low bits of n uniform commitments, each moved by the offset X^kappa A_1 of least score."""
    out = np.empty((n, p.k, 256), np.int32)
    for i in range(n):
        if i % 200 == 0:
            a = rng.integers(0, Q, (p.k, 256))
            shift = np.array([np.concatenate([-a[:, 256 - k:], a[:, : 256 - k]], axis=1) for k in range(offsets)])
        low = low_bits((rng.integers(0, Q, (p.k, 256))[None] + shift) % Q, p.gamma2)
        score = (np.maximum(0, radius - p.gamma2 + np.abs(low)).astype(float) ** 2).sum((1, 2))
        out[i] = low[np.argmin(score)]
    return out


def fails(low, gap, p=P65):
    """More than omega hints, or a gap that no hint repairs."""
    v = low - gap
    return (((v > p.gamma2) | (v <= -p.gamma2)).sum((1, 2)) > p.omega) | (np.abs(gap).max((1, 2)) > p.gamma2)
