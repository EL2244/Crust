"""Shares, and the key check that bounds the length of c times a share over challenges c."""
from itertools import combinations
from math import comb, isqrt, lcm

import numpy as np

CUT = [738, 681, 645, 619, 597, 580, 564, 551, 539, 528, 518, 508, 500, 491, 484, 476,
       469, 463, 457, 451, 445, 439, 434, 429, 424, 419, 414, 409, 405, 401, 396, 392,
       388, 384, 380, 377, 373, 369, 366, 362, 359, 356, 352, 349, 346, 343, 340, 337,
       334, 331, 328, 325, 322, 320, 317, 314, 312, 309, 306]
# The second test asks e0 |Xi - Xi_0|^2 < (cap - tau Xi_0)^2.
E0_CAP = {44: (56277, 4), 65: (112896, 4), 87: (208860, 5)}
THETA = np.pi * (2 * np.arange(128) + 1) / 256
COS = np.cos(np.outer(np.arange(1, 128), THETA))  # coefficient j at root m
TWIST = np.exp(1j * np.pi * np.arange(256) / 256)


def denominator(t, n, signers=None):
    """D: every count of a piece's holders in a signer set divides it."""
    s = signers or t
    return lcm(*range(s - t + 1, min(s, n - t + 1) + 1))


def weights(t, n, signers=None):
    """One line for each share (party i in signer set S), one column for each piece, times D.

    Signer sets have T parties, or signers parties where a variant lets more than T sign.
    """
    pieces, d = list(combinations(range(n), t - 1)), denominator(t, n, signers)
    return np.array([[0 if i in c else d // len(set(s) - set(c)) for c in pieces]
                     for s in combinations(range(n), signers or t) for i in s])


def energy(t, n, signers=None):
    """The sum of squared weights of one share, times D^2."""
    return int(np.sum(weights(t, n, signers)[0] ** 2))


def draw(ps, dist, count, rng):
    """count pieces. dist is None for FIPS 204's uniform distribution, else the two variances of a Gaussian."""
    if dist is None:
        return rng.integers(-ps.eta, ps.eta + 1, (count, ps.l + ps.k, 256))
    x = np.arange(-120, 121)
    parts = [rng.choice(x, (count, m, 256), p=np.exp(-x**2 / (2 * v)) / np.exp(-x**2 / (2 * v)).sum())
             for m, v in ((ps.l, dist[0]), (ps.k, dist[1]))]
    return np.concatenate(parts, axis=1)


def variances(ps, dist):
    if dist is None:
        return (ps.eta * (ps.eta + 1) / 3,) * 2
    x = np.arange(-120, 121)
    return tuple(float(np.sum(x**2 * np.exp(-x**2 / (2 * v))) / np.sum(np.exp(-x**2 / (2 * v)))) for v in dist)


def nominal(ps, dist, t, n, ratio=32, signers=None):
    """tau times the mean of |s1|^2 + ratio |s2|^2 over shares, times D^2."""
    v1, v2 = variances(ps, dist)
    return ps.tau * energy(t, n, signers) * (ps.n1 * v1 + ratio * ps.n2 * v2)


def spectra(ps, pieces, w, ratio=32):
    """The Gram polynomial of each share at the 128 pairs of roots."""
    f = np.fft.ifft(pieces * TWIST, axis=2)[:, :, :128] * 256
    s = np.tensordot(w, f, axes=1)
    p = s.real**2 + s.imag**2
    return p[:, :ps.l].sum(axis=1) + ratio * p[:, ps.l:].sum(axis=1)


def statistic(ps, xi, nu):
    """tau nu Xi_0 + Omega for each line of spectra xi (already divided by nom), or infinity at a refusal."""
    xi0 = xi.mean(axis=1)
    f = nu * (xi - xi0[:, None])
    e0, cap = E0_CAP[ps.name]
    ok = (e0 * (f**2).mean(axis=1) / nu**2 < (cap - ps.tau * xi0) ** 2) & (ps.tau * xi0 < cap)
    out = ps.tau * nu * xi0
    for k in range(ps.tau, 1, -1):
        a = abs(f @ COS.T) / 128
        sq = (f**2).mean(axis=1)
        cut = 2 * np.sqrt(sq / 255) * CUT[k - 2] / 256
        u = (k - 1) * cut + 2 * np.maximum(2 * a - cut[:, None], 0).sum(axis=1)
        ok &= (a.max(axis=1) <= 1 / 8) & (u <= 8)
        u = np.clip(u, 1e-9, 8)
        r = np.where(ok, 4 * (np.cosh(u) - 1) / (u**2 * (257 - k)), 0)
        out = out + (k - 1) * r * sq
        f = f + r[:, None] * (f**2 - sq[:, None])
    return np.where(ok, out, np.inf)


def key_statistics(ps, dist, t, n, nom, nus, keys, seed, ratio=32, signers=None):
    """For each nu, the statistic of every share of fresh keys, as an array (keys, shares)."""
    rng, w = np.random.default_rng(seed), weights(t, n, signers)
    out, batch = {nu: [] for nu in nus}, max(1, 1024 // len(w))
    for start in range(0, keys, batch):
        m = min(batch, keys - start)
        xi = np.concatenate([spectra(ps, draw(ps, dist, comb(n, t - 1), rng), w, ratio) for _ in range(m)]) / nom
        for nu in nus:
            out[nu].append(statistic(ps, xi, nu).reshape(m, -1))
    return {nu: np.concatenate(x) for nu, x in out.items()}


# The specification's check in exact integers, without line 1 or the term off (ratio 32, block 2 scaled by 4).

def negacyclic(f, g):
    full = np.convolve(np.array(f, dtype=object), np.array(g, dtype=object))
    return [full[j] - (full[j + 256] if j < 255 else 0) for j in range(256)]


def psi(u):
    x, p = (u * u >> 30) + 1, 2**31
    for j in range(24, 0, -1):
        p = 2**30 + (((x * p >> 30) + 1) * (2**40 // ((2 * j + 1) * (2 * j + 2)) + 1) >> 40) + 1
    return p


def exact_statistic(ps, share, nom, nu):
    """nu mean + bound in units of 2^-30 for the scaled share (D s1, 4 D s2), or None at a refusal."""
    gram = [0] * 256
    for l, p in enumerate(share.reshape(-1, 256).tolist()):
        conj = p[:1] + [-x for x in p[:0:-1]]
        gram = [g + (1 + (l >= ps.l)) * x for g, x in zip(gram, negacyclic(conj, p))]
    un = [g * (2**88 // nom) >> 48 for g in gram[:128]]
    mean, a, bound = (ps.tau * un[0] >> 10) + 1, [nu * x >> 10 for x in un[1:]], 0
    e0, cap = E0_CAP[ps.name]
    if not 2 * e0 * sum(x * x for x in un[1:]) >> 20 < (cap * 2**30 - mean) ** 2:
        return None
    for k in range(ps.tau, 1, -1):
        if any(abs(x) > 2**27 for x in a):
            return None
        f = [0] + a + [0] + [-x for x in a[::-1]]
        sq = negacyclic(f, f)[:128]
        cut = 2 * isqrt(sq[0] // 255) * CUT[k - 2] >> 8
        u = (k - 1) * cut + 2 * sum(max(2 * abs(x) - cut, 0) for x in a)
        if u > 2**33:
            return None
        sc = (2 * psi(u) * (2**40 // (257 - k) + 1) >> 40) + 1
        bound += (k - 1) * ((sc * sq[0] >> 60) + 1)
        a = [x + (sc * y >> 60) for x, y in zip(a, sq[1:])]
    return nu * mean + bound
