"""The keys of proofs/pingo-keys.md: rows, families, the weights of rests, and the key check."""
import hashlib
from fractions import Fraction
from itertools import combinations
from math import comb, lcm, log

import numpy as np
from scipy import fft as transform

RHO = (Fraction(72, 10)**2 * 2**20, Fraction(1475, 1000)**2 * 2**20)  # the variances of a hard key, in squared steps of 2^-10
SCALE, CELL, FILTER = 2**14 * 256 / log(2), 5592406, 44.76
# kind, T, N, f, active, deviations of the summed nonces, B in units of 10^-4
ROWS = (("ramp", 5, 5, 2, 3, 115000, 20250, 658), ("ramp", 5, 7, 2, 3, 115000, 20250, 696), ("ramp", 5, 7, 2, 5, 115000, 20250, 427),
        ("ramp", 5, 9, 2, 3, 115000, 20250, 716), ("ramp", 7, 10, 3, 4, 117500, 20750, 845), ("ramp", 7, 10, 3, 7, 115000, 20250, 460),
        ("ramp", 9, 13, 4, 7, 117500, 20750, 616), ("ramp", 9, 13, 4, 9, 117500, 20500, 475), ("ramp", 13, 19, 6, 13, 117500, 21250, 495),
        ("ramp", 17, 25, 8, 17, 117500, 21750, 516), ("stock", 5, 5, 2, 3, 107500, 21750, 1060), ("family", 5, 5, 2, 3, 100000, 21250, 822),
        ("family", 5, 7, 2, 3, 110000, 21500, 932), ("family", 5, 9, 2, 3, 110000, 21750, 1127), ("cover", 7, 10, 3, 7, 107500, 22250, 850),
        ("cover", 9, 13, 4, 9, 112500, 23250, 1015))
# (N, active): size of the groups, variances of a piece and of a noise in units of a hard key's, weights in units of 2^-20
RAMP = {(5, 3): (2, "3.648", "4.134", (356553, 133444)), (7, 3): (3, "5.36", "12.3", (133696, 37547, 47482)),
        (7, 5): (2, "0.1272", "4.21", (75614, 47349)), (9, 3): (4, "6.099", "41.87", (41236, 10624, 12182, 0)),
        (10, 4): (4, "6.607", "41.25", (41652, 10773, 12274, 9964)), (10, 7): (3, "0.1682", "0.5508", (231703, 112519, 77815)),
        (13, 7): (3, "0.1676", "17.49", (36569, 13656, 9643)), (13, 9): (3, "0.06398", "1.36", (102366, 48275, 33213)),
        (19, 13): (3, "0.006919", "4.678", (33002, 14348, 9865)), (25, 17): (3, "0.0005744", "11.18", (14840, 5904, 4183))}
BLOCKS = {5: ("012 013 014 234", Fraction(5, 4)), 7: ("013 026 045 124 156 235 346", Fraction(29, 18)),
          9: ("013 027 048 056 124 158 167 235 268 346 378 457", Fraction(7, 3))}
COVERS = {10: (246, 748, 715, 483, 559, 343, 795, 888, 924, 437),
          13: (7004, 2919, 957, 6207, 6092, 5939, 6603, 7589, 1271, 3755, 3449, 4602, 7770, 4974, 4038, 6897, 5741, 6038, 3486)}
TWIST = np.exp(1j * np.pi * np.arange(256) / 256)
fft = lambda x: transform.fft(x * TWIST.conj().astype(np.complex64 if x.dtype == np.float32 else complex))
ifft = lambda x: (transform.ifft(x) * TWIST).real
name = lambda r: f"{r[0]} {r[1]} of {r[2]}, {r[4]} active"
steps = lambda x: [-(-Fraction(x) * h // 1) for h in RHO]  # a variance in squared steps, rounded up, for each part


def widths(row):
    """The two variances that the key check reads, omega^2, and the integer bound on kappa."""
    v = row[5]**2 // row[4], row[6]**2 // row[4] - CELL
    return v, max(1200**2 / v[1], 32 * 1183**2 / v[0]), int(row[7] * SCALE / 10**4)


def left(n, active):
    """For a piece with k holders in the active set: the weight that a rest keeps on it, 1/k - w_k."""
    g, (s, _, _, beta) = n - active + 1, RAMP[n, active]
    return {k: Fraction(1, k) - Fraction(sum(b * comb(k - 1, a) * comb(g - k, s - 1 - a) for a, b in enumerate(beta)), 2**20)
            for k in range(1, min(g, active) + 1)}


def rest_variance(n, active):
    """The variance of a coefficient of a rest in each part, in squared steps."""
    g, (s, v, z, beta) = n - active + 1, RAMP[n, active]
    pieces = sum(comb(active - 1, k - 1) * comb(g - 1, g - k) * x * x for k, x in left(n, active).items())
    noises = sum(comb(active - 1, a) * comb(g - 1, s - 1 - a) * Fraction(b, 2**20)**2 for a, b in enumerate(beta))
    return [pieces * x + noises * y for x, y in zip(steps(v), steps(z))]


def permutation(n, active, place):
    stream, p = iter(hashlib.shake_256(b"pingo/places" + bytes([active, n]) + place.to_bytes(2, "little")).digest(136)), list(range(n))
    for a in range(n - 1, 0, -1):
        b = next(x for x in stream if x < 256 - 256 % (a + 1)) % (a + 1)
        p[a], p[b] = p[b], p[a]
    return p


def covering(n, active, listed=None):
    """For each coefficient and each listed set, the mask of the parties that lack its value."""
    return np.array([[sum(1 << p[x] for x in range(n) if u >> x & 1) for u in listed or COVERS[n]] for p in (permutation(n, active, k) for k in range(2816))])


def workers(n, f):
    """The blocks of a small family, and its worker sets: f + 1 parties in no block, whose shares meet the bound."""
    blocks, bound = [set(map(int, b)) for b in BLOCKS[n][0].split()], BLOCKS[n][1]
    free = [set(w) for w in combinations(range(n), f + 1) if not any(set(w) <= b for b in blocks)]
    return blocks, [w for w in free if all(sum(Fraction(1, len(w - b)**2) for b in blocks if i not in b) <= bound for i in w)]


def energy(rests, row):
    """Gamma / (1 - omega^2) at 128 roots, one of each conjugate pair, for rests of shape (count, 11, 256)."""
    v, omega, _ = widths(row)
    return (abs(fft(rests)[..., :128])**2 / np.repeat(v, [5, 6])[:, None].astype(rests.dtype)).sum(axis=1) / (1 - omega)


def statistic(square):
    return 49 * square.mean(axis=-1) + FILTER * square.std(axis=-1)


def kappa(gamma):
    """The rule: round the coefficients of the root, then raise the constant one until kappa lies above it, and one more."""
    need = SCALE * np.sqrt(np.maximum(gamma, 2.0**-20))
    k = np.rint(ifft(np.concatenate([need, need[..., ::-1]], axis=-1))[..., :128])
    value = lambda: fft(np.concatenate([k, 0 * k[..., :1], -k[..., :0:-1]], axis=-1))[..., :128].real
    k[..., 0] += np.ceil((need - value()).max(axis=-1)) + 1
    return k, value()
