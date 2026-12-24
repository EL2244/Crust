"""The six parameter sets, key sampling and the integer key filter."""
import os
from math import log, pi
import numpy as np

# set: d, k, l1, lk, l2, q, w1, w2, J, N_L, M, 256*M_0
SETS = {
    1: (128, 32, 9, 9, 7, 106277, 2041, 422, 98, 512, 2.8, 314),
    2: (128, 32, 9, 9, 7, 105269, 1313, 499, 105, 1024, 3.6, 344),
    3: (128, 32, 10, 9, 7, 105269, 2180, 317, 85, 4096, 5.2, 332),
    4: (128, 32, 9, 9, 7, 154501, 640, 196, 97, 128, 2.4, 337),
    5: (256, 61, 5, 5, 4, 459373, 395, 22, 96, 256, 2.0, 350),
    6: (256, 61, 5, 5, 4, 455053, 166, 21, 93, 128, 1.5, 349),
}
# set: a_0, Delta, cap nu, B, B_s, bytes of the signature, digest bits
MORE = {
    1: (99, 328, 1, 30190, 4022, 1766, 256),
    2: (113, 306, 1, 30352, 3939, 1804, 256),
    3: (81, 306, 2, 31754, 3691, 1905, 256),
    4: (119, 300, 1, 40662, 3954, 1836, 256),
    5: (165, 963, 1, 125308, 13274, 2169, 384),
    6: (207, 887, 2, 130265, 12453, 2240, 384),
}
SCALE = 2 * log(2) / 2 ** 28


def weight(i):
    """1024 filter units, in multiples of SCALE."""
    d, k, l1, lk, l2, q, w1, w2 = SETS[i][:8]
    return d * (lk * w1 + l2 * w2)


def keys(i, n, rng):
    """n keys: the lk non-zero components of block 1, then block 2."""
    d, k, l1, lk, l2 = SETS[i][:5]
    return rng.binomial(4, 0.5, (n, lk + l2, d)) - 2


def enclosure(i, s):
    """g_0 and the lower and upper spectral enclosures, as integers scaled by 2^16."""
    d, k, l1, lk, l2, q, w1, w2 = SETS[i][:8]
    tw = np.exp(1j * pi * np.arange(d) / d)
    w = np.array([w1] * lk + [w2] * l2)
    p = (np.abs(np.fft.fft(s * tw, axis=-1)) ** 2 * w[:, None]).sum(axis=1)
    g = np.rint((np.fft.ifft(p, axis=-1) / tw).real).astype(np.int64)
    a, u = np.arange(d // 2), np.arange(1, d // 2)
    C = np.rint(2 ** 16 * np.cos(pi * np.outer(u, 2 * a + 1) / d)).astype(np.int64)
    mid = 2 * (g[:, 1:d // 2] @ C)
    g0 = g[:, :1]
    return g0 << 16, mid - (d // 2) * g0, mid + (d // 2) * g0


def passes(i, f, enc):
    """The key filter f = (p_hi, p_lo, x_0..x_9, Y_1..Y_8), in integers."""
    g0, lo, hi = enc
    U = weight(i) << 6
    x, Y = f[2:12], f[12:20]
    ok = (g0[:, 0] <= f[0] * U) & ((g0 + lo).min(1) >= f[1] * U) & (lo.min(1) >= x[0] * U) & (hi.max(1) <= x[9] * U)
    for j in range(1, 9):
        ok &= 2 * np.maximum(hi - x[j] * U, 0).sum(1) <= Y[j - 1] * U
    return ok


def filters():
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'filters.txt')
    return {int(r[0]): [int(v) for v in r[1:]] for r in (l.split() for l in open(path)) if r}
