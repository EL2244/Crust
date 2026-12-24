"""Parameter sets. Row types are (D, m, s_y, bound): the bound is 1e6 s_l for key rows and 1e4 beta for roster rows."""

from math import sqrt
import numpy as np
from scipy.special import ndtr

d, Q, SIGMA, SIGMA2, N2, M2 = 128, 387420277, 3.19, 128, 8, 144
G_TERMS = [(0, 1), (1, 1), (31, 1), (32, -1), (64, -1)]


def _set(law, k, s0, kp, kw, rw, rp, sz, tau, br):
    n, M, bs = (13, 11, 170.5) if law == 'G' else (14, 10, 42.34)
    return dict(
        law=law,
        k=k,
        q=Q,
        n=n,
        M=M,
        words=6,
        bs=bs,
        B=57.09,
        nl={2: 3, 3: 4, 5: 8}[k],
        s0=s0,
        kp=kp,
        kw=kw,
        rw=rw,
        rp=rp,
        sz=sz,
        tau=tau,
        br=br,
    )


# fmt: off
SETS = {
    r[:2]: _set(*r)
    for r in [
        (
            'G', 2, 1.741, (1837998, 95748, 807, 4.79554), (792697, 41753, 1805, 10.9977),
            (36120, 1636, 124299, 48.631), (65650, 3432, 56828, 23.181), 405.8, 20.93, 5259,
        ),
        (
            'G',
            3,
            1.651,
            (2001743, 109117, 790, 4.29095),
            (899683, 48953, 1766, 9.56396),
            (30858, 1649, 132930, 52.096),
            None,
            453.6,
            19.85,
            4662,
        ),
        (
            'G',
            5,
            1.619,
            (1938795, 110213, 790, 4.29600),
            (870431, 49412, 1767, 9.58286),
            (18158, 934, 177169, 78.414),
            None,
            453.7,
            19.47,
            4818,
        ),
        (
            'T', 2, 1.680, (1724370, 88252, 825, 5.03604), (753477, 38836, 1845, 11.4444),
            (28548, 1410, 133260, 54.182), (62420, 3184, 58411, 23.998), 107.1, 20.20, 5466,
        ),
        (
            'T',
            3,
            1.678,
            (1942478, 100481, 857, 4.59397),
            (847139, 44237, 1917, 10.4358),
            (35703, 1703, 133172, 50.849),
            None,
            114.4,
            20.17,
            4862,
        ),
        (
            'T',
            5,
            1.663,
            (1910864, 102711, 833, 4.53868),
            (872282, 46532, 1864, 10.0199),
            (18744, 937, 169002, 76.344),
            None,
            116.9,
            19.99,
            4747,
        ),
    ]
}
# fmt: on

# the baseline signature: plain key rows only, its own modulus
BASE = {
    'G': dict(
        law='G',
        k=0,
        q=143821,
        n=7,
        M=8,
        words=0,
        bs=136.5,
        br=239,
        B=45.14,
        tau=18.04,
        s0=1.5,
        sz=409.0,
        kp=(9553, 131, 409, 3634.0),
        kw=None,
    ),
    'T': dict(
        law='T',
        k=0,
        q=164701,
        n=8,
        M=8,
        words=0,
        bs=32.0,
        br=262,
        B=46.62,
        tau=19.24,
        s0=1.6,
        sz=101.1,
        kp=(9382, 117, 395, 3485.6),
        kw=None,
    ),
}


def lam_star(nl):
    return 96 * d * (1.145 + sqrt(nl / 144)) ** 2


def hint_law(q, s0, D, m, sy):
    """Model law of a hint: a Gaussian offset added to a uniform fraction, then rounded. Returns (least value, masses)."""
    s = m * sqrt((sy / q) ** 2 + d * s0**2 / (12 * D * D))
    r = int(8 * s) + 2
    x = np.arange(-r - 1, r + 2) / s
    F = s * (x * ndtr(x) + np.exp(-x * x / 2) / sqrt(2 * np.pi))
    return -r, np.maximum(F[2:] - 2 * F[1:-1] + F[:-2], 0)
