"""Parts for the toy of band opening on three helpers: streams, the field of the locks, roundings."""
import hashlib

import numpy as np

from _fips204 import *
from _ntt_layers import intt, ntt

G, PIECES = 2 * G2, "ABC"
HOLD = {"D": "AB", "E1": "AC", "E2": "BC"}
COVER = {("A", "D"): "AB", ("A", "E1"): "C", ("B", "D"): "AB", ("B", "E2"): "C", ("C", "E1"): "AC", ("C", "E2"): "B"}
KAPPA, KAPPA2, BY, BW = 64, 128, 17, 16
TOP, LOW = {"y": 5, "w": 6}, 4
SHAPE = {"y": (L, 256), "w": (K, 256)}
CAP = {"y": 70, "w": 82}


def stream(shape, *label, mod=Q):
    """Uniform values named by a label. The toy seeds numpy's generator with SHAKE256 of the label."""
    h = hashlib.shake_256(repr([x.tobytes() if isinstance(x, np.ndarray) else x for x in label]).encode()).digest(32)
    return np.random.Generator(np.random.PCG64(int.from_bytes(h, "little"))).integers(0, mod, shape)


def key32(*label):
    return hashlib.shake_256(repr(label).encode()).digest(32)


def fdot(a, b):
    """The inner product of two vectors over F_q[X]/(X^11 - 2)."""
    m = (a[:, :, None] * b[:, None, :] % Q).sum(0) % Q
    out = np.zeros(21, dtype=np.int64)
    for i in range(11):
        out[i:i + 11] += m[i]
    out[:10] += 2 * out[11:]
    return out[:11] % Q


def fmul(a, b):
    """Slot by slot."""
    out = np.zeros((len(a), 21), dtype=np.int64)
    for i in range(11):
        out[:, i:i + 11] += a[:, i:i + 1] * b % Q
    out[:, :10] += 2 * out[:, 11:]
    return out[:, :11] % Q


slots = lambda v: np.concatenate([ntt(v).T, np.zeros((256, 11 - len(v)), dtype=np.int64)], axis=1)      # one element for each NTT slot
flat = lambda v: np.concatenate([v.reshape(-1) % Q, np.zeros(-v.size % 11, dtype=np.int64)]).reshape(-1, 11)
mul = lambda c, v: intt(ntt(c) * ntt(v) % Q)
times = lambda A, v: intt(mat(A, ntt(v)))


def power(a, e):
    r = np.ones_like(a)
    while e:
        r, a, e = (r * a % Q if e & 1 else r), a * a % Q, e >> 1
    return r


def invert(A):
    """The inverse of the first five rows of A in each NTT slot, or None."""
    m = np.concatenate([A[:L].transpose(2, 0, 1), np.broadcast_to(np.eye(L, dtype=np.int64), (256, L, L))], axis=2).copy()
    for i in range(L):
        if (m[:, i, i] == 0).any():
            return None
        m[:, i] = m[:, i] * power(m[:, i, i], Q - 2)[:, None] % Q
        for r in range(L):
            if r != i:
                m[:, r] = (m[:, r] - m[:, r, i:i + 1] * m[:, i]) % Q
    return m[:, :, L:].transpose(1, 2, 0)


def rnd(X, k, b):
    return ((sum((x << b) // Q for x in X) + 1) >> b) % k


def top(nu, side):
    """The open digits of a wide mask, from the indices of its three pieces."""
    b = TOP[side] + LOW
    return ((sum((x << b) // Q for x in nu) + 1) % 2 ** b) >> LOW


def window(tau, side):
    """Start and length of a public run of residues that holds the mask."""
    km = -(-Q // 2 ** (TOP[side] + LOW))
    return (tau * Q >> TOP[side]) - km, (Q >> TOP[side]) + 2 * km + 2


def arc(delta, tau, side):
    st, n = window(tau, side)
    lo = (delta - st - n + 1) % Q
    return lo, lo + n - 1


inside = lambda lo, hi, side: (lo >= (KAPPA + 8 * BETA if side == "y" else KAPPA2 + 16 * BETA)) & (hi < Q - (KAPPA + 8 * BETA if side == "y" else KAPPA2 + 16 * BETA))


def hint(lo, hi, w1, e):
    up, down, bot = (hi + w1 - 8 * G) // 16, -((45 + 8 * G - w1 - lo) // 16), -G2 - (w1 == 0)
    return (up + e > G2) | (down + e <= bot), (down + e > G2) | (up + e <= bot)


def band(delta, tau, side, w1=None, e=None):
    lo, hi = arc(delta, tau, side)
    out = ~inside(lo, hi, side)
    if side == "w":
        may, must = hint(lo, hi, w1, e)
        out |= may & ~must
    return out


def passes(delta, tau, side, places, nu, w1=None, e=None):
    """The test of one side, given the masks nu on the places of its band."""
    lo, hi = arc(delta, tau, side)
    lo, hi = lo.copy(), hi.copy()
    lo[places] = hi[places] = (delta[places] - nu) % Q
    return bool(inside(lo, hi, side).all()) and (side == "y" or hint(lo, hi, w1, e)[0].sum() <= OMEGA)
