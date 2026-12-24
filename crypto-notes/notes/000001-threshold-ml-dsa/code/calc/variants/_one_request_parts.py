"""Rings, rows and shared functions for the toy of one-request keys, after specs/nilas.md. Rounded normal draws stand for the sampler and SHAKE256 for G."""
import hashlib

import numpy as np
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey
from numpy.lib.stride_tricks import sliding_window_view

from _fips204 import BETA, G1, G2, OMEGA, Q, centre, expand_a, high_bits, intt, mat, ntt, pk_encode, power2round, sample_in_ball, sig_encode
from _inputs_kit import flow

dev = lambda *u: 12.8 * sum(x * x for x in u) ** 0.5
parts = lambda a, b: np.repeat([a, b], [5, 6])[:, None]
ROWS = {3: dict(s=parts(dev(1, 7), dev(1, 5)), y=parts(dev(1, 7, 49, 346, 949), dev(1, 7, 49, 277)), bw=9, bz=18, B=227400, R=46818, v=(35304265, 4260),
                plain=(130955, 304752, 62205, 276280), column=(131054, 306073, 62320, 277282)),
        17: dict(s=parts(dev(1, 7), dev(1, 4)), y=parts(dev(1, 7, 49, 346, 631), dev(1, 7, 49, 195)), bw=11, bz=18, B=115500, R=48762, v=(8028325, 2786),
                 plain=(93513, 217625, 29829, 132575), column=(93651, 218739, 29986, 133545))}
RHO = flow(32, "rho")
AHAT = expand_a(RHO)
A = intt(AHAT)
COS = np.rint(65536 * np.cos(np.pi * np.arange(512) / 256)).astype(np.int64)
ROOT = np.outer(np.arange(256), 2 * np.arange(128) + 1)
RE, IM = COS[ROOT % 512], COS[(ROOT + 384) % 512]
ZETA = np.exp(1j * np.pi * ROOT / 256)

SH = lambda x, n: hashlib.shake_256(x).digest(n)
rng = lambda seed: np.random.default_rng(np.frombuffer(seed[:32], "<u4"))
windows = lambda v: sliding_window_view(np.concatenate([-v, v], -1), 256, -1)      # X^k v stands at 256 - k
X = lambda e, v: np.concatenate([v, -v, v], -1)[..., 512 - e % 512:768 - e % 512]
WA, STEER = windows(A), np.array([X(k, A[:, 0]) for k in range(16)])
draw = lambda seed, width: np.rint(rng(seed).standard_normal((11, 256)) * width).astype(np.int64)
times_a = lambda v: intt(mat(AHAT, ntt(v)))
image = lambda v: (times_a(v[..., :5, :]) + v[..., 5:, :]) % Q
enc = lambda w, b: ((w << b + 1) + Q) // (2 * Q) % (1 << b)
dec = lambda x, b: (2 * Q * x + (1 << b)) >> b + 1
pad = lambda lid, i, op: (flow(64, "share", lid, i, op), rng(flow(32, "pad", lid, i, op)).integers(0, Q, (6, 256)))
exponents = lambda T, *a: [int(x) % 512 for x in np.frombuffer(flow(2 * T, *a), "<u2")]
mu_of = lambda tr, ctx, msg: SH(tr + bytes([0, len(ctx) % 256]) + ctx + msg, 64)
zeros = lambda rq, w: int.from_bytes(rq[:8], "little") % (1 << w) == 0
charge = lambda c: (abs(c @ RE) + 25) ** 2 + (abs(c @ IM) + 25) ** 2
spectrum = lambda c: abs(c @ ZETA) ** 2
shaped = lambda x, shape, top: isinstance(x, np.ndarray) and x.shape == shape and bool(((x >= 0) & (x < top)).all())


def mul(c, v):
    """A sparse c times v, over the integers."""
    k = np.flatnonzero(c)
    return np.einsum("...kn,k->...n", windows(v)[..., 256 - k, :], c[k])


def signs(seed, places, weight):
    r, out = rng(seed), np.zeros(places, np.int64)
    out[r.choice(places, weight, replace=False)] = 1 - 2 * r.integers(0, 2, weight)
    return out


def shift(seed):
    """u and A u."""
    u = signs(seed, 1280, 80)
    k = np.flatnonzero(u)
    return u.reshape(5, 256), np.einsum("rkn,k->rn", WA[:, k // 256, 256 - k % 256], u[k])


PATTERNS = [sample_in_ball(bytes([v]) * 48) for v in range(128)]


def ball(kind, ct):
    """The challenge of the standard, or one of two short ones, on which a search ends in a second."""
    x = int.from_bytes(SH(ct, 3), "little")
    if kind == "turns":      # 16 bits: one of 128 challenges of the standard, times one of 512 monomials
        return X(x % 512, PATTERNS[x >> 9 & 127])
    if kind == "digits":      # 21 bits: seven coefficients from -4 to 3
        return np.append((x >> 3 * np.arange(7) & 7) - 4, np.zeros(249, np.int64))
    return sample_in_ball(ct)


def low(r):
    r = r % Q
    r0 = r % (2 * G2)
    r0 = np.where(r0 > G2, r0 - 2 * G2, r0)
    return r0 - (r - r0 == Q - 1)


def point(kind, mu, w1):
    ct = SH(mu + (w1.reshape(-1)[::2] | w1.reshape(-1)[1::2] << 4).astype(np.uint8).tobytes(), 48)
    return ct, ball(kind, ct)


def challenge(kind, row, w, mu):
    v = w + STEER
    kappa = int((np.maximum(0, row["R"] + abs(low(v)) - G2) ** 2).sum((1, 2)).argmin())
    w1 = high_bits(v[kappa])
    return (kappa, w1) + point(kind, mu, w1)


t1_of = lambda pk: (np.unpackbits(np.frombuffer(pk[32:], np.uint8), bitorder="little").reshape(-1, 10).astype(np.int64) @ (1 << np.arange(10))).reshape(6, 256)
use_hint = lambda h, w: (high_bits(w) + h * np.where(low(w) > 0, 1, -1)) % 16


def combine(pk, z, ch, tested=True):
    """Lines 1 to 3 of Combine. A signature is the triple that sigEncode packs."""
    kappa, w1, ct, c = ch
    z = z.copy()
    z[0, kappa] += 1
    w = (times_a(z) - mul(c, t1_of(pk) << 13)) % Q
    h = (high_bits(w) != w1).astype(np.int64)
    return (ct, z, h) if not tested or abs(z).max() < G1 - BETA and h.sum() <= OMEGA and (use_hint(h, w) == w1).all() else None


def verify(kind, pk, ctx, msg, sig):
    """The stock verifier of a library, or for a short challenge the same tests with that challenge."""
    ct, z, h = sig
    if abs(z).max() >= G1 - BETA or h.sum() > OMEGA or len(ctx) > 255:
        return False
    if kind == "stock":
        try:
            return MLDSA65PublicKey.from_public_bytes(pk).verify(sig_encode(ct, z, h), msg, ctx) is None
        except InvalidSignature:
            return False
    w = (times_a(z) - mul(ball(kind, ct), t1_of(pk) << 13)) % Q
    return point(kind, mu_of(SH(pk, 64), ctx, msg), use_hint(h, w))[0] == ct


def within(z, gap, e, row, bounds):
    """The five parts of TestResponse."""
    zs, zp, es, en = bounds
    a, b = [(gap @ m + (1 << 15)) >> 16 for m in (RE, IM)]
    return bool(abs(z).max() <= zs and (z ** 2).sum(1).max() <= zp ** 2 and abs(gap).max() <= es and (gap ** 2).sum() <= en ** 2
                and ((a ** 2 + b ** 2).sum(0) <= 147 * 128 * (row["v"][0] + row["v"][1] * -(-e >> 32))).all())


def solve(rows, sides):
    """Unknown vectors from as many equations as unknowns (one or two), with polynomials as coefficients."""
    inv = lambda a: np.array([pow(int(v), Q - 2, Q) for v in a])
    m, b = [[ntt(x) for x in r] for r in rows], [ntt(x) for x in sides]
    if len(m) == 1:
        return [centre(intt(b[0] * inv(m[0][0]) % Q))]
    d = inv((m[0][0] * m[1][1] - m[0][1] * m[1][0]) % Q)
    return [centre(intt((b[0] * m[1][1] - b[1] * m[0][1]) % Q * d % Q)), centre(intt((b[1] * m[0][0] - b[0] * m[1][0]) % Q * d % Q))]
