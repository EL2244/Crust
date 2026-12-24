"""The signing layer, moulin-signing.md. Names follow the text."""
import functools
import numpy as np
import mpmath
from . import fips204 as fips
from .field import P, q, mul, centred, NTT_P, conj_slots, INV256
from .params import CAPC, CELLS, CELL_W, HASHED

# ---- 2.1 Discrete Gaussians

def _tails():
    mpmath.mp.dps = 120
    s2 = mpmath.mpf(66) ** 2 / 25
    rho = [mpmath.exp(-mpmath.mpf(k * k) / (2 * s2)) for k in range(1, 156)]
    z = 1 + 2 * mpmath.fsum(rho)
    M = [int(mpmath.floor(2**128 * r / z)) for r in rho]
    return [sum(M[k:]) for k in range(155)]


TAIL = _tails()                                   # TAIL[k - 1] = tail_k
_TAIL_HI = np.array([t >> 64 for t in TAIL][::-1], dtype=np.uint64)


def Gauss(b16):
    x = int.from_bytes(b16, "little")
    n = sum(1 for t in TAIL if t > x // 2)
    return -n if x & 1 else n


def gauss_many(data):
    """Gauss on each 16 bytes of data. It is not constant time."""
    w = np.frombuffer(data, dtype="<u8").reshape(-1, 2)
    hi = w[:, 1] >> np.uint64(1)
    at = np.searchsorted(_TAIL_HI, hi, side="right")
    n = 155 - at
    for i in np.flatnonzero((at > 0) & (_TAIL_HI[at - 1] == hi)):
        n[i] = abs(Gauss(data[16 * i:16 * i + 16]))
    return np.where(w[:, 0] & np.uint64(1), -n, n)


def chain_weights(m, a=None):
    w = [1, 6]
    while len(w) < m:
        w.append(7 * w[-1] - w[-2])
    return w[:m] + ([a] if a is not None else [])


def Chain(stream, n, m, a=None):
    """n draws from one stream, each with one call of Gauss for each weight in order."""
    w = np.array(chain_weights(m, a), dtype=np.int64)
    return gauss_many(stream.read(16 * n * len(w))).reshape(n, len(w)) @ w


def chain_vector(streams, n, m, a=None):
    """A Gaussian vector on four streams: coefficient j reads stream j mod 4."""
    out = np.empty(n, dtype=np.int64)
    for k, s in enumerate(streams):
        out[k::4] = Chain(s, len(range(k, n, 4)), m, a)
    return out


# ---- 3 The key


def rho_from(sd):
    return (sum(int(x) * P**i for i, x in enumerate(sd[:10])) % 2**256).to_bytes(32, "little")


class Matrix:
    """A = ExpandA(rho), with the tables that Pick reads."""

    def __init__(self, rho):
        self.rho, self.hat = rho, fips.ExpandA(rho)
        self.coef = fips.INTT(self.hat)

    def slots_P(self):
        return NTT_P(centred(self.coef, q))

    def abar(self, y):
        """[A | I] y modulo q."""
        return (fips.matvec(self.hat, y[:5]) + y[5:]) % q

    @functools.cached_property
    def shifts(self):
        def table(col, n):
            ext = np.concatenate([col, (-col) % q, col], axis=1)        # X^k a has a_(i-k) with a sign
            ext = np.concatenate([(-col) % q, ext], axis=1)
            return np.array([rd(ext[:, 768 - k:1024 - k]).ravel() for k in range(n)], dtype=np.int16)
        return table(self.coef[:, 0], 512), table(self.coef[:, 1], 16)


matrix = functools.lru_cache(maxsize=4)(Matrix)


def OpenKey(rho, bits, t_tilde):
    """Steps 3 and 4, on opened values. None if the key is refused."""
    if not (bits == 1).all() or (t_tilde >= 2**20 * q).any():
        return None
    return t_tilde % q


def public_key(rho, t):
    return fips.pkEncode(rho, fips.Power2Round(t)[0])


# ---- 4 The nonce

_squares = {x * x % 43 for x in range(1, 43)}
H44 = np.array([[1 if a == b or a == 0 else -1 if b == 0 else 1 if (b - a) % 43 in _squares else -1
                 for b in range(44)] for a in range(44)], dtype=np.int64)


def dither(ps, streams):
    """Four streams for each part."""
    return np.concatenate([chain_vector(streams[0], 1280, *ps.dither[0]), chain_vector(streams[1], 1536, *ps.dither[1])]).reshape(11, 256)


def lift_round(ps, x, e):
    """Step 2 of Lift, in the form without division."""
    a = mul(x, ps.by_poly(ps.lift))
    return (e % q + centred(-mul(a, q) - e % P, P)) % q


def Lift(ps, A, x, streams):
    """(y, Pack(w))."""
    ybar = lift_round(ps, x, dither(ps, streams))
    return ybar[:5], Pack(A.abar(ybar))


def rd(w):
    return ((w << 15) + q) // (2 * q) % 2**14


def Pack(w):
    r = rd(w.ravel())
    return r[0::2] + (r[1::2] << 21)


def Unpack(W, A, ybar_pub):
    w = np.stack([W % 2**14, (W >> 21) % 2**14], axis=1).ravel()
    return (w + rd(A.abar(ybar_pub)).ravel()) % 2**14


# ---- 6 The challenge

def offset(k):
    o = np.zeros((5, 256), dtype=np.int64)
    for poly, e in ((0, k % 512), (1, k // 512)):
        o[poly, e % 256] = 1 if e < 256 else -1
    return o


def autocorr(c):
    """(c c^*)_j over the integers, j < 128."""
    full = np.correlate(c, c, "full")[255:]          # sum of c_(i+j) c_i
    return np.concatenate([full[:1], full[1:128] - full[:128:-1]])


def scores(A, wt):
    t0, t1 = A.shifts
    out = np.empty((16, 512), dtype=np.int64)
    for hi in range(16):
        a = ((t0 + (wt.astype(np.int16) + t1[hi] + 511 & 1023)) & 1023) - 511      # a mod+- 1024
        a = np.maximum(np.abs(a) - 390, 0)
        out[hi] = (a * a).sum(axis=1, dtype=np.int64)
    return out.ravel()


def _pick(mu, wt, A):
    t0, t1 = A.shifts
    for k in np.argsort(scores(A, wt), kind="stable")[:HASHED]:
        p = (wt + t0[k % 512] + t1[k // 512]) % 2**14
        w1 = (p + 512) % 2**14 // 1024
        ct = fips.H(mu + fips.w1Encode(w1), 48)
        c = fips.SampleInBall(ct)
        if (autocorr(c)[1:] ** 2).sum() <= CAPC:
            return int(k), w1.reshape(6, 256), ct, c
    return None


_picks = {}


def Pick(mu, wt, A):
    key = (mu, wt.tobytes(), A.rho)
    if key not in _picks:
        if len(_picks) > 40:
            _picks.clear()
        _picks[key] = _pick(mu, wt, A)
    return _picks[key]


# ---- 7 The rejection test and the signature

def gamma_factors(ps, c):
    """Factors of Gamma'_0 .. Gamma'_127 in v (of Gamma, for a lopsided key)."""
    f = 2 * autocorr(c)
    f[0] = 49
    return (-12 * (1 if ps.lopsided else ps.g[0] ** 2) * f) % P


def u_slot_factors(c):
    """Factors of the slots of u in v."""
    return mul(conj_slots(NTT_P(c)), (-12 * INV256) % P)


def Admitted(ps, v):
    lo = CELL_W * np.arange(CELLS, dtype=np.int64)
    hi = np.minimum(lo + CELL_W, P)
    up, dn = (v - lo) % P, (v - hi + 1) % P
    return (ps.W_lo <= dn) & (dn <= up) & (up < ps.W_hi)


def response_share(y, c, s1):
    return (y + fips.polymul(c, s1)) % q


def Assemble(zsum, pick, y_pub, A, t, Mp, why=None):
    k, w1, ct, c = pick
    t1 = fips.Power2Round(t)[0]
    z = centred(zsum + offset(k) + y_pub, q)
    h = (fips.HighBits(fips.matvec(A.hat, z) - fips.polymul(c, t1 << fips.D)) != w1).astype(np.int64)
    fail = None
    if np.abs(z).max() >= fips.GAMMA1:
        fail = "range"
    elif h.sum() > fips.OMEGA:
        fail = "hints"
    else:
        sig = fips.sigEncode(ct, z, h)
        if fips.Verify_internal(fips.pkEncode(A.rho, t1), Mp, sig):
            return sig
        fail = "norm" if np.abs(z).max() >= fips.GAMMA1 - fips.BETA else "verify"
    if why is not None:
        why.append(fail)
    return None
