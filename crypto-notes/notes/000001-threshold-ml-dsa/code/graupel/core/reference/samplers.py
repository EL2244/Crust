"""Section 10 (samplers) and section 11 (the offset pick)."""
import bisect
import numpy as np
import mpmath
from params import q, Q, TUNED, NOISY, GAUSS_SIGMA_NUM, GAUSS_SIGMA_DEN, GAUSS_N, W_MOD, OFFSETS, TRIED
import mldsa
from block import ccstar

def _gauss_table():
    with mpmath.workdps(120):
        rho = [mpmath.exp(-mpmath.mpf(GAUSS_SIGMA_NUM * k * k) / GAUSS_SIGMA_DEN) for k in range(GAUSS_N + 1)]
        den = 1 + 2 * mpmath.fsum(rho[1:])
        mu = [int(mpmath.floor(mpmath.mpf(2)**128 * r / den)) for r in rho]
    tail = [sum(mu[k + 1:]) for k in range(GAUSS_N)]
    return mu, tail
MU, TAIL = _gauss_table()
_TAIL_ASC = TAIL[::-1]

def gauss_from(x):
    """x: the 16 bytes as an integer. Size = #{k : tail_k > floor(x/2)}."""
    h = x >> 1
    size = GAUSS_N - bisect.bisect_right(_TAIL_ASC, h)      # tail is decreasing; same count as a full scan
    return -size if x & 1 else size

def Gauss(stream):
    return gauss_from(int.from_bytes(stream.read(16), 'little'))

def noisy_weights(use):
    w = [1, 6]
    while len(w) < 19: w.append(7 * w[-1] - w[-2])
    return w + [NOISY[use][0]]

_TAIL_HI = np.array([t >> 64 for t in _TAIL_ASC], dtype=np.uint64)

def gauss_many(buf):
    """All draws of a buffer of 16-byte words; exact (falls back to big integers on a tie of the top words)."""
    a = np.frombuffer(buf, dtype='<u8').reshape(-1, 2)
    lo, hi = a[:, 0], a[:, 1]
    hh = hi >> np.uint64(1)                                   # top 63 bits of floor(x/2), at weight 2^64
    left = np.searchsorted(_TAIL_HI, hh, side='left'); right = np.searchsorted(_TAIL_HI, hh, side='right')
    size = GAUSS_N - left
    for t in np.nonzero(left != right)[0]:
        size[t] = abs(gauss_from(int(lo[t]) | (int(hi[t]) << 64)))
    return np.where(lo & np.uint64(1), -size, size).astype(np.int64)

def Noisy(stream, use, ys, M=None, den=Q):
    last, k, _, M0 = NOISY[use]
    if M is None: M = M0
    assert M == M0
    w = noisy_weights(use)
    n = len(ys)
    g = gauss_many(stream.read(16 * 20 * n)).reshape(n, 20)
    noise = g.astype(object).dot(np.array(w, dtype=object))
    out = []
    for y, e in zip(ys, noise):
        y = int(y); assert 0 <= y < den
        centre = (y * M << k) // den
        out.append(((centre + int(e) + (1 << (k - 1))) >> k) % M)
    return out

def Chain(stream, w, k, f, n=1):
    """Appendix B: n values at one centre f / 2^64. Sums stay below 2^61, so int64 is exact."""
    ws = np.array(noisy_weights('y')[:19] + [w], dtype=np.int64); out = []
    centre = ((f >> (63 - k)) + 1) // 2
    for o in range(0, n, 4096):
        m = min(4096, n - o)
        out.append((centre + gauss_many(stream.read(320 * m)).reshape(m, 20) @ ws + (1 << (k - 1))) >> k)
    return np.concatenate(out)

# ---------------- the offset pick ----------------
def rd(x):
    x = np.asarray(x, dtype=np.int64)
    return ((2**15 * x + q) // (2 * q)) % W_MOD

def _cos_table():
    with mpmath.workdps(60):
        return np.array([int(mpmath.nint(mpmath.mpf(2)**24 * mpmath.cos(k * mpmath.pi / 256))) for k in range(512)], dtype=np.int64)
COS = _cos_table()
_MI = np.array([[((2 * j + 1) * i) % 512 for i in range(256)] for j in range(128)])

def Filters(c):
    f1, f2, f3 = TUNED['filters']
    if int(np.count_nonzero(c)) != 49: return False
    cc = ccstar(c)[1:128]
    if int(np.sum(cc * cc)) > f1 or int(np.max(np.abs(cc))) > f2: return False
    re = COS[_MI] @ c; im = COS[(_MI + 384) % 512] @ c
    return all(int(a) * int(a) + int(b) * int(b) <= f3 << 48 for a, b in zip(re, im))

def xpow(a, e):
    """X^e times polynomials a (..., 256), over the integers, for any integer e."""
    e %= 512
    s = 1
    if e >= 256: s, e = -1, e - 256
    a = np.asarray(a)
    return s * np.concatenate([-a[..., 256 - e:], a[..., :256 - e]], axis=-1)

class Picker:
    def __init__(self, rho):
        Ahat = mldsa.expand_a(rho)
        A0 = mldsa.intt(Ahat[:, 0]); A1 = mldsa.intt(Ahat[:, 1])
        self.R0 = np.array([rd(xpow(A0, e) % q).ravel() for e in range(512)], dtype=np.int32)
        self.R1 = np.array([rd(xpow(A1, e) % q).ravel() for e in range(OFFSETS // 512)], dtype=np.int32)
        y = np.arange(1024)
        self.pen = (np.maximum(0, TUNED['pick_margin'] - 512 + np.abs((y + 512) % 1024 - 512))**2).astype(np.int32)
    def scores(self, wt):
        wt = np.asarray(wt, dtype=np.int32)
        sc = np.zeros(OFFSETS, dtype=np.int64)
        for hi in range(OFFSETS // 512):
            p = (wt + self.R1[hi])[None, :] + self.R0
            sc[512 * hi:512 * (hi + 1)] = self.pen[p & 1023].sum(axis=1, dtype=np.int64)
        return sc
    def pick(self, mu, wt):
        sc = self.scores(wt)
        order = sorted(range(OFFSETS), key=lambda k: (int(sc[k]), k))[:TRIED]
        for k in order:
            p = (np.asarray(wt, dtype=np.int64) + self.R0[k % 512] + self.R1[k // 512]) % W_MOD
            w1 = (((p + 512) % W_MOD) // 1024).reshape(6, 256)
            ct = mldsa.H(mu + mldsa.w1_encode(w1), 48)
            c = mldsa.sample_in_ball(ct)
            if Filters(c): return k, w1, ct, c
        return None

def offset(k):
    o = np.zeros((5, 256), dtype=np.int64)
    one = np.zeros(256, dtype=np.int64); one[0] = 1
    o[0] = xpow(one, k % 512); o[1] = xpow(one, k // 512)
    return o
