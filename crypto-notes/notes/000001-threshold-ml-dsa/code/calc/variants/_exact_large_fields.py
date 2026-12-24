"""Fast rings and values for exact_large_inputs.py: points of eight bits with four lanes, residues modulo p and q, check rings of degree three.

The wide ring L (x) P is held as eight copies of L, one for each power of the Frobenius map. Then T is the sum of the copies, and epsilon is copy 0.
"""
import hashlib
from functools import lru_cache
from types import SimpleNamespace as Box

import numpy as np
from cryptography.hazmat.primitives.asymmetric import mldsa

from _fips204 import BETA, G1, G2, centre, challenge, expand_a, high_bits, intt, mat, message_rep, ntt, pk_encode, power2round, sample_in_ball, sig_encode
from _large_rings import H, Ring, mul8

Q, p, G, KAPPA, LANES = 8380417, 1021, 2 * G2, 2, 4
SHAPE = {"w": (1536, 1536, 26, 5), "K": (768, 912, 17, 4), "F": (512, 608, 15, 4)}      # places, lines, slots of the test, bits of h
EXP = [1]
for _ in range(254): EXP.append(sum(v << i for i, v in enumerate(mul8([EXP[-1] >> i & 1 for i in range(8)], [1, 1, 0, 0, 0, 0, 0, 0], 2))))
LOG = np.zeros(256, np.int64); LOG[EXP] = np.arange(255)
MUL = np.array(EXP, np.uint8)[(LOG[:, None] + LOG[None]) % 255]; MUL[0] = MUL[:, 0] = 0
FROB = [np.arange(256, dtype=np.uint8)]
for _ in range(7): FROB.append(MUL[FROB[-1], FROB[-1]])
FROB, _r = np.array(FROB), Ring("B", 2)
byte = lambda bits: (np.asarray(bits) << np.arange(8)).sum(-1).astype(np.uint8)
IN, THETA = byte(_r.IN), byte(_r.OUT.T @ _r.dual % 2)
TR = np.bitwise_xor.reduce(FROB, 0)
OUT = np.array([TR[MUL[t]] for t in THETA])      # OUT[b][z] is lane b of z
assert all(OUT[b][MUL[IN[i], IN[j]]] == (i == j == b) for b in range(4) for i in range(4) for j in range(4))


class Field:
    """Points, the check ring L (last axis of three) and the wide ring (last two axes)."""

    def __init__(s, name, mod):
        s.name, s.mod, s.two = name, mod, mod == 2
        s.dtype, s.c, s.top = (np.uint8, 8, 256) if s.two else (np.int64, 1, mod)

    def add(s, a, b): return a ^ b if s.two else (a + b) % s.mod
    def sub(s, a, b): return a ^ b if s.two else (a - b) % s.mod
    def mul(s, a, b): return MUL[a, b] if s.two else a * b % s.mod
    def sum(s, a, axis=0): return np.bitwise_xor.reduce(a, axis) if s.two else a.sum(axis) % s.mod
    def inv(s, a): return EXP[-LOG[a] % 255] if s.two else pow(int(a), -1, s.mod)
    def slot(s, i): return i if s.two else -i % s.mod
    def at(s, j): return KAPPA - 1 + j if s.two else j
    def out(s, x, b): return OUT[b][x] if s.two else x
    def rnd(s, rng, shape): return rng.integers(0, s.top, shape).astype(s.dtype)

    def prf(s, shape, *label, top=None):
        n, top = int(np.prod(shape)), top or s.top
        raw = np.frombuffer(H(*label, size=n if s.two else 8 * n), np.uint8 if s.two else np.uint64)
        return (raw & (top - 1) if s.two else (raw % np.uint64(top)).astype(np.int64)).reshape(shape)

    @lru_cache(None)
    def lag(s, nodes, x):
        out = []
        for n in nodes:
            t = 1
            for m in nodes:
                if m != n: t = int(s.mul(t, s.mul(s.sub(x, m), s.inv(s.sub(n, m)))))
            out.append(t)
        return out

    def weight(s, senders, slot, j):
        senders = tuple(dict.fromkeys(senders))
        return s.lag(tuple(s.at(l) for l in senders), s.slot(slot))[senders.index(j)]

    def lm(s, a, b):
        o = [0] * 5
        for i in range(3):
            for t in range(3): o[i + t] = s.add(o[i + t], s.mul(a[..., i], b[..., t]))
        if s.two: return np.stack([o[0] ^ o[3], o[1] ^ o[3] ^ o[4], o[2] ^ o[4]], -1)      # y^3 = y + 1
        return np.stack([(o[0] + 10 * o[3]) % s.mod, (o[1] + 10 * o[4]) % s.mod, o[2]], -1)      # y^3 = 10

    def linv(s, a):
        out, e = s.up(1), s.top**3 - 2
        for bit in bin(e)[2:]:
            out = s.lm(out, out)
            if bit == "1": out = s.lm(out, a)
        return out

    def up(s, x): return np.stack([x, 0 * x, 0 * x], -1).astype(s.dtype) if np.ndim(x) else np.array([x, 0, 0], s.dtype)
    def conj(s, x): return np.moveaxis(FROB[:, x], 0, -1) if s.two else np.asarray(x)[..., None]
    def right(s, x): return s.up(s.conj(x))                                      # 1 (x) x
    def sw(s, x, a): return s.mul(s.conj(x)[..., None], a)                       # (1 (x) x) a
    def sc(s, x, a): return s.mul(np.asarray(x, s.dtype), a)                     # a point times points or elements of L
    def left(s, om, lane, x): return s.sw(s.mul(THETA[lane], x) if s.two else x, om[..., None, :])      # (omega (x) theta) x
    def T(s, a): return s.sum(a, -2)
    def eps(s, z): return np.concatenate([z[None], np.zeros((s.c - 1, 3), s.dtype)])

    def deal(s, rng, v, M, f, wide=False):
        """v[slot]: the points of a polynomial through these slots and f random points."""
        v = np.asarray(v, s.dtype); nodes = tuple(s.slot(i) for i in range(len(v))) + tuple(s.at(j) for j in range(1, f + 1))
        v, by = np.concatenate([v, s.rnd(rng, (f,) + v.shape[1:])]), s.sw if wide else s.sc
        return {j: s.sum(np.stack([by(w, x) for w, x in zip(s.lag(nodes, s.at(j)), v)])) for j in range(1, M + 1)}

    def read(s, pts, slot): return s.sum(np.stack([s.sc(s.weight(tuple(pts), slot, j), x) for j, x in pts.items()]))

    @lru_cache(4096)
    def basis(s, n, z):
        """Weights in L at the coin z, for the nodes 0 to n - 1."""
        z = np.frombuffer(z, s.dtype); out = []
        for m in range(n):
            top, low = s.up(1), 1
            for t in range(n):
                if t != m: top, low = s.lm(top, s.sub(z, s.up(t))), int(s.mul(low, s.sub(m, t)))
            out.append(s.sc(s.inv(low), top))
        return np.array(out)


B, P, F = Field("B", 2), Field("P", p), Field("F", Q)
RING = dict(B=B, P=P, F=F)
assert pow(10, (p - 1) // 3, p) != 1 and pow(10, (Q - 1) // 3, Q) != 1


def _hot(bits):
    n, out = 2**bits, []
    for k in range(n):
        co, low = [1], 1
        for t in range(n):
            if t != k: co, low = [(a - t * b) % p for a, b in zip([0] + co, co + [0])], low * (k - t) % p
        out.append([x * pow(low, -1, p) % p for x in co])
    return np.array(out).T      # [power, k]
HOT = {b: _hot(b) for b in (4, 5, 6)}


def times(c, s, m):
    ext = np.concatenate([-s, s], -1)
    return sum(c[i] * ext[..., 256 - i:512 - i] for i in np.nonzero(c)[0]) % m


def power(a, e, m=Q):
    out = np.ones_like(a)
    for bit in bin(e)[2:]: out = out * out % m * (a if bit == "1" else 1) % m
    return out


@lru_cache(None)
def signing(i):
    rng = np.random.default_rng(900 + i); s1, s2, rho = rng.integers(-4, 5, (5, 256)), rng.integers(-4, 5, (6, 256)), rng.bytes(32)
    A = expand_a(rho); mv = lambda v: intt(mat(A, ntt(v % Q))); t1, t0 = power2round((mv(s1) + s2) % Q)
    return Box(s1=s1, s2=s2, mv=mv, t1=t1, t0=t0, pk=pk_encode(rho, t1))


def stock(key, y, msg, omega=55, w=None):
    """One pass of FIPS 204 on a nonce, with the places that fail."""
    w = key.mv(y) if w is None else w; w1 = high_bits(w); ct = challenge(message_rep(key.pk, msg), w1); c = sample_in_ball(ct)
    z, r, e = y + centre(times(c, key.s1, Q)), (w - times(c, key.s2, Q)) % Q, centre(times(c, key.t0, Q))
    h, low, bad = high_bits(r + e) != high_bits(r), abs(centre(r - G * high_bits(r))) >= G2 - BETA, abs(z) >= G1 - BETA
    why = "low" if low.any() else "z" if bad.any() else "hints" if h.sum() > omega else "sign"
    return Box(why=why, c=c, z=z, e=e.ravel(), w1=w1.ravel(), low=low.ravel(), bad=bad.ravel(), K=int(bad[:3].sum()), F=int(bad[3:].sum()), hint=h.ravel(), sig=sig_encode(ct, z, h) if why == "sign" and h.sum() <= 55 else None)


def verify(key, sig, msg):
    try: mldsa.MLDSA65PublicKey.from_public_bytes(key.pk).verify(sig, msg); return True
    except Exception: return False


def hints(u, e, w1): return np.where(e > 0, u < e, (e < 0) & (u >= G + e + (w1 == 0)))
def count(V, e, w1):
    a, b = hints(np.maximum(V - 1023, 197), e, w1), hints(np.minimum(V, G - 197), e, w1)
    return a & b, a ^ b
def nonce(xi, h): return (xi + 8191 - 2**20 * h - G1 + 1) % Q
def chosen(x, h): return np.nonzero((h > 0) & (np.cumsum(h > 0) <= SHAPE[x][0]))[0]


def slots(rng, x, near, A, lone, weight, late):
    """The slots of one part on values. late lists places whose mask takes its second name as far up as the code admits."""
    J, hb, top = SHAPE[x][2], SHAPE[x][3], 1023 + 3 * (weight + 1)
    at = np.nonzero(near)[0]; ok = len(at) <= J; at = at[:J * ok]; full = np.arange(J) < len(at)
    place = np.r_[at, np.zeros(J - len(at), np.int64)]; lam = full & lone[place]; live = full & (A[place] >= 3) & ~lam; lam[0] |= not ok
    a = A[place] * full - 512 + (x != "w"); zeta = np.where(np.isin(place, late) & full, (a - top) % p, rng.integers(0, p, J))
    n = (a - zeta) % p; n = n + p * ((n + p <= top) & ((rng.random(J) < 0.5) | np.isin(place, late)))
    out = dict(zeta=zeta, lam=lam * 1, A=(np.arange(37) == n[:, None] >> 5) * live[:, None], B=(np.arange(32) == n[:, None] % 32) * 1, mask=rng.integers(0, p, (J, -(-SHAPE[x][1] // 64))), place=place)
    for name, bits, part in (("a", hb, place >> 6), ("b", 6, place & 63)):
        V = rng.integers(0, 2**bits, J); pw = np.ones((J, 2**bits), np.int64)
        for i in range(1, 2**bits): pw[:, i] = pw[:, i - 1] * V % p
        out["p" + name], out["t" + name] = pw, part ^ V
    return out
