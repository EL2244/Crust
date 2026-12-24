"""Rings, dealings and values for _exact_large_rounds_inputs.py. Wires have two slots, and wires of bits have four lanes."""
from functools import lru_cache
from types import SimpleNamespace as Box

import numpy as np
from cryptography.hazmat.primitives.asymmetric import mldsa

from _fips204 import BETA, G1, G2, centre, challenge, expand_a, high_bits, mat, message_rep, pk_encode, power2round, sample_in_ball, sig_encode
from _large_rings import H, Ring
from _ntt_layers import intt, ntt

Q, p, G, TOP = 8380417, 1021, 2 * G2, 1023


class Bits(Ring):
    def lm(s, a, b):
        """The product in the check field, on bytes: y^9 = y^4 + 1."""
        a, b = a @ TWO, b @ TWO; o = np.zeros(np.broadcast_shapes(a.shape, b.shape)[:-1] + (17,), np.uint8)
        for i in range(9): o[..., i:i + 9] ^= MUL[a[..., i:i + 1], b]
        for i in range(16, 8, -1): o[..., i - 9] ^= o[..., i]; o[..., i - 5] ^= o[..., i]
        return BIT[o[..., :9]]


B, Pp, Qq = Bits("K", 2), Ring("P", p), Ring("F", Q)
BIT, TWO = np.arange(256)[:, None] >> np.arange(8) & 1, 1 << np.arange(8)
byte = lambda v: (np.asarray(v) << np.arange(8)).sum(-1).astype(np.uint8)
MUL = byte(B.mul(BIT[:, None], BIT[None]))
OUT, INN, THETA = (BIT @ B.OUT % 2).T.astype(np.uint8), byte(B.IN), byte(B.OUT.T @ B.dual % 2)      # out of a byte by lane, in of a lane, and out as a trace
GAM = np.eye(72, dtype=np.int64).reshape(72, 9, 8)      # elements of the check field that are independent over GF(2)
J, SIZE, RAW, CUT = dict(w=26, K=17, F=15), dict(w=1536, K=768, F=512), dict(w=1536, K=912, F=608), dict(K=8, P=25)
BITS = {"w1", "lam", "A", "B", "N", "pay"}
xor, once = lambda a, axis: np.bitwise_xor.reduce(a, axis), lambda xs: len(set(xs)) == len(xs)
word = lambda top: (top.reshape(4, -1).astype(np.int64) << np.arange(4)[:, None]).sum(0)
bits = lambda v, n: v >> np.arange(n)[:, None] & 1
hot1 = lambda i, n: (np.asarray(i)[:, None] == np.arange(n)).astype(np.int64)
hints = lambda u, e, w: np.where(e > 0, u < e, (e < 0) & (u >= G + e + (w == 0)))
left = lambda R, z: R.wm(R.eps, z[..., None, :, :] * R.one[:, None, None])      # a whole value times epsilon
grid = lambda x, turned: {"w": (24, 64), "K": (24, 32), "F": (16, 32)}[x] if turned or x == "w" else {"K": (15, 64), "F": (10, 64)}[x]
pack = lambda v: int("".join(map(str, np.asarray(v).ravel())), 2)


def times(c, s, m):
    ext = np.concatenate([-s, s], -1)
    return sum(c[i] * ext[..., 256 - i:512 - i] for i in np.nonzero(c)[0]) % m


@lru_cache(512)
def rnd(mod, shape, *label):
    x = (B if mod == 2 else Pp if mod == p else Qq).rnd(shape, *label); x.flags.writeable = False
    return x


@lru_cache(None)
def wt(R, panel, s):
    """Lagrange weights of a panel at a slot. Slots stand at 0 and 1, and party j at j + 1. A party that is named twice counts once."""
    js = tuple(dict.fromkeys(panel))
    return dict(zip(js, R.lagrange(np.array([R.at(j + 1) for j in js]), np.array([R.at(s)]))[0]))


@lru_cache(None)
def spread(R, k, f, M): return R.lagrange(np.array([R.at(i) for i in range(k)] + [R.at(j + 1) for j in range(1, f + 1)]), np.array([R.at(j + 1) for j in range(1, M + 1)]))


@lru_cache(None)
def nodes(R, b):
    at = np.array([R.at(i) for i in range(2 * b + 1)])
    return at, R.lagrange(at[:b + 1], at[b + 1:])


@lru_cache(None)
def lows(R, k):
    at, out = np.array([R.at(i) for i in range(k)]), []
    for i in range(k):
        x = R.one
        for t in range(k):
            if t != i: x = R.mul(x, (at[i] - at[t]) % R.mod)
        out.append(R.inv(x))
    return np.array(out)


@lru_cache(256)
def basis(R, k, z):
    """Lagrange weights at z over the first k nodes, in the check field."""
    z, at = np.frombuffer(z, np.int64).reshape(R.e, R.w), np.array([R.at(i) for i in range(k)])
    d = (z - R.up(at)) % R.mod; pre, suf = [R.up(R.one)], [R.up(R.one)]
    for i in range(k - 1): pre.append(R.lm(pre[-1], d[i])); suf.append(R.lm(suf[-1], d[k - 1 - i]))
    return R.sl(lows(R, k), R.lm(np.array(pre), np.array(suf[::-1])))


def inverse(R, x):      # in the check field
    n = R.e * R.w
    return R.inverse(R.lm(np.eye(n, dtype=np.int64).reshape(n, R.e, R.w), x).reshape(n, n))[0].reshape(R.e, R.w)


def over(parts, om):
    """The sum of (weight (x) factor) times a wire, for parts (points, factor)."""
    return sum((BIT[MUL[t, x]].T.astype(np.float32) @ om.reshape(len(om), 72).astype(np.float32)).astype(np.int64) for x, t in parts).reshape(8, 9, 8) % 2


def res(rng, R, v, f, M):
    """v[slot]: the points of a random polynomial through these slots. One slot gives a single wire."""
    v = np.array(v) % R.mod; x = np.r_[v, rng.integers(0, R.mod, (f,) + v.shape[1:])]
    return sum(np.multiply.outer(spread(R, len(v), f, M)[:, i, 0], x[i]) % R.mod for i in range(len(x))) % R.mod


def raw(rng, v, f, M):
    x, W = np.r_[v, rng.integers(0, 256, (f,) + v.shape[1:], np.uint8)], byte(spread(B, len(v), f, M))
    return np.array([xor(np.array([MUL[W[j, i], x[i]] for i in range(len(x))]), 0) for j in range(M)])


def lanes(v): return np.array([xor(np.array([INN[b] * np.asarray(v[s][b], np.uint8) for b in range(4)]), 0) for s in range(2)])


def wide(rng, R, n, kind, f, M):
    """n sharings over the wide ring: whole, or with an element of the check field in each slot, in each slot and lane, or one in all slots. Gives points and values."""
    if kind == "lane":
        v = rng.integers(0, 2, (2, 4, n, 9, 8)); return np.moveaxis(BIT[raw(rng, lanes(v), f, M)], -1, 2), v
    k = 1 if kind == "equal" else 2
    v = rng.integers(0, 256 if R is B and kind == "whole" else R.mod, (k, n, R.e, R.w)).repeat(3 - k, 0)
    return np.moveaxis(BIT[raw(rng, v.astype(np.uint8), f, M)] if R is B else res(rng, R, v, f, M)[..., None], -1, 2), v


def level(rng, R, n, f, M): return BIT[raw(rng, rng.integers(0, 256, (2, n, 9), np.uint8), f, M)] if R is B else res(rng, R, rng.integers(0, p, (2, n, 3, 1)), f, M)


def value(role, pts, s, b):
    """The value in slot s and lane b of a wire, from the points of all parties."""
    js = tuple(pts)
    if role in BITS: return xor(np.array([OUT[b][MUL[int(byte(wt(B, js, s)[j])), pts[j]]] for j in js]), 0).astype(np.int64)
    R = Qq if role in ("y", "m") else Pp
    return sum(pts[j] * int(wt(R, js, s)[j][0]) % R.mod for j in js) % R.mod


@lru_cache(None)
def signing(i):
    rng = np.random.default_rng(700 + i); s1, s2, rho = rng.integers(-4, 5, (5, 256)), rng.integers(-4, 5, (6, 256)), rng.bytes(32)
    A = expand_a(rho); mv = lambda v: intt(mat(A, ntt(v % Q))); t1, t0 = power2round((mv(s1) + s2) % Q)
    return Box(s1=s1, s2=s2, mv=mv, t1=t1, t0=t0, pk=pk_encode(rho, t1))


def stock(key, y, msg, omega=55):
    """One pass of FIPS 204 on a nonce, with the places that fail."""
    w = key.mv(y); w1 = high_bits(w); ct = challenge(message_rep(key.pk, msg), w1); c = sample_in_ball(ct)
    z, r, e = y + centre(times(c, key.s1, Q)), (w - times(c, key.s2, Q)) % Q, centre(times(c, key.t0, Q))
    h, low, bad = high_bits(r + e) != high_bits(r), abs(centre(r - G * high_bits(r))).max() >= G2 - BETA, abs(z) >= G1 - BETA
    why = "low" if low else "z" if bad.any() else "hints" if h.sum() > omega else "sign"
    return Box(why=why, c=c, z=z, y=y, e=e.ravel(), w1=w1.ravel(), K=int(bad[:3].sum()), F=int(bad[3:].sum()), bad=bad, hint=h.ravel(), sig=sig_encode(ct, z, h) if why == "sign" and h.sum() <= 55 else None)


def verify(key, sig, msg):
    try: mldsa.MLDSA65PublicKey.from_public_bytes(key.pk).verify(sig, msg); return True
    except Exception: return False


def count(V, e, w1):
    a, b = hints(np.maximum(V - TOP, 197), e, w1), hints(np.minimum(V, G - 197), e, w1)
    return a & b, a ^ b


def slots(x, v, turned, at_line):
    """The slots of a part with the values v. A place is a coefficient if the part is turned, and else a line. An empty slot has the place 0."""
    (Hh, I), n = grid(x, turned), J[x]
    a = np.where(v // 16 < G // 2, v // 16, v // 16 - G) if x == "w" else np.where(v < 0, v + G1, v - G1); lo, lone = -512 + (x != "w"), (v == Q - 1) & (x == "w")
    at = np.nonzero(((a >= lo) & (a <= lo + 1023)) | lone)[0]; ok = len(at) <= n; at = at[:n * ok]; full = np.arange(n) < len(at)
    coef = np.r_[at, np.zeros(n - len(at), np.int64)]; place = np.where(full, coef if turned or x == "w" else at_line[coef], 0); A = np.where(full, a[coef] - lo, 512) % 1024
    live, lam = full & (A >= 3) & ~lone[coef], lone[coef] & full; lam[0] |= not ok
    return {("a", x): hot1(place // I, Hh), ("b", x): hot1(place % I, I), ("lam", x): lam * 1, ("pay", x): np.concatenate([bits(A, 9).T, 1 - (A >> 9)[:, None], live[:, None]], 1)}


def mask(rng, x, pay, hot):
    A = (pay[:, :9] << np.arange(9)).sum(1) + 512 * (1 - pay[:, 9]); zeta = rng.integers(0, p, len(pay)); n = (A - 512 + (x != "w") - zeta) % p
    n = n + p * ((n + p < 1184) & (rng.random(len(n)) < 0.5)); a, b = hot1(n >> 5, 37) * pay[:, 10:], hot1(n & 31, 32)
    return {("zeta", x): zeta} | ({("N", x): a[:, :, None] * b[:, None]} if hot else {("A", x): a, ("B", x): b})


def turned(x, a, b, s1, s2, full):
    s, I = {"w": s2, "K": s1[:3], "F": s1[3:]}[x], b.shape[1]
    R = a @ np.array([np.concatenate([s[h * I // 256], -s[h * I // 256]])[h * I % 256:][:256] for h in range(a.shape[1])]) % p
    ext = np.concatenate([-R, R], 1)
    return ("S", sum(b[:, i:i + 1] * ext[:, 256 + i - np.arange(256)] for i in range(I)) % p) if full else ("R", R)
