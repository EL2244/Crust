"""Rings, the ideal parts and the constants for a toy of unaided Moulin in two rounds."""
import functools
import hashlib
import importlib
import sys
from pathlib import Path

import numpy as np

from _fips204 import intt, ntt
from _inputs_kit import H, Net, Party, Refused, controls, flow, rising, step, xor

sys.path.insert(1, str(Path(__file__).resolve().parent.parent / "moulin"))
take = lambda module, names: [getattr(importlib.import_module(module), n) for n in names.split()]
CELL, P, Q, SETS, VAR, dither_width = take("_moulin", "CELL P Q SETS VAR dither_width")
Matrix, decompose, encode_signature, expand_a, pack, power2round, rotations, sample_in_ball = take("_mldsa", "Matrix decompose encode_signature expand_a pack power2round rotations sample_in_ball")
Offsets, noise, pick, rd = take("_pick", "Offsets noise pick rd")

SET = SETS["small"]
GS, LIFT, DITHER = (np.repeat(x, (1280, 1536)) for x in (SET["g"], SET["lift"], dither_width("small")))
N, P1, P3 = 8192, 2**34 - 143, 2**46 - 1103
PR, QQ, INV1, INV3 = (P1, P3), P1 * P3, pow(P1, -1, P3), pow(P3, -1, P1)
# The row of parameters for three signers. Lengths are log2.
ROW = dict(nu=8, pb=83, ps=(83, 89, 97, 103), G0=6, G1=4, slack=15.1, bb=61, bk=45, km=24.9, kn=26.3, gd=9, tn=28.71, bx=31.29,
           lens=(27.7, 26.1, 10.9, 8.6, 25.1, 13.9, 43.9, 20.5, 10.3))
NU, PB, PS, G0, G1 = (ROW[k] for k in ("nu", "pb", "ps", "G0", "G1"))
M, G2 = PS[0] * PS[1] * PS[2] * PS[3], -(-PS[3] // G1)
ROWS = [(0, g, 0) for g in range(G0)] + [(1, g, c) for g in range(G1) for c in (0, 1)] + [(2, g, c) for g in range(G2) for c in (0, 1)]
KIND, COINS = 6, 32
centre = lambda x, m: (x + m // 2) % m - m // 2
obj = lambda x: np.asarray(x).astype(object)
gen = lambda *a: np.random.default_rng(int.from_bytes(flow(16, "draw", a), "little"))
gauss = lambda g, width, size: np.rint(g.normal(0, width, size)).astype(np.int64)
below = lambda m, size, *a: obj(gen(*a).integers(0, 2**62, size)) * 2**62 % m + obj(gen(1, *a).integers(0, 2**62, size)) % m if m > 2**62 else gen(*a).integers(0, m, size)


def mulmod(a, b, p):
    """Products of residues under 2^46."""
    a, b, out = np.asarray(a, np.int64) % p, np.asarray(b, np.int64) % p, 0
    for s in (32, 16, 0):
        out = ((out << 16) + a * (b >> s & 65535)) % p
    return out


def limbs(x, n, signed=False):
    """The transforms of n limbs of 12 bits."""
    out = []
    for _ in range(n):
        d = (x + 2048 & 4095) - 2048 if signed else x & 4095
        out.append(np.fft.rfft(d.astype(float), 2 * x.shape[-1]))
        x = x - d >> 12
    assert not x.any()
    return out


def join(fa, fx, p):
    """The negacyclic product modulo p from two lists of limbs."""
    out, n = 0, fa[0].shape[-1] - 1
    for s in range(len(fa) + len(fx) - 2, -1, -1):
        c = np.rint(np.fft.irfft(sum(fa[i] * fx[s - i] for i in range(len(fa)) if 0 <= s - i < len(fx)))).astype(np.int64)
        out = ((out << 12) + c[..., :n] - c[..., n:]) % p
    return out


MOD = np.array(PR)[:, None]
res = lambda x: np.asarray(x, np.int64)[None, :] % MOD                    # an element modulo Q is its two residues
big = lambda a: [limbs(a[0], 3), limbs(a[1], 4)]
small = lambda x: limbs(np.asarray(x, np.int64), 3, True)
mul = lambda fa, fx: np.stack([join(fa[i], fx, p) for i, p in enumerate(PR)])
scale = lambda a, k: np.stack([mulmod(a[i], k % p, p) for i, p in enumerate(PR)])
upper = lambda a: mulmod(a[1] - a[0], INV1, P3)                           # the value is a[0] + P1 upper(a)
whole = lambda a: obj(a[0]) + P1 * obj(upper(a))
near0 = lambda a: a[0].astype(float) + float(P1) * centre(upper(a), P3).astype(float)
split = lambda v: np.stack([(v % p).astype(np.int64) for p in PR])


def top(a, bits):
    """The top bits of a value modulo Q, rounded."""
    s, t = 80 - bits, upper(a)
    if s <= 34:
        return (t << 34 - s) + (a[0] - 143 * t + (1 << s - 1) >> s)
    return (t >> s - 34) + (((t & (1 << s - 34) - 1) << 34) + a[0] - 143 * t + (1 << s - 1) >> s)


back = lambda y, bits: scale(res(y), 2 ** (80 - bits))


@functools.lru_cache(None)
def constant(name, i):
    """An element of the reference string, with its transforms."""
    a = np.stack([gen("crs", name, i, p).integers(0, p, N) for p in PR])
    return a, big(a)


def star(x, s):
    """The sum of g x_i s_i^* modulo P over eleven polynomials."""
    s = s.reshape(11, 256)
    conj = np.concatenate([s[:, :1], -s[:, :0:-1]], 1) % P
    fx, fs = limbs(mulmod(x, GS, P).reshape(-1, 11, 256), 4), limbs(conj, 4)
    return join(fx, fs, P).sum(1) % P


def costar(w, s):
    """The weights on x that give the inner product of w with star(x, s)."""
    return mulmod(join(limbs(w[:, None, :] % P, 4), limbs(s.reshape(1, 11, 256) % P, 4), P).reshape(len(w), -1), GS, P)


dot = lambda a, b: int(mulmod(a, b, P).astype(object).sum()) % P
digits = lambda v: (v % PS[0], v // PS[0] % PS[1], v // (PS[0] * PS[1]) % PS[2], v // (PS[0] * PS[1] * PS[2]))


@functools.lru_cache(None)
def bits_of(cell, k0, k1):
    """The bit of each row."""
    lo, hi = SET["window"]
    edge = [(d4 * PS[2] + -(-g * PS[2] // G0)) * PS[0] * PS[1] for d4 in range(PS[3]) for g in range(G0)] + [M]
    e, r0, r1 = int(2 ** ROW["slack"] * P / M) + 1, cell * CELL, min((cell + 1) * CELL, P)
    ok = [lo <= (a * P // M - e - r1 + 1) % P <= (b * P // M + 1 + e - r0) % P < hi for a, b in zip(edge, edge[1:])]
    first, = [i for i in range(len(ok)) if ok[i] and not ok[i - 1]]
    s0, (s2, s1) = first % G0, divmod(first // G0, G1)
    full = lambda g: g != s2 and all(ok[g * G1 * G0:(g + 1) * G1 * G0])
    return tuple((g >= s0) ^ k0 if l == 0 else ((g > s1) + (g == s1) * (c ^ k0)) ^ k1 if l == 1 else full(g) + (g == s2) * (c ^ k1) for l, g, c in ROWS)


class Key:
    """A dealt key, with what all parties expand from rho."""

    def __init__(k, seed):
        g = np.random.default_rng(seed)
        k.s, rho = g.integers(-4, 5, 2816), g.bytes(32)
        a = expand_a(rho)
        k.A, k.offsets = Matrix(a), Offsets(a)
        k.t1, k.t0 = power2round((k.A.times(k.s[:1280]) + k.s[1280:]) % Q)
        k.pk = rho + pack(k.t1, 10)
        auto = [rotations(p).T @ p for p in k.s.reshape(11, 256)]
        k.gamma = (sum(auto[:5]) + 16 * sum(auto[5:]))[:128]
        assert k.gamma[0] <= SET["caps"][0] and (k.gamma[1:] ** 2).sum() <= SET["caps"][1]
        k.K = np.r_[k.s, k.gamma] % P

    def mu(k, m): return hashlib.shake_256(hashlib.shake_256(k.pk).digest(64) + m).digest(64)
    def times(k, c, v): return np.concatenate([rotations(p) @ c for p in v.reshape(-1, 256)])

    def assemble(k, z, chosen):
        """The signature, or None if hints or response do not fit."""
        o, w1, ct, c = chosen[:4]
        z = centre(z + Offsets.vector(o), Q)
        h = decompose((k.A.times(z) - k.times(c, k.t1 * 8192 % Q)) % Q)[0] != w1
        return encode_signature(ct, z, h) if h.sum() <= 55 and np.abs(z).max() < 2**19 - 196 else None


def shares(v, S, m, g):
    parts = {j: g.integers(0, m, np.shape(v)) for j in S[1:]}
    return {S[0]: (v - sum(parts.values())) % m, **parts}


def lagrange(j, S, m):
    out = 1
    for l in S:
        out = out * (l * pow(l - j, -1, m) if l != j else 1) % m
    return out


class Layout:
    """Places of a batch: part by part for u, and one last ciphertext for Gamma, V_0 and the rows."""

    def __init__(L, na):
        L.na, L.last = na, na // 4
        L.u = [(a // 4, 32 * np.arange(256) + NU * (a % 4)) for a in range(na)]
        L.gam, L.v0 = 32 * np.arange(1, 128), 32 * (128 + np.arange(na))
        i = np.arange(na * len(ROWS)).reshape(na, -1)
        L.row = 32 * (i % 256) + NU * (1 + i // 256)
        L.empty = np.ones((L.last + 1, N), bool)
        for t, p in L.u + [(L.last, x) for x in (L.gam, L.v0, L.row.ravel())]:
            L.empty[t, p] = False


class Engine:
    """The ideal part of a batch: the program with true openings, an escrow for the secrets of round 1, the lengths of the nine lists and the key rows."""

    def __init__(e, net, key, S, na, void=()):
        g, e.key, e.S, e.na, e.void, e.held, e.L = np.random.default_rng(net.rng.integers(2**62)), key, S, na, set(void), {}, Layout(na)
        word = lambda b: int(g.integers(2**b))
        e.x, e.E = gauss(g, VAR ** 0.5, (na, 2816)), [noise(word) for _ in range(na)]
        e.r = [next(r for r in iter(lambda: word(44), None) if r < P) for _ in range(na)]
        e.bits = np.array([bits_of(r >> 37, word(1), word(1)) for r in e.r])
        v = dict(m=g.integers(0, P, 2944), vu=g.integers(0, P, (na, 256)), v0=g.integers(0, P, na), vr=g.integers(0, P, e.bits.shape), x=e.x % P, mac=g.integers(1, P, na))
        v["um"] = star(v["x"], v["m"][:2816])
        for k in ("x", "um", "vu"):
            v["mac " + k] = mulmod(v[k], v["mac"][:, None], P)
        e.v, e.part = v, {k: shares(a, S, P, g) for k, a in v.items()}
        e.ties = dict(t0=[(E + r - 588 * 25 * int(v["m"][2816]) - int(a)) % P for E, r, a in zip(e.E, e.r, v["v0"])], tr=((P + PB // 2) // PB * e.bits - v["vr"]) % P)

    def early(e, j): return {k: e.part[k][j] for k in ("m", "vu", "v0", "vr")}
    def late(e, j): return {k: e.part[k][j] for k in e.part if k not in e.early(j)} | e.ties | dict(void=e.void)
    def loaded(e, d): return not ((e.v["m"] + d - e.key.K) % P).any()
    def statistic(e, a, c): cs = e.key.times(c, e.key.s); return (-12 * int((GS * obj(e.x[a]) * cs).sum() + (GS * GS * cs * cs).sum()) + e.E[a]) % P

    def lengths(e, k, at, tk, kc, b, kp, both):
        """log2 of the lengths of the nine lists, on the fields of one party's view and the secrets in escrow."""
        L, ts, G = e.L, sum(h["ts"] for h in e.held.values()), len(k)
        ft, size = small(ts), lambda xs: np.log2(1 + sum(float((np.asarray(x, float) ** 2).sum()) for x in xs)) / 2
        f = [(b[t] - mul(at[t][1], ft)) % MOD for t in range(L.last + 1)]
        at_ = lambda t, p: f[t][:, np.ravel(p)]
        link = lambda F, V, unit: [(centre(P * whole(F) - QQ * obj(np.ravel(V)), P * QQ if both else QQ) * unit // (P * QQ >> 20)).astype(float) / 2**20]
        grid = [(at_(t, p), e.v["vu"][a]) for a, (t, p) in enumerate(L.u)] + [(at_(L.last, L.v0), e.v["v0"])]
        gam = at_(L.last, L.gam)
        kf = [(kc[g][i] - mul(k[i][1], small(e.held[g]["ks"]))) % MOD for g in e.S for i in range(G)]
        te = [near0((tk[i] - mul(k[i][1], ft)) % MOD) for i in range(G)]
        return [size(near0(f[t][:, L.empty[t]]) for t in range(L.last + 1)),
                size(near0(scale(F, M)) / M for F in [F for F, _ in grid] + [gam]),
                size(x for F, V in grid for x in link(F, V, M)),
                size(link(gam, mulmod(e.v["m"][2817:], P - 600, P), M)),
                size(link(at_(L.last, L.row), e.v["vr"], QQ)),
                size([ts] + te + [e.held[g]["ks"] for g in e.S] + [near0(x[:, NU:]) for x in kf]),
                size(centre((kp[g][i][1] + join(limbs(kc[g][i][1], 4), ft, P3)) % P3, P3) for g in e.S for i in range(G)),
                size(near0(x[:, :NU]) / P3 for x in kf),
                size(centre(x[1, :NU], P3) for x in kf)]
