"""Arithmetic, profiles and the ideal parts for plain_forms_inputs.py: key generation, set-up, adders, the check of a batch and the check by tags."""
import hashlib
from functools import lru_cache
from itertools import combinations
from math import ceil, log2

import numpy as np
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey

import _fips204 as fips
from _fips204 import BETA, G1, G2, Q, centre, high_bits, pack
from _inputs_kit import H, Net, Party, Refused, controls, rising, step

G, B, NZ, NW = 2 * G2, G1 - BETA - 1, 1280, 1536
DEG = 11      # an element of F is 11 residues modulo q
inv = lambda k: pow(int(k), -1, Q)
I8, I16 = inv(8), inv(16)
_F, _I = fips.ntt(np.eye(256, dtype=np.int64)).astype(float), fips.intt(np.eye(256, dtype=np.int64)).astype(float)
_j, _i = np.meshgrid(np.arange(256), np.arange(256))
_AT, _SIGN = (_j - _i) % 256, np.where(_j >= _i, 1.0, -1.0)


def _by(a, M):
    a = a.reshape(-1, 256) % Q
    return (((a & 4095) @ M).astype(np.int64) + (((a >> 12) @ M).astype(np.int64) % Q << 12)) % Q


def times_a(A, v): return _by((A * _by(v, _F) % Q).sum(1) % Q, _I).reshape(-1)
def times_c(c, v): return ((v.reshape(-1, 256) % Q) @ (c[_AT] * _SIGN)).astype(np.int64).reshape(-1) % Q
def gamma(F): return F - (F >> 10)
def larger(x): return np.minimum(x + x // 1023, (1 << 23) - 1)


EXP = [1]
for _ in range(30):
    EXP.append((EXP[-1] << 1) ^ (0b100101 if EXP[-1] & 16 else 0))
LOG = {x: i for i, x in enumerate(EXP)}
MUL = np.array([[EXP[(LOG[a] + LOG[b]) % 31] if a and b else 0 for b in range(32)] for a in range(32)], np.uint8)


@lru_cache(None)
def weight(j, among, at=0, binary=False):
    """The Lagrange weight of j among these points, at this point, modulo q or in GF(32)."""
    w = 1
    for l in among:
        if l != j:
            w = int(MUL[MUL[w, at ^ l], EXP[-LOG[j ^ l] % 31]]) if binary else w * (at - l) * inv(j - l) % Q
    return w


def fit(points, degree, binary=False, at=0):
    """The value at a point of the polynomial through the first degree + 1 points, and whether all points lie on it."""
    first = tuple(points)[:degree + 1]

    def value(x):
        out = 0
        for j in first:
            out = out ^ MUL[weight(j, first, x, True), points[j]] if binary else (out + weight(j, first, x) * points[j]) % Q
        return out
    return value(at), len(points) > degree and all(np.array_equal(value(l), points[l]) for l in points if l not in first)


def draw(key, label, n, mod=Q): return np.random.Generator(np.random.PCG64(int.from_bytes(H(key, label)[:16], "little"))).integers(0, mod, n)
def digits(x, n, top): return isinstance(x, np.ndarray) and x.shape == (n if isinstance(n, tuple) else (n,)) and bool(((0 <= x) & (x < top)).all())
def residues(x, n): return digits(x, n, Q)
def to_bits(x, n): return (x[None] >> np.arange(n)[:, None] & 1).astype(np.uint8)


def challenge(kind, mu, w1):
    """SHAKE256 as in the standard, or another fixed function, which adds the halves of the bytes of mu to the first 128 values of w1."""
    if kind == "stock":
        return fips.challenge(mu, w1)
    m = np.frombuffer(mu, np.uint8).astype(np.int64)
    return hashlib.shake_256(pack(np.concatenate([(w1[:128] + np.stack([m & 15, m >> 4], 1).reshape(-1)) % 16, w1[128:]]), 4)).digest(48)


def ball_bytes(ct):
    s, pos = hashlib.shake_256(ct).digest(8 + 1024), 8
    for i in range(256 - fips.TAU, 256):
        while s[pos] > i:
            pos += 1
        pos += 1
    return pos


def ranges(f, b): return ceil((f + 1) * 2 ** (23 - b) - Q / 2 ** b), f + 1
def span(f, a, bm): return ceil(Q / 2 ** a + (f + 1) * 2 ** (23 - bm) - Q / 2 ** bm + 2) + f
def cut(n, T): return [(i * n // T, (i + 1) * n // T) for i in range(T)]


def low_window(p, rest, w1):
    kp, km = ranges(p["f"], p["bp"])
    return (np.maximum(np.ceil(rest + kp).astype(np.int64) + 16 * BETA, 16 * BETA + 15 * (p["f"] + 1) + 1 - w1),
            np.minimum(np.ceil(rest - km).astype(np.int64) + Q - 16 * BETA, 16 * (G - BETA) - w1))


def band_counts(p):
    kp, km = ranges(p["f"], p["b"])
    lo, hi = low_window(p, np.array([[-1.0], [1.0]]) * Q / 2 ** (p["b2"] + 1), np.arange(16)[None])
    return kp + km + 16 * BETA + span(p["f"], p["a"][0], p["bm"]) - 1, int((Q - hi + lo).max()) + 2 * span(p["f"], p["a"][1], p["bm2"]) - 2


def piece(W):
    """The number a of random bits, the odd part, and the weights of all bits of a piece on W values."""
    a = (W & -W).bit_length() - 1
    odd = W >> a
    n = ceil(log2(odd))
    return a, odd, [1 << i for i in range(n - 1)] + [odd - (1 << n >> 1)] * (n > 0) + [odd << i for i in range(a)]


def profile(kind, f, **kw):
    """omega, ball and hash are those of the standard, but for plays that say so."""
    p = dict(kind=kind, f=f, N=2 * f + 1, b=18 + (f > 1), bp=15 + (f > 2), b2=14, omega=55, ball=256, hash="stock", most=4)
    p.update(dict(T=2 * f + 1, bm=8 + (f + 1) // 2, a=(5, 6), K0=150, rule="plain", line=(1,) * (f + 1), less=0, c0=0, c2=0) if kind == "band" else
             dict(T=f + 1, W=144, I=2, W2=6, I2=3, stages=1, masks="helpers first", joint="panel", kappa=1, anchors=[], blind=2 * f + 1, mixed=False))
    p.update(kw)
    p.setdefault("M", p["N"])
    if kind == "band":
        p.setdefault("bm2", p["bm"] + 1)
        p.setdefault("parts", [cut(NZ, p["T"]), cut(NW, p["T"])])
    else:
        (kp, km), (kp2, km2), P = ranges(f, p["b"]), ranges(f, p["bp"]), p["T"] if p["masks"] == "signers" else f + 1
        p.update(P=P, R=P * (p["W"] - 1) + p["W"] * (p["I"] - 1), R2=P * (p["W2"] - 1) + p["W2"] * (p["I2"] - 1))
        p.update(c0=(8 * p["R"] + 7 * P - kp + km) // 16, c2=(16 * p["R2"] + 15 * P - kp2 + km2) // 32)
    return p


class Key:
    def __init__(k, rng):
        k.rho = rng.bytes(32)
        k.A, k.s1, k.s2 = fips.expand_a(k.rho), rng.integers(-4, 5, NZ), rng.integers(-4, 5, NW)
        k.t = (times_a(k.A, k.s1) + k.s2) % Q
        k.t1, k.t0 = fips.power2round(k.t)
        k.pk = fips.pk_encode(k.rho, k.t1)

    def stock(k, p, mu, y):
        """The loop of FIPS 204 on the nonce y: challenge and response, or None."""
        w = times_a(k.A, y)
        ct = challenge(p["hash"], mu, high_bits(w))
        c = fips.sample_in_ball(ct)
        z, v = y + centre(times_c(c, k.s1)), (w - times_c(c, k.s2)) % Q
        hints = (high_bits((v + times_c(c, k.t0)) % Q) != high_bits(v)).sum()
        fine = -G1 < y.min() and y.max() <= G1 and np.abs(z).max() < G1 - BETA and np.abs(centre(v - G * high_bits(v))).max() < G2 - BETA and hints <= p["omega"] and ball_bytes(ct) <= p["ball"]
        return (ct, z) if fine else None

    def finish(k, p, msg, ct, z, w1):
        """The hints, and whether the verifier accepts. With the hash of the standard this is OpenSSL."""
        r = (times_a(k.A, z) - times_c(fips.sample_in_ball(ct), k.t1 << 13)) % Q
        h = (high_bits(r) != w1).astype(int)
        if h.sum() > fips.OMEGA or np.abs(z).max() >= G1 - BETA:
            return False
        if p["hash"] == "stock":
            try:
                MLDSA65PublicKey.from_public_bytes(k.pk).verify(fips.sig_encode(ct, z.reshape(5, 256), h.reshape(6, 256)), msg)
            except Exception:
                return False
            return True
        r1 = high_bits(r)
        used = np.where(h, (r1 + np.where(centre(r - G * r1) > 0, 1, -1)) % 16, r1)
        return challenge(p["hash"], fips.message_rep(k.pk, msg), used) == ct


class World(Net):
    """The ideal parts. They read what honest parties hand in, and take the values of wires from honest points."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.bad, n.runs, n.items, n.atts, n.calls = set(), {}, {}, {}, {}

    def value(n, run, name, binary=False):
        points, p = {j: h[name] for j, h in run["wires"].items() if j not in n.bad}, run["p"]
        if name[1] in ("piP", "sqP", "zetaP"):
            slots = [fit(points, p["f"] + p["kappa"] - 1, at=-s) for s in range(p["kappa"])]
            return np.stack([x for x, _ in slots], 1).reshape(-1), slots[0][1]
        return fit(points, p["f"], binary)

    def join(n, rid, j, p, prep, plan):
        run = n.runs.setdefault(rid, dict(joined=set(), wires={}, numbers={}, ends={}))
        run["joined"].add(j)
        if j not in n.bad or "p" not in run:
            run.update(p=p, prep=prep, plan=plan)

    def going(n, rid): return set(n.runs[rid]["prep"]) - n.bad <= n.runs[rid]["joined"]

    def enter(n, rid, j, wires, numbers):
        """Points of the wires that adders read, and the numbers of a dealer. A value of a set is taken from an honest holder."""
        run = n.runs[rid]
        run["wires"].setdefault(j, {}).update(wires)
        for name, x in numbers.items():
            if name[-1] != "set" or j not in n.bad:
                run["numbers"][name] = x

    def index(n, run, item, k, b):
        """The sum of the indices. For wide masks (k = 1) the profile names the line, and what its chain gives on zeros: 2a - a + b falls short by 1."""
        line = lambda i: run["p"]["line"][-1 if i == "set" else i] if k == 1 else 1
        return sum(line(name[1]) * (((-gamma(x) % k) << b) + (x >> 23 - b)) for name, x in run["numbers"].items() if name[0] == item) - (run["p"]["less"] if k == 1 else 0)

    def dither(n, run, att, vec, owners): return sum((n.value(run, (att, vec, j), True)[0].astype(np.int64) << np.arange(vec == "u2" and 4 or 3)[:, None]).sum(0) for j in owners)

    def opened(n, rid):
        """The true digits that open: g of new nonces, and the tops of wide masks."""
        run, out = n.runs[rid], {}
        if set(run["prep"]) - n.bad <= run["wires"].keys():
            p = run["p"]
            for item, kind, att, owners in run["plan"]["new"]:
                if kind == "xi":
                    out[item] = ((n.index(run, item, 8, p["b"]) >> p["b"]) + n.dither(run, att, "u", owners)) % 8
                elif kind != "xi2":
                    a, b = (p["a"][0], p["bm"]) if kind == "eta" else (p["a"][1], p["bm2"])
                    out[item] = n.index(run, item, 1, b) % 2 ** b >> b - a
        return out

    def end(n, rid, j, view, claims): n.runs[rid]["ends"][j] = (view, claims)

    def verdict(n, rid, j):
        """Pass needs one view at all honest preparers and true claims. It gives the points of W."""
        run = n.runs[rid]
        if "W" not in run:
            honest = [l for l in run["prep"] if l not in n.bad]
            if not all(l in run["ends"] for l in honest) or len({run["ends"][l][0] for l in honest}) > 1 or not n.holds(rid, run, run["ends"][honest[0]][1]):
                return None
            n.settle(rid, run, run["ends"][honest[0]][1])
        return {a: W[j] for a, W in run["W"].items()}

    def holds(n, rid, run, cl):
        true, val = n.opened(rid), lambda name, binary=False: n.value(run, name, binary)
        good = all(np.array_equal(true[item], x) for item, x in cl["opened"].items())
        good &= all(np.array_equal(val((item, i))[0], gamma(run["numbers"][item, i])) for item, i in cl["ties"])
        for left, right, less, reply in cl["products"]:
            (x, fx), (y, fy), (z, fz) = val(left), val(right), val(less) if less else (0, True)
            good &= fx and fy and fz and np.array_equal((x * y - z) % Q, reply)
        for att, weights, copies in cl["sums"]:
            V = {vec: sum(n.number(run, att, vec, j, weights, copies) for j in run["plan"]["atts"][att]["owners"]) for vec in ("", "2")}
            side, fits = val((att, "side"))
            good &= fits and np.array_equal(side, (V["2"] * I16 - times_a(n.key.A, V[""] * I8 % Q)) % Q)
        return bool(good)

    def number(n, run, att, vec, j, weights, copies=False):
        """u + 8m, or u' + 16m', of one holder, from its bits. copies: the dithers are read on a second input."""
        u = run["numbers"][("copy", att, vec), j] if copies else n.dither(run, att, "u" + vec, [j])
        w = weights.get(vec, [])
        return u + (16 if vec else 8) * (np.array(w)[:, None] * n.value(run, (att, "m" + vec, j), True)[0]).sum(0) if w else u

    def settle(n, rid, run, cl):
        p, run["W"] = run["p"], {}
        for item, kind, att, owners in run["plan"]["new"]:
            n.items[item] = dict(x=n.value(run, (item, "x"))[0], I=n.index(run, item, 16, p["bp"]) if kind == "xi2" else None)
        for a, at in run["plan"]["atts"].items():
            D, g, J = cl["D"][a], cl["g"][a], cl["J"][a]
            I = np.concatenate([n.items[x]["I"] for x in at["blocks"]])
            top = ((((I >> p["bp"] - p["b2"]) + J % 2 ** p["b2"]) >> p["b2"]) + n.dither(run, a, "u2", at["owners"])) % 16
            bits, coef = to_bits(top, 4), n.rng.integers(0, 32, (p["f"], 4, NW)).astype(np.uint8)
            run["W"][a] = {}
            for j in run["prep"]:
                acc = np.zeros_like(bits)
                for c in coef:
                    acc = MUL[j, acc ^ c]
                run["W"][a][j] = acc ^ bits
            V, m0 = sum(n.number(run, a, "", j, cl["weights"]) for j in at["owners"]), n.value(run, (a, "m0"))[0] if (a, "m0") in run["wires"][run["prep"][0]] else 0
            xi = n.items[at["nonce"]]["x"]
            n.atts[rid, a] = dict(top=top, xi=xi, x=(np.concatenate([n.items[x]["x"] for x in at["blocks"]]) + 16 * D) % Q, y=centre(((xi + g - V) * I8 - m0 - G + p.get("c0", 0)) % Q))

    def call(n, name, j, view): n.calls.setdefault(name, {})[j] = view

    def check(n, name, S, j, c, top, low, psi):
        """Step 8 of the functionality, in place of tags."""
        t, seen = n.atts[name], n.calls.get(name, {})
        return all(seen.get(l) == seen[j] for l in S if l not in n.bad) and np.array_equal(top, t["top"]) and \
            np.array_equal(low, (t["x"] - 16 * times_c(c, n.key.s2)) % Q) and np.array_equal(psi, (t["xi"] + 8 * times_c(c, n.key.s1)) % Q)
