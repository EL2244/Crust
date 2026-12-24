"""Fields, the two signing layers, stored rows of chances and caps, and the ideal batch, for the rule of proofs/ranked-pick.md."""
import functools
import hashlib
import importlib
import sys
from pathlib import Path

import numpy as np
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric import mldsa

from _fips204 import intt, ntt
from _inputs_kit import H, Net, Party, Refused, controls, flow, rising, step
from _ranked_pick import bound as least, fit

sys.path.insert(1, str(Path(__file__).resolve().parent.parent / "moulin"))
take = lambda module, names: [getattr(importlib.import_module(module), n) for n in names.split()]
CELL, FILTER, BIG, Q, SETS, STEP, THRESHOLDS, TOP, UNIT, VAR, chain_variance = take("_moulin", "CELL FILTER P Q SETS STEP THRESHOLDS TOP UNIT VAR chain_variance")
Matrix, decompose, encode_signature, expand_a, pack, power2round, rotations = take("_mldsa", "Matrix decompose encode_signature expand_a pack power2round rotations")
Offsets, challenge, rd = take("_pick", "Offsets challenge rd")
centre = lambda x, m: (x + m // 2) % m - m // 2
gen = lambda *a: np.random.default_rng(int.from_bytes(flow(16, "draw", a), "little"))
Y = np.eye(3, dtype=np.int64)


def mul(a, b, p):
    a, b, out = np.asarray(a, np.int64) % p, np.asarray(b, np.int64) % p, 0
    for s in (32, 16, 0) if p > 2**20 else (0,):
        out = ((out << 16) + a * (b >> s & 65535)) % p
    return out


def fmul(x, y, p):
    """Products in F_p[Y]/(Y^3 - 7), on the last axis."""
    m = lambda i, j: mul(np.asarray(x)[..., i], np.asarray(y)[..., j], p)
    return np.stack([m(0, 0) + 7 * (m(1, 2) + m(2, 1)), m(0, 1) + m(1, 0) + 7 * m(2, 2), m(0, 2) + m(1, 1) + m(2, 0)], -1) % p


def solve(M, b, p):
    """One solution x of M x = b modulo p, for columns b, or None."""
    A, rows, piv = [[int(x) % p for x in r] + [int(x) % p for x in s] for r, s in zip(M, b)], len(M), []
    for c in range(len(M[0])):
        r = next((r for r in range(len(piv), rows) if A[r][c]), None)
        if r is not None:
            n, inv = len(piv), pow(A[r][c], -1, p)
            A[r], A[n] = A[n], [x * inv % p for x in A[r]]
            A = [s if t == n else [(x - s[c] * y) % p for x, y in zip(s, A[n])] for t, s in enumerate(A)]
            piv.append(c)
    if any(any(r) for r in A[len(piv):]):
        return None
    x = np.zeros((len(M[0]), len(b[0])), np.int64)
    for n, c in enumerate(piv):
        x[c] = A[n][len(M[0]):]
    return x


def fdiv(a, b, p):
    x = solve(fmul(b, Y, p).T, np.reshape(a, (3, 1)), p)
    return None if x is None else x[:, 0]


@functools.lru_cache(None)
def extension(rows, p):
    """Row j - 1 gives the value at j of the polynomial that takes six coordinates at 1 to 6."""
    out = np.ones((rows, 6), object)
    for j in range(1, rows + 1):
        for a in range(1, 7):
            for b in set(range(1, 7)) - {a}:
                out[j - 1, a - 1] = out[j - 1, a - 1] * (j - b) * pow(a - b, -1, p) % p
    return out.astype(np.int64)


powers = functools.lru_cache(None)(lambda n, rows, p: np.array([[pow(j, i, p) for j in range(1, rows + 1)] for i in range(n)], np.int64))
ext = lambda x, rows, p: mul(extension(rows, p), np.reshape(x, (-1, 1, 6)), p).sum(-1) % p
words = lambda m, n, *a: (np.frombuffer(flow(8 * n, a), np.uint64) % np.uint64(m)).astype(np.int64)
thresholds = lambda var: tuple(int(2**46 / (1 + np.exp(2.0**(31 + i) / (6 * var))) + .5) for i in range(11)) + tuple(
    int(2**46 * t / (1 + w + w * w) + .5) for w in [np.exp(-2.0**42 / (6 * var))] for t in (w + w * w, w * w))
bound = lambda g1: np.ceil(least(g1) * 1e8) / 1e8
fitted = functools.lru_cache(None)(lambda g1, J: np.rint(fit(least(g1), J)[1] / least(g1) * 200) * bound(g1) / 200)
DITHERS = {4: ((20, 715 << 44), (19, 1091 << 41)), 5: SETS["small"]["dither"], 6: SETS["large"]["dither"]}


def row(J, g1=5, file=False, spares=2, caps=None):
    """A stored row: chances of 14 bits, Z, thresholds and window."""
    e = np.exp(fitted(g1, J) if caps is None else caps)
    Z = e.sum() * (1 + J / 2**14)
    n = np.ceil(2**14 * e / Z).astype(int)
    n[0] += 2**14 - n.sum()
    out = dict(J=J, g1=g1, file=file, spares=spares, chances=tuple(map(int, n)), Z=float(Z), th=THRESHOLDS)
    return out | dict(window=(4 * STEP, TOP - max(caps_of(out)) - int(16.8 * bound(g1) * UNIT) - 1))


caps_of = lambda r: [int(round(UNIT * np.log(r["Z"] * n / 2**14))) for n in r["chances"]]


class Real:
    """The signing layer on a dealt ML-DSA-65 key."""
    p, q, cells, bits, width, length = BIG, Q, 120, 44, 768, 1280

    def __init__(L, seed):
        g = np.random.default_rng(seed)
        L.s, rho = g.integers(-4, 5, 2816), g.bytes(32)
        L.a = expand_a(rho)
        L.A, L.rot = Matrix(L.a), [rotations(x) for x in L.s.reshape(11, 256)]
        L.t1 = power2round((L.A.times(L.s[:1280]) + L.s[1280:]) % Q)[0]
        L.pk, L.s1 = rho + pack(L.t1, 10), L.s[:1280]
        auto = [r.T @ x for r, x in zip(L.rot, L.s.reshape(11, 256))]
        L.gamma = (sum(auto[:5]) + 16 * sum(auto[5:]))[:128]
        assert L.gamma[0] <= SETS["small"]["caps"][0] and (L.gamma[1:] ** 2).sum() <= SETS["small"]["caps"][1]
        L.column = np.concatenate([rotations(centre(L.a[r, 0], Q)) for r in range(6)])
        L.second = np.concatenate([rotations(L.a[r, 1]) for r in range(6)]).T[:16]
        L.plain = (np.eye(256, dtype=np.int64)[0], np.zeros(256, np.int64))

    def mu(L, m): return hashlib.shake_256(hashlib.shake_256(L.pk).digest(64) + m).digest(64)
    def times(L, c, v): return np.concatenate([rotations(x) @ c for x in centre(v, Q).reshape(-1, 256)]) % Q
    def cell(L, r): return r >> 37
    def caps(L, r): return caps_of(r)
    def scales(L, r): return np.repeat((r["g1"], 4 * r["g1"]), (1280, 1536))

    def nonce(L, g, r):
        """The nonce, and the values that the test row carries: u and Gamma."""
        x = np.rint(g.normal(0, VAR ** .5, 2816)).astype(np.int64)
        u = sum(m.T @ y for m, y in zip(L.rot, (L.scales(r) * x).reshape(11, 256)))
        return x % BIG, np.r_[u, r["g1"] ** 2 * L.gamma] % BIG

    def noise(L, g, r):
        u, th = g.integers(0, 2**46, 12), r["th"]
        return sum(int(u[i] < th[i]) << 31 + i for i in range(11)) + (int(u[11] < th[11]) + int(u[11] < th[12]) << 42) + int(g.integers(0, 2**31, 4).sum())

    def lift(L, x, g, r):
        width = np.repeat([float(chain_variance(*d)) ** .5 for d in DITHERS[r["g1"]]], (1280, 1536))
        e = np.rint(g.normal(0, width)).astype(np.int64) + g.integers(-64, 64, 2816)
        y = (e + centre(-mul(Q, mul((BIG - 1) // (2 * Q * L.scales(r)), x, BIG), BIG) - e, BIG)) % Q
        w = rd((L.A.times(y[:1280]) + y[1280:]) % Q)
        return y[:1280], w[0::2] + (w[1::2] << 21)

    @functools.lru_cache(2)
    def turned(L, v0):
        first = (L.column @ rotations(np.frombuffer(v0, np.int64))).T
        return np.ascontiguousarray(rd(np.concatenate([first, -first]) % Q).astype(np.uint16))

    @functools.lru_cache(4)
    def offsets(L, file):
        """The offsets of block sessions for a file with empty tables, so that the centring term is zero."""
        v0, v1 = (np.frombuffer(file, np.int8).astype(np.int64).reshape(2, 256)) if file else L.plain
        o = Offsets.__new__(Offsets)
        o.first14, o.second14 = L.turned(v0.tobytes()), np.ascontiguousarray(rd(((L.column @ rotations(v1)[:, :16]).T + L.second) % Q).astype(np.uint16))
        return o, lambda k: np.r_[rotations(v0)[:, k % 256] * (1 if k % 512 < 256 else -1) + rotations(v1)[:, k // 512], np.eye(256, dtype=np.int64)[k // 512], np.zeros(768, np.int64)]

    unpack = staticmethod(lambda W: np.stack([W % 2**14, (W >> 21) % 2**14], 1).ravel())

    @functools.lru_cache(64)
    def ranking(L, W, file): return np.argsort(L.offsets(file)[0].scores(L.unpack(np.frombuffer(W, np.int64))), kind="stable")

    def point(L, mu, p, moved):
        low = centre(p, 1024)
        p = p.copy()
        p[moved] += np.where(low[moved] >= 0, 1024, -1024)
        w1, ct, c, auto = challenge(mu, p % 2**14)
        return dict(w1=w1, ct=ct, c=c, passes=(auto[1:] ** 2).sum() <= FILTER, form=-12 * np.r_[c, 49, 2 * auto[1:]] % BIG)

    def points(L, mu, W, r, file, offset=None, moves=None):
        """The offset and the 2J points."""
        k = int(L.ranking(W.tobytes(), file)[0]) if offset is None else offset
        p = L.offsets(file)[0].moved(L.unpack(W), k)
        near = np.argsort(-np.abs(centre(p, 1024)), kind="stable")[:r["J"].bit_length()]
        return k, [L.point(mu, p, list(m)) for m in moves or [near[[b for b in range(len(near)) if t >> b & 1]] for t in range(2 * r["J"])]]

    def admitted(L, v, r):
        lo = np.arange(120) * CELL
        up, dn = (v - lo) % BIG, (v - np.minimum(lo + CELL, BIG) + 1) % BIG
        return (r["window"][0] <= dn) & (dn <= up) & (up < r["window"][1])

    def assemble(L, z, x, o):
        z = centre(z + o, Q)
        h = decompose((L.A.times(z) - L.times(x["c"], L.t1 * 8192 % Q)) % Q)[0] != x["w1"]
        return encode_signature(x["ct"], z, h) if h.sum() <= 55 and np.abs(z).max() < 2**19 - 196 else None

    def verify(L, m, sig):
        try:
            mldsa.MLDSA65PublicKey.from_public_bytes(L.pk).verify(sig, m[2 + m[1]:], m[2:2 + m[1]])
            return True
        except InvalidSignature:
            return False

    def quotient(L, z, c):
        den = ntt(c % Q)
        return np.concatenate([intt(ntt(x) * np.array([pow(int(d), -1, Q) for d in den]) % Q) for x in z.reshape(-1, 256)]) % Q if den.all() else None


class Small:
    """A layer over 13 values, for searches on the hash: cells of one value, and a response of eight values modulo 257."""
    p, q, cells, bits, width, length = 13, 257, 13, 4, 3, 8
    ROW = dict(J=4, spares=6, file=False, chances=(2**13, 2**12, 2**11, 2**11))

    def __init__(L): L.s1 = np.arange(1, 9)
    def mu(L, m): return H("mu", m)
    def times(L, c, v): return (c[0] + 13 * c[1] + 1) * v % 257
    def cell(L, r): return r
    def caps(L, r): return [3, 2, 1, 0]
    def nonce(L, g, r): return g.integers(0, 13, 3), g.integers(0, 13, 4)
    def noise(L, g, r): return int(g.integers(0, 9))
    def lift(L, x, g, r): return g.integers(0, 257, 8), x
    def points(L, mu, W, r, file, offset=None, moves=None): return 0, [dict(c=c, ct=c.tobytes(), form=c, passes=True) for t in range(8) for c in [words(13, 4, mu, W, t)]]
    def admitted(L, v, r): return ((v - np.arange(13)) % 13 >= 1) & ((v - np.arange(13)) % 13 < 8)


def misfit(r, g, apart=False):
    """The largest change of (chance of k) / e^score over scores that the proof covers, for fixed opened values. It is computed from the row's constants and the cells modulo P."""
    J, B, th, L = r["J"], bound(r["g1"]) * UNIT, np.array(r["th"]) / 2**46, Real.__new__(Real)
    G = np.arange(3 * 2**11)
    mass = np.array([1 - th[11], th[11] - th[12], th[12]])[G >> 11] * np.prod([np.where(G >> i & 1, th[i], 1 - th[i]) for i in range(11)], 0)
    below, spline = np.r_[0, np.cumsum(mass)], lambda t: sum((-1) ** j * (1, 4, 6, 4)[j] * max(t - j, 0) ** 4 for j in range(4)) / 24
    cdf = lambda x: below[min(max(int(x // STEP) - 3, 0), len(G))] + sum(mass[n] * spline(x / STEP - n) for n in range(max(int(x // STEP) - 3, 0), min(int(x // STEP) + 1, len(G))))
    n, top, worst = np.array(r["chances"]) / 2**14, fitted(r["g1"], J) * UNIT - 1, 0
    n[-1] += 1 - n.sum()                                                     # the last rank takes what the comparisons leave
    scores = [np.zeros(J), np.full(J, -16.8 * B), top, top[::-1], g.normal(0, B, J)]
    for edge in (r["window"][0] + CELL - 1, r["window"][1] - 1, None):
        v = [(int(g.integers(119)) * CELL + edge) % BIG if edge else int(g.integers(BIG)) for _ in range(J)]
        ends = [((x - np.minimum(lo + CELL, BIG) + 1) % BIG, (x - lo) % BIG + 1) for x in v for lo in [np.flatnonzero(L.admitted(x, r)) * CELL]]
        out = np.zeros((len(scores), J))
        for s, theta in enumerate(scores):
            for i, tau, chance in [(i, t, n[i] * n[l] if apart else n[i]) for i in range(J) for l, t in enumerate(caps_of(r)) if apart or l == i]:
                span = [(a.min() - t + tau, b.max() - t + tau) for (a, b), t in zip(ends, theta)]
                cut = sorted(x for ab in span for x in ab)
                for a, b in zip(cut, cut[1:]):
                    passing = [k for k, (c, d) in enumerate(span) if c <= a and b <= d]
                    if len(passing) > i:
                        out[s, passing[i]] += chance * (cdf(b) - cdf(a))
            out[s] *= np.exp(-theta / UNIT)
        worst = max(worst, np.abs(out / out[0] - 1).max())
    return worst


class Engine:
    """The ideal batch after its final check and the loading of the key: shares of all rows, by the program that the honest parties formed."""

    def __init__(e, g, L, prog):
        S, r, R, own, p = prog["S"], prog["row"], prog["rows"], prog["own"], L.p
        J, e.true, e.part, first = r["J"], {}, {j: dict(s1=None, attempts={}) for j in S}, {}
        rand, cut = lambda *n: g.integers(0, p, n), np.cumsum(r["chances"])[:-1]

        def split(v, m):
            parts = [g.integers(0, m, np.shape(v)) for _ in S[1:]]
            return [(v - sum(parts)) % m] + parts
        for j, x in zip(S, split(L.s1, L.q)):
            e.part[j]["s1"] = x
        for a in range(prog["na"]):
            x, u = L.nonce(g, r)
            i, cand = int((g.integers(2**14) >= cut).sum()), [int(c) for c in g.integers(0, 2**L.bits, J + r["spares"])]
            masks = [c for c in cand if c < p or "masks under P" not in own][:J]
            if not masks:
                continue
            masks = masks if "own masks" in own else masks[:1] * len(masks)
            E = L.noise(g, r) - L.caps(r)[i if "one rank" in own else int((g.integers(2**14) >= cut).sum())]
            small = {k: np.array([rand(J if second or "own " + name in own else 1, 3) + np.zeros((J, 3), np.int64) for second in (0, 1)]) for k, name in (("phi", "phi"), ("kap", "kappa"))}
            small["kap"][1] = small["kap"][int("two kappas" in own)]
            small["phi"] *= np.array(["mask on the first sum" in own, "mask on the second sum" in own])[:, None, None]
            small = small if "rows of the attempt" in own else first.setdefault("small", small)
            Dr = rand(R if "own release keys" in own else 1, 3) + np.zeros((R, 3), np.int64)
            cells = np.r_[(np.arange(L.cells) == np.array([[L.cell(c)] for c in masks])).ravel(), i + 1].astype(np.int64)
            v = dict(x=x, test=np.r_[u, [(E + c) % p for c in masks]], mw=rand(L.width), cells=cells, rel=ext(small["phi"].transpose(1, 0, 2), R, p).T, D=rand(3), Dc=rand(3),
                     Dw=rand(L.width // 3, 3), Dr=Dr if "release keys of the attempt" in own else first.setdefault("Dr", Dr), **small)
            v |= dict(Mtest=mul(v["test"][:, None], v["D"], p), Mw=mul(v["mw"][:, None], np.repeat(v["Dw"], 3, 0), p), Mcells=mul(cells[:, None], v["Dc"], p),
                      Mphi=fmul(v["kap"], v["phi"], p), Mrel=mul(v["rel"][..., None], v["Dr"][:, None], p))
            for k in v:
                for j, y in zip(S, split(v[k], p)):
                    e.part[j]["attempts"].setdefault(a, dict(n=len(masks), over=[c >= p for c in masks]))[k] = y
            e.true[a] = dict(u=u, E=E, r=masks, i=i)
        e.L, e.row = L, r

    def scores(e, a, live):
        """The values theta_k + E modulo P."""
        return [(int(mul(x["form"], e.true[a]["u"], e.L.p).astype(object).sum()) + e.true[a]["E"]) % e.L.p for x in live]

    def pick(e, a, live):
        """The bits and the pick of a true run on these challenges."""
        t = e.true[a]
        b = [bool(c < e.L.p and e.L.admitted((y + c) % e.L.p, e.row)[e.L.cell(c)]) for y, c in zip(e.scores(a, live), t["r"])]
        return b, next((k for k in range(len(b)) if b[k] and sum(b[:k]) == t["i"]), None)
