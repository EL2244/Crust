"""Algebra and world for glaze_centred_inputs.py, the toy on Tables A and B of proofs/glaze-centred.md.

Keys, nonces, scores and responses are numbers. The small form has one polynomial, an ideal image and an ideal rule of steering.
The full form is ML-DSA-65 with SteerC on the file of the specification. Normal draws are rounded floats, the latent is uncut and takes no rotation,
and the key check runs in real numbers. The pool and the argument are ideal.
"""
from itertools import combinations
from math import isqrt, lcm, log, sqrt
from pathlib import Path

from _few import rime
from _inputs_kit import *

ml, st = rime("_mldsa"), rime("_steer")
Q, P1, P, LN2, WIDE, LINK, PS = ml.Q, 1048583, PRIME, 800, 4040, 2, ml.SETS[65]      # the units of a score, the window and the masks of a link
ZERO, COMB, TW, MEMO = bytes(32), (0, 170, 390, 630), np.exp(1j * np.pi * np.arange(256) / 256), {}
REFERENCE = Path(__file__).absolute().parents[3] / "specs" / "reference"
fft = lambda x: np.fft.fft(x * TW.conj())
ifft = lambda x: (np.fft.ifft(x) * TW).real
mid = lambda x, m: (x + m // 2) % m - m // 2
rng = lambda *x: np.random.default_rng(int.from_bytes(flow(16, x), "little"))
scale = lambda T, N: lcm(*range(1, N - T + 2))
inside = lambda row, v: row["level"] <= v % P < row["level"] + WIDE
below = lambda row, v: -P // 4 < mid(v, P) < row["level"]      # the far value of a coin lies half of P from the window
depth = lambda row: (row["K"] - 1).bit_length()


def row(no, T, N, size, dev, B, level, n, K, bits=11, centred=True): return no, dict(no=no, cls=(T, N), size=size, dev=dev, B=B, level=round(level * LN2 / log(2)), n=n, K=K, bits=bits, centred=centred)


wide = lambda size: (40000 * sqrt(size),) * 3
BUILD = dict([row(1, 3, 3, 3, wide(3), 0.0315, 0.75, 6, 4), row(101, 3, 3, 3, wide(3), 0.0280, 0.75, 6, 4, 10, False),      # about half of all pieces fail on row 101
              row(2, 3, 4, 3, wide(3), 0.055, 0.75, 6, 4), row(3, 3, 4, 4, wide(4), 0.045, 0.75, 6, 4), row(103, 3, 4, 4, wide(4), 0.045, 0.75, 6, 4, 10, False),
              row(4, 2, 3, 3, wide(3), 0.040, 0.75, 6, 4), row(5, 2, 3, 2, wide(2), 0.050, 0.75, 6, 4), row(7, 2, 10, 2, wide(2), 0.060, 0.75, 6, 4),
              row(17, 8, 8, 8, (112500, 24000, 50000), 0.0774, 2.102, 12, 8), row(112, 8, 8, 8, (115000, 20500, 20500), 0.0890, 2.41, 13, 12, 10, False),
              row(6, 3, 4, 4, (105000, 22000, 50000), 0.058, 1.1, 9, 3)])      # rows 17 and 112 are those of the specification, and all others serve the toy only
VAR = (7.2 ** 2, 1.475 ** 2)


def kept(name, make):
    if name not in MEMO:
        len(MEMO) < 3000 or MEMO.clear()
        MEMO[name] = make()
    return MEMO[name]


def admissible(c): return 10 ** 4 * (int((ml.times(c, np.concatenate([c[:1], -c[:0:-1]])) ** 2).sum()) - 49 ** 2) <= 4476 ** 2


def tables(file):
    b = np.frombuffer(file, np.uint8).astype(np.int64)
    mu = mid(b[65536:225088:2] + (b[65537:225088:2] << 8), 2 ** 16)
    y = mid(b[225088::3] + (b[225089::3] << 8) + (b[225090::3] << 16), 2 ** 24).reshape(513, 256)
    ends = np.cumsum(np.arange(511, 319, -1))
    return np.stack([b[:65536] & 15, b[:65536] >> 4], 1).reshape(512, 256), np.split(mu, ends[:-1]), y[:512], y[512]


def centre(F, w):
    g = (F[0] @ (((st.phase(PS, w) + 128) >> 8) % 16) + 8) % 16 - 8
    for j in range(191, -1, -1):
        g[j] = mid(g[j] - 16 * (mid(512 * g[j] + F[1][j] @ g[j + 1:] + 4096, 2 ** 32) >> 13), 2 ** 16)
    return mid(g @ F[2], 2 ** 24) >> 4


def steer_full(file, rho, t0, mu, x, row):
    """SteerC of the specification, or Steer if there is no file."""
    A, cell, dev, unit = kept(rho, lambda: ml.expand_a(PS, rho)), (Q - 1) >> row["bits"], row["dev"][1], np.eye(1, 256, dtype=np.int64)[0]
    F, col = file and kept(H(file), lambda: tables(file)), ml.columns(A)
    W, r0, r1 = (cell * x + cell // 2 * row["size"]) % Q, ((isqrt(dev ** 2 + 49 * 2 ** 26 // 12) * 24 // 10 << 16) // Q) >> 4, dev * 24 // 10
    v0 = F[3] if F else unit
    pp, ys, c1 = st.phase(PS, ml.mat_vec(A[:, :1], v0, ml.ZETAS)).reshape(-1, 256), [], []
    for b in range(8):
        V = (W + st.turn(col[1], b)) % Q
        ys.append(centre(F, V[:256]) if F else 0 * unit)
        ph = st.phase(PS, (V + ml.mat_vec(A[:, :1], ys[b], ml.ZETAS)) % Q) if F else st.phase(PS, W) + st.phase(PS, st.turn(col[1], b) % Q)
        c1.append((((ph + 2048 + 8) >> 4) + 128).reshape(-1, 256) % 256)
    b, e = divmod(int(st.least_score(np.stack(c1).astype(np.int32), (((np.concatenate([pp, -pp, pp], 1) + 8) >> 4) % 256).astype(np.int32), r0, 512)), 512)
    U = np.concatenate([ml.centred(ys[b] + st.turn(v0, e)), st.turn(unit, b), np.zeros(768, np.int64)])
    hi, lo = ml.decompose(PS, (W + ml.mat_vec(A, U, ml.ZETAS)) % Q)
    near, best = np.argsort(-abs(lo), kind="stable")[:6], None
    for choice in range(64):
        m = np.zeros(1536, np.int64)
        m[near] = [(choice >> n & 1) * (1 if lo[p] >= 0 else -1) for n, p in enumerate(near)]
        ct = hashlib.shake_256(mu + ml.w1_encode(PS, (hi + m) % 16)).digest(48)
        c = ml.sample_in_ball(PS, ct)
        if admissible(c):
            g = PS.gamma2 - abs(lo - 2 * PS.gamma2 * m + ml.times(c, t0))
            cost = np.maximum(r1 - abs(g), 0) ** 2
            s = int(np.where(g >= 0, cost, 2 * r1 * r1 - cost).sum())
            if best is None or s < best[0]:
                best = (s, dict(U=U, w1=(hi + m) % 16, ct=ct, at=(b, e, choice)))
            if x[0] % 16 == 0:
                break
    return best and best[1]


class Algebra:
    def __init__(a, net, full): a.net, a.full, a.parts, a.n1, a.n2 = net, full, (5, 1, 5) if full else (1, 0, 0), 1280 if full else 256, 1536 if full else 8

    def piece(a, key, var): return np.rint(rng("piece", key).standard_normal(256 * sum(a.parts)) * np.sqrt(np.repeat([var[0], var[1], var[1]], np.array(a.parts) * 256))).astype(np.int64)
    def image(a, rho, x): return (ml.mat_vec(kept(rho, lambda: ml.expand_a(PS, rho)), x[:1280], ml.ZETAS) + x[1280:]) % Q if a.full else rng("image", rho, x).integers(0, Q, 8)
    def public(a, rho, t): return dict(zip(("t1", "t0"), ml.power2round(t)), rho=rho, pk=ml.pk_encode(rho, ml.power2round(t)[0]))
    def pad(a, row, *name): return rng("pad", name).integers(0, 2 ** row["bits"], a.n2)
    def mask(a, key, label, ring): return (rng("mask", key, label).integers(0, a.net.half, (a.n1, 2)) % ring @ [a.net.half % ring, 1]) % ring      # ten bytes for each value
    def ball(a, ct): return a.net.balls.get(ct) if ct in a.net.balls else ml.sample_in_ball(PS, ct)

    def var(a, row):
        d, cell = [x * x / row["size"] - 256 for x in row["dev"]], ((Q - 1) >> row["bits"]) ** 2 / 12
        return np.repeat([d[0], d[2] - cell, d[1] - cell], a.parts)[:, None], max(1200 ** 2 / (d[1] - cell), 32 * 1183 ** 2 / d[0]) if a.full else 0.02

    def check(a, rest, D, row):
        """kappa at the roots, and the verdict."""
        var, om = a.var(row)
        gamma = (abs(fft(rest.reshape(-1, 256) / D)) ** 2 / var).sum(0)
        k2, cap = np.maximum(gamma / (1 - om), 2.0 ** -20), lambda x: 49 * x.mean() + 44.76 * x.std()
        return np.sqrt(k2).tobytes(), bool(cap(k2) <= row["B"] ** 2 and cap(gamma) <= row["B"] ** 2 - 0.016 ** 2 * a.full)

    def latent(a, seed, k): return rng("latent", seed, k).standard_normal(257).tobytes()

    def draws(a, seed, k, row):
        r, var = rng("nonce", seed, k), a.var(row)[0]
        return r.standard_normal((len(var), 256)) * np.sqrt(var), 16 * r.standard_normal((len(var), 256))

    def nonce(a, seed, k, g, e, rho):
        row, x, kappa = e["row"], fft(e["rest"].reshape(-1, 256) / e["D"]), np.frombuffer(e["kappa"])
        (n0, fine), var = a.draws(seed, k, row), a.var(row)[0]
        gamma = np.maximum((abs(x) ** 2 / var).sum(0), 1e-30)
        pull = fft(np.frombuffer(g)[:256]) / kappa - (1 - np.sqrt(np.maximum(1 - gamma / kappa ** 2, 0))) / gamma * (x.conj() * fft(n0) / var).sum(0)
        y = np.rint(n0 + ifft(x * pull) + fine).astype(np.int64).ravel()
        return y, np.minimum(a.image(rho, y), Q - 2) // ((Q - 1) >> row["bits"])

    def steer(a, tab, mu, x, row):
        def small():
            return next((dict(ct=ct) for n in range(64) for ct in [flow(48, tab["sn"], tab["pk"], mu, x, n)] if admissible(ml.sample_in_ball(PS, ct))), None)
        return kept(H(tab["sn"], tab["pk"], tab["t0"], mu, x, row), lambda: steer_full(tab["file"], tab["rho"], tab["t0"], mu, x, row) if a.full else small())

    def score(a, g, c, kappa, row):
        """The score in units, or None if the length of kappa c passes B."""
        g, kc = np.frombuffer(g), ifft(np.frombuffer(kappa) * fft(c))
        room = row["B"] ** 2 - kc @ kc
        return None if room < 0 else round((-(kc @ g[:256]) - sqrt(room) * g[256] - row["B"] ** 2 / 2) * LN2 / log(2))

    def respond(a, y, c, share, D, ring, first=None):
        """The response with no mask. first names a ring in which the share is divided before."""
        m = first or ring
        return (y[:a.n1] + ml.times(c, share[:a.n1] % m * pow(D, -1, m) % m)) % ring


class World(Net):
    def __init__(n, seed=0, drop=(), full=False):
        super().__init__(seed, drop)
        n.alg, n.log, n.proved, n.vault, n.balls, n.plant, n.count, n.half = Algebra(n, full), {}, {}, {}, {}, None, 0, 2 ** 40
        n.true, n.checked, n.shares, n.bound, n.answers, n.named, n.approved, n.scores, n.links, n.sent = {}, {}, {}, {}, [], [], set(), [], {}, set()

    def hash(n, *a):
        out = H(*a)
        n.log.setdefault(out, a)
        return out

    def join(n, keys, *label):
        out = flow(32, "join", keys, label)
        n.rule(keys, out)
        return out


class Stop(Exception):
    """A party refused, and the coordinator has no next message."""


def tree(net, leaves, d):
    """The levels of a hash tree of depth d, from the leaves up."""
    out = [list(leaves) + [ZERO] * (2 ** d - len(leaves))]
    while len(out[-1]) > 1:
        out.append([net.hash("node", *out[-1][i:i + 2]) for i in range(0, len(out[-1]), 2)])
    return out


def path(levels, k): return [x[k >> t ^ 1] for t, x in enumerate(levels[:-1])]


def climb(x, k, siblings):
    for t, y in enumerate(siblings):
        x = H("node", y, x) if k >> t & 1 else H("node", x, y)
    return x


def under(net, root, k, d):
    """The vector at place k and depth d under a root, as the log of the hash gives it now."""
    for t in range(d - 1, -1, -1):
        x = net.log.get(root, ("",))
        if x[0] != "node":
            return None
        root = x[1 + (k >> t & 1)]
    x = net.log.get(root, ("",))
    return x[-1] if x[0] == "cells" else None
