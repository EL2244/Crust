"""Public parts of rime_earned_inputs.py: rows, dealt keys, the rule for offsets, challenges and Combine, for ML-DSA-65 and ML-DSA-87."""
import hashlib
from copy import copy
from functools import lru_cache
from itertools import combinations
from math import ceil, exp, log, pi, sqrt

import numpy as np
from numba import njit
from scipy.special import ndtr

from _inputs_kit import H, flow
from _rime_capped_parts import CELL, ML, Q, mat_vec, round_all, scores, times, turn, weigh
from _rime_levers_basis import along, factor, level, mix, nearest
from rime_levers_centred_toy import RHO, W, load, sums

Z, STEPS = ML.ZETAS, [n for n in range(8, 200) if CELL % n == 0]
TWIST = np.exp(1j * np.pi * np.arange(256) / 256)
ONE = np.eye(1, 256, dtype=np.int64)[0]
def num(b): return int.from_bytes(b[:4], "little")
def values(mod, count, *label): return np.frombuffer(flow(4 * count, label), np.uint32).astype(np.int64) % mod
def centre(x, m): return (x + m // 2) % m - m // 2
def size(count, mod): return ceil(count * log(mod, 2) / 8)
def ripple(var, n): return 2 * exp(-2 * pi ** 2 * var * (n / CELL) ** 2)


# number: form, format, T, N; summed widths (first, coarse, fine, row 0); places refined in a row; widths of the key; untested share; M; K, D, cap; pick g, k; centrings
ROWS = {1: ("earned", 65, 5, 5, (112000, 38000, 17000, 60000), 34, (5.19, 1.721), 0, 1.28, 3, 3, 12, (5, 4), 8),
        2: ("earned", 65, 3, 5, (112000, 36000, 16000, 55000), 26, (5.19, 1.721), 0, 1.30, 2, 3, 12, (5, 4), 8),
        3: ("earned", 87, 5, 5, (106000, 36000, 16000, 55000), 34, (1.0, 0.663), 0, 1.15, 2, 2, 8, (8, 7), 8),
        4: ("earned", 87, 3, 5, (106000, 34000, 15000, 55000), 27, (0.7, 0.45), 0, 1.12, 1, 1, 4, (1, 1), 8),
        5: ("earned", 87, 17, 17, (118000, 42000, 20000, 65000), 41, (1.0, 0.663), 0, 1.216, 13, 27, 216, (8, 7), 8),
        6: ("earned", 87, 17, 17, (115000, 42000, 18000, 65000), 41, (0.7, 0.45), 0, 1.152, 5, 10, 80, (8, 7), 8),
        7: ("earned", 87, 7, 10, (112000, 38000, 17000, 60000), 34, (1.0, 0.663), 0, 1.22, 2, 4, 32, (8, 7), 8),
        11: ("earned", 65, 5, 5, (112000, 36000, 16000, 55000), 34, (5.19, 1.721), 0, 1.28, 8, 8, 32, (5, 4), 1),      # rows 11 to 17 serve the plays
        12: ("earned", 65, 5, 5, (112000, 36000, 16000, 55000), 34, (5.19, 1.721), 0, 1.28, 8, 1, 24, (5, 4), 1),
        13: ("counts", 65, 5, 5, (112000, 36000, 16000, 55000), 34, (40.0, 8.0), 1, 1.0, 8, 1, 24, (1, 1), 1),
        14: ("earned", 87, 3, 5, (106000, 34000, 15000, 55000), 27, (1.0, 0.663), 0, 1.28, 8, 2, 24, (5, 4), 1),
        15: ("earned", 87, 17, 17, (115000, 40000, 18000, 60000), 41, (0.7, 0.45), 0, 1.152, 4, 2, 16, (1, 1), 1),
        16: ("earned", 65, 5, 5, (112000, 36000, 16000, 55000), 34, (5.19, 1.721), 0, 1.28, 12, 2, 24, (5, 4), 1),
        17: ("earned", 87, 3, 5, (106000, 34000, 15000, 55000), 27, (1.0, 0.663), 0, 1.28, 8, 2, 24, (5, 4), 1),
        18: ("earned", 87, 5, 5, (106000, 36000, 16000, 55000), 34, (1.0, 0.663), 0, 1.15, 2, 2, 8, (8, 7), 8),
        19: ("earned", 65, 5, 5, (112000, 38000, 17000, 60000), 34, (5.19, 1.721), 0, 1.28, 3, 3, 12, (5, 4), 8)}
LISTED = {17: 2}      # rows on listed sets, with the most sets that may hold one party
STRICT = {18: (4.5, 1.0, 1024), 19: (4.5, 1.0, 1024)}      # rows on the filter and the list of subsets of the priced rows


@njit
def nonces(seed, count, ahat, zetas, v1, va, vw, step, step0, most, most0):
    np.random.seed(seed)
    y, u = np.empty((count, 256 * ahat.shape[1]), np.int64), np.empty((count, 256 * ahat.shape[0]), np.int64)
    k, e = np.empty_like(u), np.empty_like(u)
    for j in range(count):
        while True:
            for i in range(y.shape[1]):
                y[j, i] = int(np.rint(np.random.normal() * sqrt(v1)))
            u[j] = mat_vec(ahat, y[j], zetas)
            if round_all(u[j, :256], vw, step0, most0, True, k[j, :256], e[j, :256]) and round_all(u[j, 256:], va, step, most, True, k[j, 256:], e[j, 256:]):
                break
    return y, u, k, e


@lru_cache(None)
def basis():
    """The stored basis for polynomial 0, and its short vector. ExpandA gives both formats one entry (0, 0)."""
    B = load()
    L, q_ = factor(B * W)
    few = np.stack([B[i] - mix(nearest(L, L[i].copy(), i), B) for i in range(1, 80)])
    loose = np.concatenate([np.zeros(256, bool), (B[~B[:, :256].any(1), 256:] != 0).any(0)])
    norm = ((few * W)[:, ~loose] ** 2).sum(1) + 1e9 * ~few[:, :256].any(1)
    return L, np.ascontiguousarray(q_[256:] * W[256:, None]), np.ascontiguousarray(B[:, :256]), few[norm.argmin(), :256]


def true_file(): return dict(centred=True, v=basis()[3])


class Row:
    def __init__(r, number):
        r.form, fm, r.T, r.N, (s1, sa, sb, sw), r.m, r.dev, r.ups, r.M, r.K, r.D, r.cap, r.pick, r.centres = ROWS[number]
        r.ps = ps = ML.SETS[fm]
        r.Q = 4      # for the counted form alone
        r.number, r.n1, r.n2, r.widths, r.nb = number, ps.n1, ps.n2, (sw, sa, sb), (ps.k - 1) * r.m
        r.v1, r.va, r.vb, r.vw = (x * x / r.T for x in (s1, sa, sb, sw))
        n0, n = (next(x for x in STEPS if c * ripple(v, x) <= b) for c, v, b in ((256, r.vw, .25), (r.n2 - 256, r.va, 1.5)))
        v2 = r.vb * (r.va - r.vb) / r.va
        r.r = next(x for x in range(2, 9) if CELL % (n * x) == 0 and r.nb * ripple(v2, n * x) <= (.25 if 10 < number < 18 or number > 30 else .02 / r.T) or x == 8)
        r.n, r.nd = np.repeat([n0, n], [256, r.n2 - 256]), ceil(9.2 * sqrt(sa * sa - sb * sb) * n * r.r / CELL)
        r.step, r.fine, w = CELL // r.n, CELL // n // r.r, np.empty(17)
        r.most, r.most0, r.most2 = (weigh(9.0 * s, v, s, w)[1] for s, v in ((r.step[-1], r.va), (r.step[0], r.vw), (r.fine, v2)))
        score, r.far = scores(sa, sb, r.nb * 1.2 * 1280 / (r.n2 - 256), n)
        r.J, r.score = 512 * r.centres, np.tile(score, 18).astype(np.int32)
        r.s0 = level(score, 4 / r.J, r.n2 - 256)
        r.bits, r.resp = size(256, 16 * n0) + size(r.n2 - 256, 16 * n), r.n1 * (19 if r.N == r.T else 20) // 8

    def passes(r, c):
        f, tau = abs(np.fft.ifft(c * TWIST)[:128] * 256) ** 2, r.ps.tau - 1
        peak, spread = STRICT.get(r.number, (10 * r.ps.tau / tau, 1.3))[:2]
        return ((f - tau) ** 2).mean() <= (spread * tau) ** 2 and f.max() <= peak * tau

    def moves(r):
        """The list of candidates, as sets of ranks among the places nearest an edge."""
        if r.number in STRICT:
            from _rime_earned import SUBSETS
            return SUBSETS[:STRICT[r.number][2]]
        return [[b for b in range(8) if n >> b & 1] for n in range(256)]


row = lru_cache(None)(Row)


class Key:
    """A dealt key. store[i] is what party i keeps: its piece, or its pieces, the estimates of its groups and its pair keys. All other fields are public."""

    def __init__(k, number, name=0, sets=None):
        k.row = r = row(number)
        k.ahat, k.dev, k.m0 = ML.expand_a(r.ps, RHO), np.repeat(r.dev, [r.n1, r.n2]), 1
        dev = k.dev
        draw = lambda var, *label: np.rint(1024 * sqrt(var) * dev * np.random.default_rng(num(H(number, name, label))).normal(size=len(dev))).astype(np.int64)
        if r.N == r.T:
            k.store = [dict(x=draw(1, "piece", i)) for i in range(r.T)]
            s = sum(x["x"] >> 10 for x in k.store)
        else:
            from rime_capped_any import sharing
            from rime_capped_any_toy import weights
            k.m0, gam, v = sharing(r.T, r.N)
            k.w, piece = weights(r.T, r.N), {U: draw(gam, "piece", U) for U in combinations(range(r.N), r.T - 1)}
            est = {G: draw(v[g], "noise", G) + sum(x for U, x in piece.items() if not set(U) & set(G)) for g in v for G in combinations(range(r.N), g)}
            k.store = [dict(pieces={U: x for U, x in piece.items() if i not in U}, est={G: e for G, e in est.items() if i in G},
                            pair={l: H("pair", number, name, min(i, l), max(i, l)) for l in range(r.N)}) for i in range(r.N)]
            s = sum(x + 512 >> 10 for x in piece.values())
        for i, x in enumerate(k.store):
            x["own"] = H("own", number, name, i)
        k.t1, k.t0 = ML.power2round((mat_vec(k.ahat, s[:r.n1], Z) + s[r.n1:]) % Q)
        k.pk, k.desc = ML.pk_encode(RHO, k.t1), dict(form=r.form, row=number, T=r.T, N=r.N, **(dict(sets=sets) if sets else {}))
        k.gid, k.a1, k.base, k.memo = H("gid", k.desc, k.pk), ML.columns(k.ahat)[1], -(k.t1 << 13) % Q, {}

    def under(k, desc, gid):
        """The same key as a process reads it under this description and identifier."""
        if (desc, gid) == (k.desc, k.gid):
            return k
        x = copy(k)
        x.desc, x.gid, x.row, x.memo = desc, gid, row(desc["row"]), {}
        return x

    def once(k, f, *a):
        """A function of public values, kept so that the parties of a toy do not compute it again."""
        name = H(f.__name__, a)
        if name not in k.memo:
            if len(k.memo) > 600:
                k.memo.clear()
            k.memo[name] = f(*a)
        return k.memo[name]

    def image(k, x): return mat_vec(k.ahat, x % Q, Z)
    def mu(k, ctx, msg): return hashlib.shake_256(hashlib.shake_256(k.pk).digest(64) + bytes([0, len(ctx) % 256]) + ctx + msg).digest(64)
    def pads(k, which, l, sd): return k.once(k._pads, which, l, sd)
    def _pads(k, which, l, sd):
        r = k.row
        if which == 1:
            return values(1 << 32, r.n2 * r.K, "low", k.gid, l, sd).reshape(r.K, -1) % r.n
        return values(16, r.n2 * r.K, "top", k.gid, l, sd).reshape(r.K, -1), values(r.nd, r.nb * r.K, "fine", k.gid, l, sd).reshape(r.K, -1)
    def padded(k, index, l, sd): return (index + k.pads(1, l, sd[0]) + k.row.n * k.pads(2, l, sd[1])[0]) % (16 * k.row.n)
    def low(k, total, seeds): return (total - sum(k.pads(1, l, x) for l, x in seeds)) % (16 * k.row.n)

    # the program Off: an index names a monomial, added before nearest plane, and a turn of the vector of the file, added after it
    def _turns(k, file):
        v = np.zeros(k.row.n1, np.int64)
        v[:256] = file["v"]
        t = np.stack([turn(k.image(v), a) for a in range(512)]) % Q
        return v, t, np.ascontiguousarray(t[:, 256:]).astype(np.int32)
    def _centred(k, on, low0, i):
        L, to, X, _ = basis()
        u = np.zeros(k.row.n1, np.int64)
        if on:
            u[:256] = mix(nearest(L, along(ML.centred(16 * (low0 * k.row.step[0] + turn(k.a1[:256], i) + k.base[:256]) % Q).astype(float), to), 512), X)
        u[256 + i] = 1
        return u, (k.image(u) + k.base) % Q
    def off(k, file, e, low):
        (u, o), (v, t, _) = k.once(k._centred, file["centred"], low[:256] % k.row.n[0], e // 512), k.once(k._turns, file)
        return u + turn(v, e % 512), (o + t[e % 512]) % Q
    def scored(k, file, low, first=0):
        r, x = k.row, (low % k.row.n).astype(np.uint8)
        return np.concatenate([sums(x[256:], k.once(k._centred, file["centred"], low[:256] % r.n[0], i)[1][256:], k.once(k._turns, file)[2], r.step[-1], r.score) for i in range(first, first + r.centres)])
    def places(k, file, low, e, ties):
        """The score of the index, and the places nearest an edge in each scored row."""
        r = k.row
        x = (low[256:] + (k.off(file, e, low)[1][256:] + r.step[-1] // 2) // r.step[-1]) % r.n[-1]
        return int(r.score[x].sum()), np.sort(np.argsort((r.far[x] * 2 ** 32 + ties[256:]).reshape(-1, 256), axis=1)[:, :r.m] + 256 * np.arange(1, r.ps.k)[:, None], axis=None)
    def ties(k, vw, seeds): return values(2 ** 32, k.row.n2 * k.row.K, "order", vw, seeds).reshape(k.row.K, -1)

    def point(k, file, index, fine, I, e):
        v = index * k.row.step + k.off(file, e, index)[1]
        v[I] += centre(fine, k.row.nd) * k.row.fine
        return v
    def ranked(k, mu, v, I):
        """The first g fit candidates, by the hints that they predict, or None."""
        r, got = k.row, []
        w0, u = (v + CELL // 2) % (Q - 1) // CELL, centre(v % (Q - 1), CELL)
        dev = np.repeat([float(r.widths[0]), float(r.widths[1])], [256, r.n2 - 256])
        dev[I] = r.widths[2]
        near = I[np.argsort(-abs(u[I]), kind="stable")[:16]]
        for n, ranks in enumerate(r.moves()):
            fl, w1 = near[ranks], w0.copy()
            w1[fl] = (w1[fl] + np.where(u[fl] >= 0, 1, -1)) % 16
            ct = hashlib.shake_256(mu + ML.w1_encode(r.ps, w1)).digest(r.ps.ctilde)
            c = ML.sample_in_ball(r.ps, ct)
            if c[0] == 1 and r.passes(c - ONE):
                x = u + times(c - ONE, k.t0)
                x[fl] -= np.where(u[fl] >= 0, CELL, -CELL)
                got.append(((ndtr((x - CELL / 2) / dev) + ndtr((-x - CELL / 2) / dev)).sum(), n, w1, ct, c))
                if len(got) == r.pick[0]:
                    return [x[2:] for x in sorted(got, key=lambda y: y[:2])]
    def picks(k, file, mu, low, fine, seeds, sets, named, live, u):
        """The pick (w1, ctilde, c) of each live attempt, at the rank u[j]."""
        r, p, out = k.row, [k.pads(2, l, x) for l, x in seeds], {}
        index, d = (low - r.n * sum(x[0] for x in p)) % (16 * r.n), fine - sum(x[1] for x in p)
        for j in live:
            got = k.once(k.ranked, mu, k.point(file, index[j], d[j], sets[j], named[j]), sets[j])
            if got:
                out[j] = got[u[j]]
        return out
    def combine(k, w1, ct, c, z):
        ps, x = k.row.ps, (k.image(z) - times(c, k.t1 << 13)) % Q
        h = ML.decompose(ps, x)[0] != w1
        if abs(z).max() < ps.gamma1 - ps.beta and (ML.use_hint(ps, h, x) == w1).all() and h.sum() <= ps.omega:
            return ML.sig_encode(ps, ct, z, h)

    def rest(k, i, S):
        """The vector that party i tests, and the one that it answers with."""
        s, S = k.store[i], set(S)
        if "x" in s:
            return s["x"] / 1024, s["x"] >> 10
        x = sum(x / len(S - set(U)) for U, x in s["pieces"].items()) - sum(e * (k.w.get((len(G), len(set(G) & S) - 1), 0) / 2 ** 16) for G, e in s["est"].items())
        return x / 1024, sum((x + 512 >> 10 for U, x in s["pieces"].items() if min(S - set(U)) == i), np.zeros(len(x), np.int64))


key = lru_cache(None)(Key)
