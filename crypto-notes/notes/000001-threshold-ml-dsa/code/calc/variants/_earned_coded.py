"""Parts of earned_nearer_shorter_toy.py: grids whose parities lie in a first-order Reed-Muller code, files with several short vectors, and a pick that ranks by admission."""
import hashlib
from functools import lru_cache
from math import ceil, exp, log, log2, pi, sqrt

import numpy as np
from numba import njit
from scipy.special import ndtr

import _earned_shorter_attempt as SA
import _rime_earned as RE
import _rime_earned_lead as lead
import _rime_earned_parties as parties
import _rime_earned_public as public
from _inputs_kit import H, step
from _rime_capped_parts import CELL, ML, Q, mat_vec, pick, scores, times, turn, weigh
from _rime_earned_public import ONE, centre, load, num, size, values
from _rime_levers_basis import level, mix, nearest


@njit
def words(f, at, n):
    """In place: from the weights f[b, i] of parity b at the places at .. at + n - 1 to the weights f[b, at + u] of the words b + <u, i>."""
    h = 1
    while h < n:
        for i in range(at, at + n):
            if (i - at) & h == 0:
                a0, a1, b0, b1 = f[0, i], f[1, i], f[0, i + h], f[1, i + h]
                f[0, i], f[1, i], f[0, i + h], f[1, i + h] = a0 * b0, a1 * b1, a0 * b1, a1 * b0
        h *= 2


@njit
def seed(x): np.random.seed(x)


@njit
def odd(x):
    p = 0
    while x:
        p, x = p ^ 1, x & (x - 1)
    return p


@njit
def round_coded(u, var, step, n, most, keeps, weighs, k, e):
    """Keeps u with the chance prod N / most over blocks of n places. If kept, draws a word for each block and a point of this parity at each place."""
    w, f, unit, keep = np.empty(17), np.zeros((2, len(u))), sqrt(2 * pi * var) / (2 * step), 1.0
    for i in range(len(u)):
        k0, s = weigh(u[i], var, step, w)
        for a in range(17):
            f[(k0 + a) & 1, i] += w[a] / unit
    for at in range(0, len(u), n):
        words(f, at, n)
        keep *= f[:, at:at + n].sum() / (2 * n) / most
    if keeps and keep < np.random.random():
        return False
    for at in range(0, len(u), n):
        c = np.cumsum(f[:, at:at + n].copy().reshape(-1))
        j = np.searchsorted(c, np.random.random() * c[-1]) if weighs else np.random.randint(2 * n)
        for i in range(at, at + n):
            k0, s = weigh(u[i], var, step, w)
            b, s = (j // n) ^ odd(j % n & (i - at)), 0.0
            for a in range(17):
                w[a] *= ((k0 + a) & 1) == b
                s += w[a]
            k[i], g = pick(k0, s, w, step)
            e[i] = g - u[i]
    return True


@njit
def coded(seed, count, ahat, zetas, v1, va, vw, step, step0, most, most0, n, n0, weighs):
    np.random.seed(seed)
    y, u = np.empty((count, 256 * ahat.shape[1]), np.int64), np.empty((count, 256 * ahat.shape[0]), np.int64)
    k, e = np.empty_like(u), np.empty_like(u)
    for j in range(count):
        while True:
            for i in range(y.shape[1]):
                y[j, i] = int(np.rint(np.random.normal() * sqrt(v1)))
            u[j] = mat_vec(ahat, y[j], zetas)
            if round_coded(u[j, :256], vw, step0, n0, most0, True, weighs, k[j, :256], e[j, :256]) and round_coded(u[j, 256:], va, step, n, most, True, weighs, k[j, 256:], e[j, 256:]):
                break
    return y, u, k, e


def word(bits, n): return np.array([bits // n ^ odd(bits % n & i) for i in range(n)])
def syndrome(p, n): return min(int((p ^ word(b, n)).sum()) for b in range(2 * n)) if len(p) == n else [syndrome(p[a:a + n], n) for a in range(0, len(p), n)]


# a row of _rime_earned_public.py; then vectors in the file, the share of pairs that are admitted, and a change that only plays use
MORE = {41: (public.ROWS[18], 4, .9, ""), 42: (public.ROWS[4][:8] + (1.15,) + public.ROWS[4][9:12] + ((8, 7), 8), 4, .9, ""), 43: (public.ROWS[6], 4, .9, ""), 49: (public.ROWS[7], 4, .9, ""),
        44: (public.ROWS[14], 2, .9, ""), 45: (public.ROWS[14], 2, .9, "whole"), 46: (public.ROWS[14], 2, .9, "odd"), 47: (public.ROWS[14], 2, .9, "pads"), 48: (public.ROWS[14], 2, .5, "")}
for number, x in MORE.items():
    public.ROWS[number], public.STRICT[number] = x[0], (4.5, 1.0, 1024)


class Row(public.Row):
    def __init__(r, number):
        super().__init__(number)
        _, r.vectors, r.admit, r.change = MORE[number]
        (sw, sa, sb), codes = r.widths, ("RM(1,5)", "RM(1,6)")
        (_, n0, c0, _), (_, n, c, _) = SA.grid(r.vw, 256, .25, codes), SA.grid(r.va, r.n2 - 256, 1.8, codes)
        n, v2 = 33 if r.change == "odd" else n, r.vb * (r.va - r.vb) / r.va
        r.block0, r.block = SA.CODES[c0][0], SA.CODES[c][0]
        r.most0, r.most = exp(r.block0 * SA.ripple(r.vw, n0, c0)), exp(r.block * SA.ripple(r.va, n, c))
        r.r = next(x for x in range(2, 9) if CELL % (n * x) == 0 and r.nb * public.ripple(v2, n * x) <= .02 / r.T)
        r.n, r.nd = np.repeat([n0, n], [256, r.n2 - 256]), ceil(9.2 * sqrt(sa * sa - sb * sb) * n * r.r / CELL)
        r.step, r.fine = CELL // r.n, CELL // n // r.r
        r.most2 = weigh(9.0 * r.fine, v2, r.fine, np.empty(17))[1]
        score, r.far = scores(sa, sb, r.nb * 1.2 * 1280 / (r.n2 - 256), n)
        if r.change not in ("whole", "odd"):
            score, r.far = np.repeat((score[::2] + score[1::2] + 1) // 2, 2), np.repeat(np.abs(4 * np.arange(n // 2) + 1 - n), 2)
        r.J, r.score = 512 * r.vectors * r.centres, np.tile(score, 18).astype(np.int32)
        r.s0 = level(score, 4 / r.J, r.n2 - 256)
        r.bits = sum(size(a, 8 * x) + ceil(a / b * (log2(b) + 1) / 8) for a, x, b in ((256, n0, r.block0), (r.n2 - 256, n, r.block)))
        a, b = r.n1 * r.dev[0] ** 2 / r.v1, r.dev[1] ** 2 * (256 / r.vw + (r.ps.k - 1) * ((256 - r.m) / r.va + r.m / r.vb))
        r.w1, p = a / (a + b), RE.fit_pool(87, 1, 4.5, 1.0)[2][:300]
        r.omega0 = np.quantile([r.omega(x, np.argsort(np.random.default_rng(i).random((r.ps.k - 1, 256)), axis=1)[:, :r.m]) for i, x in enumerate(p)], r.admit)

    def omega(r, p, I):
        k, l, tau, rb, rw = r.ps.k, r.ps.l, r.ps.tau - 1, r.va / r.vb, r.va / r.vw
        wa = (1 - r.w1) / (tau * ((k - 1) * (256 - r.m + r.m * rb) + 256 * rw))
        return RE.one_omega(p, np.ascontiguousarray(I), wa * (rb - 1), r.m, k, l, tau, r.w1 / (tau * 256 * l), wa, wa * rw, 0.0, 120.0, 0.0, RE.RC.COS)

    def admits(r, c, I): return r.omega((RE.RC.COS @ c) ** 2 + (RE.RC.SIN @ c) ** 2, I.reshape(-1, r.m) % 256) <= r.omega0


@lru_cache(None)
def short(count):
    B, L = load(), public.basis()[0]
    few = np.stack([B[i] - mix(nearest(L, L[i].copy(), i), B) for i in range(1, 80)])
    loose = np.concatenate([np.zeros(256, bool), (B[~B[:, :256].any(1), 256:] != 0).any(0)])
    return few[np.argsort(((few * public.W)[:, ~loose] ** 2).sum(1) + 1e9 * ~few[:, :256].any(1))[:count], :256]


class Key(public.Key):
    def _pads(k, which, l, sd):
        r = k.row
        if which == 2 or r.change == "odd":
            return super()._pads(which, l, sd)
        at = [(a, r.block0 if a < 256 else r.block) for a in range(r.n2) if a % (r.block0 if a < 256 else r.block) == 0]
        bits = values(1 << 16, len(at) * r.K, "word", k.gid, l, sd).reshape(r.K, -1) * (r.change != "pads")
        c = np.array([np.concatenate([word(x % (2 * n), n) for x, (_, n) in zip(y, at)]) for y in bits])
        return 2 * (values(1 << 32, r.n2 * r.K, "low", k.gid, l, sd).reshape(r.K, -1) % (r.n // 2)) + c

    def _turns(k, file):
        v = np.zeros((len(file["v"]), k.row.n1), np.int64)
        v[:, :256] = file["v"]
        t = np.stack([turn(k.image(x), a) for x in v for a in range(512)]) % Q
        return v, t, np.ascontiguousarray(t[:, 256:]).astype(np.int32)

    def off(k, file, e, low):
        v, t, _ = k.once(k._turns, file)
        u, o = k.once(k._centred, file["centred"], low[:256] % k.row.n[0], e // len(t))
        return u + turn(v[e % len(t) // 512], e % 512), (o + t[e % len(t)]) % Q

    def ranked(k, mu, v, I):
        got = super().ranked(mu, v, I)
        return got and sorted(got, key=lambda x: not k.row.admits(x[2] - ONE, I))


row, key = lru_cache(None)(Row), lru_cache(None)(Key)
public.row = row


class Process(parties.Process):
    @step("desc", "pk", "certs", "gid?")
    def recover(s, desc, pk, certs, gid=None):
        s.taken = None
        s.need(even_steps=not (row(desc["row"]).n % 2).any())
        return super().recover(desc=desc, pk=pk, certs=certs)

    @step("gid", "body")
    def file(s, gid, body):
        s.taken = None
        s.base(gid in s.keys and body.keys() == {"centred", "v"} and body["v"].shape[1:] == (256,))
        s.need(vectors_of_the_row=len(body["v"]) == s.keys[gid].row.vectors)
        s.files[s.net.name(s.keys[gid], body)] = gid, body
        return True

    @step("gid")
    def commit(s, gid):
        r = s.keys[gid].row if gid in s.keys else None
        parties.nonces = lambda *a: coded(*a, r.block, r.block0, not s.lax("word by weights"))
        return super().commit(gid=gid)

    @step("cm", "seeds", "named")
    def refine(s, cm, seeds, named):
        s.indices = named
        return super().refine(cm=cm, seeds=seeds, named=named)

    def need(s, **tests):
        if "range" in tests and s.lax("J from the row"):      # the signer then reads J from the file
            st = s.states[s.taken]
            tests["range"] = all(e is None or e < 512 * len(st["file"]["v"]) * st["key"].row.centres for e in s.indices)
        super().need(**tests)

    @step("cm", "seeds", "tags?")
    def sign(s, cm, seeds, tags=None):
        st = s.states.get(cm)
        if st and "mu" in st and s.keeps("admitted"):
            k, was = st["key"], st["live"]
            got = k.picks(st["file"], st["mu"], st["low"], st["fine"], s.net.owned(st["S"], seeds), st["sets"], st["named"], was, s.net.ranks(k, st["last"], seeds)) if len(seeds) == len(st["S"]) else {}
            st["live"] = [j for j in was if j in got and k.row.admits(got[j][2] - ONE, st["sets"][j])]
            if not s.corrupt:
                s.net.tally += np.array([len(got), len(st["live"])])
        return super().sign(cm=cm, seeds=seeds, **({} if tags is None else dict(tags=tags)))


class World(parties.World):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.tally = np.zeros(2, int)

    def unadmitted(n): return any(not g["key"].row.admits(ML.sample_in_ball(g["key"].row.ps, ct) - ONE, n.choice(tk, j) and np.frombuffer(n.choice(tk, j)[0], np.int64)) for tk, j, ct, _, flag, _ in n.tests if flag for g in [n.log[tk]])


parties.Process = Process


class Run(lead.Run):
    def __init__(x, n, P, k, S=None, who="lead", vectors=0):
        lead.true_file = lambda: dict(centred=True, v=short(vectors or k.row.vectors))
        super().__init__(n, P, k, S, who)

    def steer(x, first=0):
        x.vw = x.P[0].states[x.cms[0][0]]["vw"]
        x.low = x.k.low(x.total, x.n.owned(x.S, x.first))
        got = [x.k.scored(x.file, y, first) for y in x.low]
        x.named = [512 * len(x.file["v"]) * first + int(g.argmin()) if g.min() <= x.r.s0 else None for g in got]
        return True


lead.Run = Run
