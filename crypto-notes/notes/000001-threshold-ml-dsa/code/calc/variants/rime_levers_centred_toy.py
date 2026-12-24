"""A toy of the capped signer with a centred row: all T parties sign, for a stock ML-DSA-65 verifier.

Run: python3 rime_levers_centred_toy.py [T signatures]   (a few minutes);  python3 rime_levers_centred_toy.py make   writes the stored basis again

Polynomial 0 of the commitment has wide noise and a coarser grid, and is never refined. After the positions open, nearest plane on a public basis gives an
offset that moves it to the centres of its cells. An index adds one of a few monomials before this step and a turn of one short vector, found from the basis, after it. One row of rates turns two.
The rest is the toy of rime_capped_toy.py. The basis is stored, since reductions differ between processors.
"""
import hashlib
import sys
from functools import lru_cache
from math import ceil, log, sqrt
from pathlib import Path

import numpy as np
from numba import njit
from scipy.special import ndtr

import rime_capped_toy as toy
from _rime_capped_parts import CELL, ML, Q, fits, mat_vec, round_all, scores, times, turn, weigh
from _rime_levers_basis import along, block, factor, level, lower, mix, nearest, reduce, start

ps, Z, H, num, stream, size = toy.ps, toy.Z, toy.H, toy.num, toy.stream, toy.size
STORE, W = Path(__file__).resolve().parent / "_rime_levers_centred", np.repeat([14 / 2**20, 1 / 2**20], 256)      # STORE is the stem of _rime_levers_centred_x.txt and _rime_levers_centred_wrap.txt
RHO = H("rho", 0, n=32); A00 = block([c[:256] for c in ML.columns(ML.expand_a(ps, RHO))], 256, 256)
def store(B): np.savetxt(f"{STORE}_x.txt", B[:, :256], "%d"); np.savetxt(f"{STORE}_wrap.txt", (B[:, 256:] - ML.centred(-16 * (B[:, :256] % Q @ A00.T % Q))) // Q, "%d")
def make(): store(reduce(reduce(start(A00), W, [(2, 80), (10, 60), (20, 300)]), W, [(30, 400), (36, 200)], seg=60))
def load(): x, wrap = (np.loadtxt(f"{STORE}_{part}.txt", np.int64) for part in ("x", "wrap")); return np.hstack([x, ML.centred(-16 * (x % Q @ A00.T % Q)) + Q * wrap])


@njit
def sums(low, o, turns, step, score):
    """For each turn, the score of the indices low + round(offset / step), where the offset is o + turn in [0, q)."""
    out = np.zeros(len(turns), np.int64)
    for e in range(len(turns)):
        s = 0
        for i in range(len(low)): v = o[i] + turns[e, i]; s += score[low[i] + int((v - 8380417 * (v >= 8380417) + step // 2 + 0.5) / step)]
        out[e] = s
    return out


class Public:
    """The rule: an index is (monomial, turn of the second vector, turn of the first). Scores and sets read polynomials 1 to 5."""
    def __init__(p, B, ahat, sa, sb, m, n, n0, centres=8, second=1):
        p.B, p.ahat, p.n, p.n0, p.m, p.step, p.count, p.centres, p.second = B, ahat, n, n0, m, CELL // n, 5 * m, centres, second
        p.L, q_ = factor(B * W); p.to = np.ascontiguousarray(q_[256:] * W[256:, None]); p.X = np.ascontiguousarray(B[:, :256])
        few = np.stack([B[i] - mix(nearest(p.L, p.L[i].copy(), i), B) for i in range(1, 80)]); loose = np.concatenate([np.zeros(256, bool), (B[~B[:, :256].any(1), 256:] != 0).any(0)]); norm = ((few * W)[:, ~loose] ** 2).sum(1) + 1e9 * ~few[:, :256].any(1)
        p.v = np.zeros((2, 1280), np.int64); p.v[:, :256] = few[np.argsort(norm)[:2], :256]; p.av = [mat_vec(ahat, v, Z) for v in p.v]
        p.a1 = ML.columns(ahat)[1]; p.t0 = np.stack([turn(p.av[0], a) for a in range(512)]); p.t1 = [turn(p.av[1], b) * (second > 1) for b in range(second)]
        p.turns = np.concatenate([((p.t0 + b)[:, 256:] % Q).astype(np.int32) for b in p.t1]); p.J = centres * len(p.turns)
        score, p.far = scores(sa, sb, p.count * 1.2, n); p.score, p.s0 = np.tile(score, 18).astype(np.int32), level(score, 4 / p.J, 1280)
    @lru_cache(4096)
    def centre(p, low0, i):
        pos = np.frombuffer(low0, np.uint8).astype(np.int64) * (CELL // p.n0) + turn(p.a1[:256], i); x = nearest(p.L, along(ML.centred(16 * pos % Q).astype(float), p.to), 512)
        u = np.zeros(1280, np.int64); u[:256] = mix(x, p.X); u[256 + i] = 1
        return u, mat_vec(p.ahat, u, Z)
    def all(p, low, centres): return np.concatenate([sums(low[256:], p.centre(low[:256].tobytes(), i)[1][256:], p.turns, p.step, p.score) for i in centres])
    def steer(p, low, first=0): return first * len(p.turns) + int(p.all(low, range(first, first + p.centres)).argmin())
    def offset(p, e, low):
        (u, o), r = p.centre(low[:256].astype(np.uint8).tobytes(), e // len(p.turns)), e % len(p.turns); a, b = r % 512, r // 512
        return u + turn(p.v[0], a) + turn(p.v[1], b) * (p.second > 1), (o + p.t0[a] + p.t1[b]) % Q
    def places(p, low, e, ties):
        x = (low[256:] + (p.offset(e, low)[1][256:] + p.step // 2) // p.step) % p.n
        if p.score[x].sum() > p.s0: return None
        return np.sort(np.argsort((p.far[x] * 2**32 + ties[256:]).reshape(5, 256), axis=1)[:, :p.m] + 256 * np.arange(1, 6)[:, None], axis=None)


def rate(B, s1, sa, sb, sw, m, n, n0, centres, second, trials, rho=RHO):
    """The chance that the hints fit, exact over the hidden noise; the chance that z fits beside the offset; the rest on polynomial 0 and the offset."""
    rng, pub, out = np.random.default_rng(sa + sb + m), Public(B, ML.expand_a(ps, rho), sa, sb, m, n, n0, centres, second), []; ns = np.repeat([n0, n], [256, 1280])
    for t in range(trials):
        low = rng.integers(0, ns).astype(np.uint8); e = pub.steer(low); I = pub.places(low, e, rng.integers(0, 2**32, 1536))
        if I is None: continue
        u, o = pub.offset(e, low); a, dev = low * (CELL // ns) + o.astype(float), np.repeat([float(sw), float(sa)], [256, 1280]); a[I] += rng.normal(size=len(I)) * sqrt(sa * sa - sb * sb); dev[I] = sb
        a = (a + CELL / 2) % CELL - CELL / 2
        out.append((fits(a + times(ML.sample_in_ball(ps, rng.bytes(48)), rng.integers(-4095, 4097, 1536)), dev), np.prod(ndtr((524092 - u) / s1) - ndtr((-524092 - u) / s1)), (a[:256]**2).mean(), (u[:256]**2.0).mean()))
    out = np.array(out); width = (1536 / ((1280 - 5 * m) / sa**2 + 5 * m / sb**2 + 256 / sw**2)) ** 0.5
    return width, out[:, 0].mean(), out[:, 0].std() / sqrt(len(out)), out[:, 1].mean(), (1 - 2 * ndtr(-524092 / s1)) ** 1280, round(sqrt(out[:, 2].mean()), -2), round(sqrt(out[:, 3].mean()), -2), len(out) / trials


# T: first width, coarse, fine, wide, refined places in a row, steps of a cell (other rows, row 0), ratio of grids, modulus of a refinement, widths left, shares left untested, M, K, slots
ROWS = {9: (124000, 40000, 17000, 60000, 40, 24, 22, 4, 62, (5.19, 1.72), (0.533, 0.334), 1.201, 3, 2),
        13: (127000, 40000, 19000, 60000, 34, 31, 22, 4, 77, (5.28, 1.75), (0.342, 0.226), 1.267, 10, 4),
        17: (127000, 42000, 20000, 60000, 48, 32, 24, 4, 84, (5.19, 1.72), (0.522, 0.358), 1.265, 25, 4)}
@njit
def nonces(seed, count, ahat, zetas, v1, va, vw, step, step0, most, most0):
    np.random.seed(seed); y, u = np.empty((count, 1280), np.int64), np.empty((count, 1536), np.int64); k, e, draws = np.empty_like(u), np.empty_like(u), 0
    for j in range(count):
        while True:
            draws += 1
            for i in range(1280): y[j, i] = int(np.rint(np.random.normal() * sqrt(v1)))
            u[j] = mat_vec(ahat, y[j], zetas)
            if round_all(u[j, :256], vw, step0, most0, True, k[j, :256], e[j, :256]) and round_all(u[j, 256:], va, step, most, True, k[j, 256:], e[j, 256:]): break
    return y, u, k, e, draws


class Group(toy.Group):
    def __init__(g, T, B, rho=RHO, second=1):
        s1, sa, sb, sw, m, n, n0, g.r, g.nd, left, x, g.M, g.K, g.slots = ROWS[T]
        g.T, g.closed, g.v1, g.va, g.vb, g.vw, g.x = T, True, s1 * s1 / T, sa * sa / T, sb * sb / T, sw * sw / T, np.repeat(x, [1280, 1536])
        g.n = np.repeat([n0, n], [256, 1280]); g.step = CELL // g.n; g.fine = CELL // n // g.r; w = np.empty(17); g.most, g.most0 = weigh(9.0 * g.step[-1], g.va, g.step[-1], w)[1], weigh(9.0 * g.step[0], g.vw, g.step[0], w)[1]
        eta = 0.75 * g.vb * (g.va - g.vb) / (g.va - g.vb / 4); g.most2 = weigh(9.0 * g.fine, eta, g.fine, w)[1] * sqrt(g.vb * (g.va - g.vb) / g.va / eta)
        g.ahat = ML.expand_a(ps, rho); g.pub = Public(B, g.ahat, sa, sb, m, n, n0, 8, second); g.nb = g.pub.count; g.bits = size(256, 16 * n0) + size(1280, 16 * n)
        dev = np.repeat(np.array(left) / np.sqrt(1 - np.array(x)), [1280, 1536])
        g.e = [np.rint(1024 * dev * np.random.default_rng(num(H("piece", T, i))).normal(size=2816)).astype(np.int64) for i in range(T)]
        g.t = [(mat_vec(g.ahat, e[:1280] >> 10, Z) + (e[1280:] >> 10)) % Q for e in g.e]
        g.t1, _ = ML.power2round(sum(g.t) % Q); g.pk = ML.pk_encode(rho, g.t1); g.gid = H("group", g.pk, T, hashlib.shake_256(B.tobytes()).digest(64)); g.parties = [Party(g, i) for i in range(T)]
    @lru_cache(64)
    def pads(g, which, i, sd):
        if which == 1: return stream(1 << 32, 1536 * g.K, "pad low", g.gid, i, sd).reshape(g.K, -1) % g.n
        return toy.Group.pads(g, which, i, sd)
    def high(g, index, fine, places, e):
        v = index * g.step + g.pub.offset(e, index % g.n)[1]; v[places] += ((fine + g.nd // 2) % g.nd - g.nd // 2) * g.fine
        return (v + CELL // 2) % (Q - 1) // CELL


class Party(toy.Party):
    def commit(p):
        g = p.g; p.count += 1; p.tk = H("token", g.gid, p.i, H("fresh bytes", p.i, p.count, n=48)); p.sd = [H("seed", w, p.tk, n=48) for w in (1, 2)]
        p.y, p.u, p.k, p.err, n = nonces(num(H("nonce", p.tk)), g.K, g.ahat, Z, g.v1, g.va, g.vw, g.step[-1], g.step[0], g.most, g.most0); p.draws += n
        p.cm = tuple(H("commit", w + 1, g.gid, p.i, s) for w, s in enumerate(p.sd)); p.stage = "open"; p.sent += 128 + g.bits * g.K
        return p.cm, (p.k + g.pads(1, p.i, p.sd[0]) + g.n * g.pads(2, p.i, p.sd[1])[0]) % (16 * g.n)
    def sign(p, sds):
        g = p.g; p.step("sign", "dead"); p.flags = set(); assert len(sds) == g.T and all(H("commit", 2, g.gid, i, s) == p.cms[i][1] for i, s in enumerate(sds))
        p.ch = g.challenges(p.mu, p.low, p.fine, sds, p.sets, p.named, p.live); p.flags, p.used = set(), set(); coin = np.random.default_rng(num(H("coin", p.tk, sds)))
        for j, (w1, ct, c) in p.ch.items():
            var = np.repeat([g.v1, g.vw, g.va], [1280, 256, 1280]); var[1280 + p.sets[j]] = g.vb; y, v = np.concatenate([p.y[j], p.err[j]]), (1 - g.x) * times(c, g.e[p.i]) / 1024
            if log(coin.random()) <= -(y * v / var).sum() - (v * v / var).sum() / 2 - log(g.M): p.flags.add(j)
        p.sent += ceil(g.K / 8); p.stage = "respond"
        return p.flags
    def respond(p, j):
        g = p.g; assert p.stage == "respond" and j in p.flags and j % g.slots not in p.used; p.used.add(j % g.slots); p.sent += 3040
        z = p.y[j] + times(p.ch[j][2], g.e[p.i][:1280] >> 10); assert abs(z).max() < 2**18; return z


def sign(g, msg, L, most=10**9):
    P = g.parties
    for _ in range(most):
        sw, sds, low, named, fines, live, fine = toy.ahead(g); sd2 = [p.reveal(msg, live, fine) for p in P]; good = set.intersection(*[p.sign(sd2) for p in P])
        L["rounds"] += 2; L["live"] += len(P[0].ch); L["pass"] += len(good)
        for j in sorted({j % g.slots: j for j in sorted(good, reverse=True)}.values()):
            z = sum(p.respond(j) for p in P) + g.pub.offset(named[j], low[j] % g.n)[0]; w1, ct, c = P[0].ch[j]; L["rounds"] += 1; L["asked"] += 1
            L["hints"] += (ML.decompose(ps, (mat_vec(g.ahat, z, Z) - times(c, g.t1 << 13)) % Q)[0] != w1)[:256].sum(); sig = toy.combine(g, w1, ct, c, z)
            if sig: return sig
def solve(M, b):
    """M x = b modulo q, for a square M."""
    return _solve(np.ascontiguousarray(np.hstack([M % Q, b[:, None] % Q])))
@njit
def _solve(M):
    n = len(M)
    for i in range(n):
        j = i
        while M[j, i] == 0: j += 1
        for t in range(n + 1): M[i, t], M[j, t] = M[j, t], M[i, t]
        inv, a, e = 1, M[i, i], 8380415
        while e: inv, a, e = inv * a % 8380417 if e & 1 else inv, a * a % 8380417, e >> 1
        M[i] = M[i] * inv % 8380417
        for r in range(n):
            if r != i and M[r, i] != 0: M[r, i:] = (M[r, i:] - M[r, i] * M[i, i:]) % 8380417
    return M[:, n]
def past(B, strict):
    """The coordinator names only indices past J. Does a signature follow?"""
    g = Group(9, B); pub = g.pub; pub.steer = lambda low: Public.steer(pub, low, pub.centres)
    for p in g.parties: p.strict = strict
    return toy.tried(lambda: ML.stock_verify(ps, g.pk, b"", b"m", sign(g, b"m", dict(rounds=0, live=0, asked=0, hints=0, **{"pass": 0}))))
def passing(B):
    """How many indices pass the score in the mean, under 256 x 512 and under J."""
    g = Group(9, B); pub, rng = g.pub, np.random.default_rng(0)
    c = np.mean([pub.all(rng.integers(0, g.n).astype(np.uint8), range(256)) <= pub.s0 for _ in range(4)], 0); return c.sum(), c[:pub.J].sum()
def rounded(B, count=40):
    """How often the score that steers differs from the score on the proof's indices, and how often it would if centre and turn were rounded apart."""
    g = Group(9, B, second=2); pub, rng, out = g.pub, np.random.default_rng(2), []; near = lambda o: (o + pub.step // 2) // pub.step
    for e in rng.integers(0, pub.J, count):
        low = rng.integers(0, g.n).astype(np.uint8); i, r = divmod(int(e), len(pub.turns)); true = pub.score[low[256:] + near(pub.offset(e, low)[1][256:])].sum()
        out.append((pub.all(low, [i])[r] != true, pub.score[(low[256:] + near(pub.centre(low[:256].tobytes(), i)[1][256:]) + near(pub.turns[r])) % pub.n].sum() != true))
    return tuple(np.sum(out, 0))
def chosen_set(B, trials=20):
    """A file that is named after the positions open. A file on a basis may hold an offset that is free in all five polynomials, and one linear system then fixes all 1,280 places that this toy scores.
    A file of the centred rule reaches polynomial 0 only, where one system fixes 256 places. Each case gives the share of the set on 200 chosen places and how often the score passes."""
    g = Group(9, B); rng = np.random.default_rng(1); n, step = g.n[-1], g.step[-1]; pub = g.pub
    M = np.stack([mat_vec(g.ahat, r, Z)[256:] for r in np.eye(1280, dtype=np.int64)], 1); want = np.sort(np.concatenate([256 * r + rng.choice(256, pub.m, replace=False) for r in range(5)]))
    def share(free, at, late):
        low = rng.integers(0, n, 1280); made_for = low if late else rng.integers(0, n, 1280); pin = np.concatenate([want, rng.permutation(np.setdiff1d(np.arange(1280), want))[:free - len(want)]])
        aim = np.where(np.arange(free) < len(want), at, 0); A = M[:, :free]; u = solve(A[pin], (aim - made_for[pin]) * step); x = (low + ((A @ (u % 4096) + (A @ (u >> 12) % Q << 12)) % Q + step // 2) // step) % n
        got = np.argsort((pub.far[x] * 2**32 + rng.integers(0, 2**32, 1280)).reshape(5, 256), axis=1)[:, :pub.m] + 256 * np.arange(5)[:, None]
        return np.isin(got, want).mean(), pub.score[x].sum() <= pub.s0
    many = lambda *a: tuple(np.sum([share(*a) for _ in range(trials)], 0) / (trials, 1))
    return share(1280, n // 2 - 6, True), share(1280, n // 2 - 6, False), many(256, n // 2, True), many(256, 0, True), many(256, 0, False)
def row_refined(B, trials=300):
    """If row 0 were refined too, a file fixed ahead could choose its places: here it puts the last 40 places at edges."""
    rng, n0, hit = np.random.default_rng(3), 24, [0, 0]; far = np.abs(2 * np.arange(n0) - n0); A = A00; L, q_ = factor(B * W); to = np.ascontiguousarray(q_[256:] * W[256:, None])
    for _ in range(trials):
        pos = rng.integers(0, n0, 256) * (CELL // n0)
        for k, push in enumerate((0, CELL // 2)):
            aim = pos.copy(); aim[-40:] -= push; u = mix(nearest(L, along(ML.centred(16 * aim % Q).astype(float), to), 512), B)[:256]
            x = ((pos + A @ (u % Q) % Q + CELL // n0 // 2) // (CELL // n0)) % n0; hit[k] += (np.argsort(far[x] * 2**32 + rng.integers(0, 2**32, 256))[:40] >= 216).mean()
    return hit[0] / trials, hit[1] / trials


if __name__ == "__main__":
    if sys.argv[1:] == ["make"]: make(); sys.exit(0)
    ok, B = [], load()
    def check(name, holds): ok.append(bool(holds)); print("ok  " if holds else "FAIL", name, flush=True)
    g_ = np.diag(lower(B, W)) * 2**20; print("basis: %d rows of length q stay; mean slope %.3f bits per index" % ((g_ > 0.99 * Q).sum(), -np.polyfit(np.arange(40, 440), np.log2(g_[40:440]), 1)[0]))
    print("first, coarse, fine and wide width, refined places, steps of a cell, offsets: harmonic width, rate of hints, error; rate of z with and without the offset; rest on row 0, offset; share with an offset")
    for s1, sa, sb, sw, m, n, n0, c, s, k in ((124000, 40000, 17000, 60000, 40, 24, 22, 8, 1, 100), (127000, 42000, 20000, 60000, 48, 32, 24, 8, 1, 100), (127000, 44000, 19000, 50000, 40, 33, 24, 8, 1, 100), (127000, 44000, 19000, 60000, 40, 33, 24, 8, 1, 100),
                                              (127000, 44000, 19000, 80000, 40, 33, 22, 8, 1, 100), (130000, 46000, 21000, 60000, 48, 33, 24, 8, 1, 100), (130000, 50000, 22000, 60000, 48, 33, 24, 8, 1, 100),
                                              (127000, 44000, 19000, 60000, 40, 33, 24, 8, 16, 40), (127000, 44000, 19000, 60000, 40, 33, 24, 128, 1, 100), (130000, 50000, 22000, 60000, 48, 33, 24, 128, 1, 100)):
        print("  %d, %d, %d, %d, %d, %d and %d, %d x %d: %d, %.2f, %.3f; %.3f, %.3f; %d, %d; %.2f" % (s1, sa, sb, sw, 5 * m, n, n0, c, 512 * s, *rate(B, s1, sa, sb, sw, m, n, n0, c, s, k)), flush=True)
    a, b = (rate(B, 127000, 44000, 19000, 60000, 40, 33, 24, 8, 1, 40, rho)[1] for rho in (RHO, H("rho", 1, n=32)))
    check("hints fit with chance %.2f; with the file of another key %.3f (seen to fail)" % (a, b), a > 0.6 and b < 0.05)
    for T, count in ([(int(sys.argv[1]), int(sys.argv[2]))] if len(sys.argv) > 2 else [(9, 60), (13, 12), (17, 4)]):
        g = Group(T, B); L = dict(rounds=0, live=0, asked=0, hints=0, **{"pass": 0}); good = 0
        for m in range(count): msg = b"message %d" % m; good += ML.stock_verify(ps, g.pk, b"", msg, sign(g, msg, L))
        p = g.parties[0]; per = 224 + g.bits * g.K + size(g.nb * g.K, g.nd) + 2 * ceil(g.K / 8)
        print("%d of %d: %.1f kB, %.1f attempts and %.1f rounds after the message per signature; %d B per attempt; %.2f draws per nonce; live %.3f; all pass %.4f (M^-T %.4f); combined %d of %d; %.2f hints on row 0"
              % (T, T, max(x.sent for x in g.parties) / count / 1e3, p.opened / count, L["rounds"] / count, per / g.K, p.draws / p.opened, L["live"] / p.opened, L["pass"] / L["live"], g.M**-T, count, L["asked"], L["hints"] / L["asked"]), flush=True)
        check("the stock verifier accepts %d of %d" % (good, count), good == count)
    if len(sys.argv) > 2: sys.exit(0 if all(ok) else 1)
    g = Group(9, B, H("rho", 1, n=32)); L = dict(rounds=0, live=0, asked=0, hints=0, **{"pass": 0}); got = sum(sign(g, b"m%d" % m, L, 3) is not None for m in range(12))
    check("under the file of another key %d of %d asked attempts combine, with %.0f hints on row 0 (seen to fail)" % (got, L["asked"], L["hints"] / L["asked"]), got < 0.2 * L["asked"])
    c = rounded(B); check("the score that steers differs from the score on the proof's indices at %d of 40 offsets; with centre and turn rounded apart at %d (seen to fail)" % c, c[0] == 0 and c[1] > 30)
    c = passing(B)
    check("indices past J are refused; with no test of the range a stock verifier accepts a signature on them, and %.0f indices pass the score where J gives %.1f (seen to fail)" % c, past(B, True) is None and past(B, False) and c[0] > 20 * c[1])
    (late, fits1), (early, fits0), edge, centre, ahead = chosen_set(B)
    check("an offset named after Open that is free in all five polynomials, as a file on a basis may hold, gives %.2f of a chosen set (score passes: %s, seen to fail); fixed ahead it gives %.2f (score passes: %s)" % (late, fits1, early, fits0), late == 1 and fits1 and early < 0.2 and not fits0)
    check("a file of the centred rule reaches polynomial 0 only: one system on it puts %.2f of the set on 200 chosen places (score passes %d of 20), or %.2f (passes %d of 20, seen to fail); fixed ahead %.2f (passes %d of 20)" % (*edge, *centre, *ahead),
          edge[0] > .7 and edge[1] == 0 and centre[0] == 0 and centre[1] > 10 and abs(ahead[0] - 40 / 256) < .02 and ahead[1] == 0)
    a, b = row_refined(B)
    check("if row 0 were refined, 40 fixed places would fill %.2f of its set under a true file and %.2f under a hostile one (seen to fail)" % (a, b), a < 0.25 and b > 0.8)
    print("%d of %d checks hold" % (sum(ok), len(ok))); sys.exit(0 if all(ok) else 1)
