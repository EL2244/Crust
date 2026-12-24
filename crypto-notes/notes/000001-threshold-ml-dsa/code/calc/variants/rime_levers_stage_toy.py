"""A toy of the capped signer for a fixed set with further levers: a third stage, fixed coefficients of the challenge, and a pick among candidates.

Run: python3 rime_levers_stage_toy.py [T signatures [offsets / 512]]
It follows rime_capped_toy.py, at that file's keys and caps. ln M is scaled by the mean shift, so the forms of one size stand at about one level. In three stages the first
refinements travel in the clear, and one round is added ahead of the message. There is no Omega, key check, key generation, exact sampler or refusal by counts.
"""
import hashlib
import sys
from functools import lru_cache
from math import ceil, exp, log, pi, sqrt
from multiprocessing import Pool

import numpy as np
from scipy.special import ndtr

from _rime_capped_parts import CELL, ML, Q, nonces, refine, times, weigh
from _rime_levers_parts import Levels, edge, nearest
from rime_capped_toy import H, ROWS, Z, formed, num, ps, rising, size, spectrum, stream, tried

WIDE = {9: ((44000, 24000, 14000), (300, 102)), 13: ((50000, 26000, 15000), (360, 120)), 17: ((50000, 28000, 16000), (384, 120))}
FORMS = {"two stages": (0, 0, None), "three stages": (1, 0, None), "two, one fixed": (0, 1, None), "two, two fixed": (0, 2, None), "three, two fixed, a pick": (1, 2, True)}
PICK = {9: (8, 7), 13: (5, 4), 17: (5, 4)}      # the number of ranked candidates and of those among which the pick falls
rip = lambda v, n: 2 * exp(-2 * pi**2 * v * (n / CELL) ** 2)
centre = lambda x, m: (x + m // 2) % m - m // 2


class Group:
    def __init__(g, T, form, outer=8, closed=True, hidden=False, rule=True, pick=None, forced=False):
        s1, sa, sb, nb, _, _, _, left, x, M, K, g.slots = ROWS[T]; stage, g.f, on = FORMS[form]; g.pick, g.forced, g.fit = pick or on and PICK[T], forced, {}; w, g.nb = WIDE[T] if stage else ((sa, sb), (nb,))
        g.T, g.closed, g.hidden, g.rule, g.staged, g.v1, g.v, g.x, g.w = T, closed, hidden, rule, stage > 0, s1 * s1 / T, [s * s / T for s in w], np.repeat(x, [1280, 1536]), w
        nu = lambda w, c, t: sqrt(t * ((left[0]**2 * (1 - x[0])) * 1280 / s1**2 + left[1]**2 * (1 - x[1]) * sum((a - b) / s**2 for a, b, s in zip((1536,) + c, c + (0,), w))))
        g.M = exp(log(M) * nu(w, g.nb, 49 - g.f) / nu((sa, sb), (nb,), 49)); g.K = max(g.slots, round(K * (g.M / M) ** T)); low, buf = g.v[-1] / 4, np.empty(17)
        if g.pick and not (g.pick[0] / g.pick[1] <= g.M and g.pick[1] * (g.M - 1) > 1): raise ValueError("the row does not allow this pick")
        g.n = [next(n for n in range(8, 99) if CELL % n == 0 and 1536 * rip(g.v[0], n) <= log(8) and 1536 * rip(g.v[0] - low, n) <= log(16))]; g.nd, g.most = [], [weigh(9.0 * CELL // g.n[0], g.v[0], CELL // g.n[0], buf)[1]]
        for z, c in enumerate(g.nb):
            a, b = g.v[z], g.v[z + 1]; v = (b - low) * (a - b) / (a - low); n = next(n for n in range(2 * g.n[-1], 999, g.n[-1]) if CELL % n == 0 and T * c * rip(v, n) < .04)
            g.n.append(n); g.nd.append(ceil(9 * sqrt(T * (a - b)) * n / CELL)); g.most.append(weigh(9.0 * CELL // n, v, CELL // n, buf)[1] * sqrt(b * (a - b) / a / v))
        g.step = [CELL // n for n in g.n]; rho = H("rho", T, n=32); g.ahat = ML.expand_a(ps, rho); dev = np.repeat(np.array(left) / np.sqrt(1 - np.array(x)), [1280, 1536])
        g.e = [np.rint(1024 * dev * np.random.default_rng(num(H("piece", T, i))).normal(size=2816)).astype(np.int64) for i in range(T)]
        g.t = [(ML.mat_vec(g.ahat, e[:1280] >> 10, Z) + (e[1280:] >> 10)) % Q for e in g.e]; g.t1, g.t0 = ML.power2round(sum(g.t) % Q); g.pk = ML.pk_encode(rho, g.t1); g.gid = H("group", g.pk, T, form)
        g.cf = np.zeros(256, np.int64); g.cf[:g.f] = 1; g.pub = Levels(g.ahat, w, g.nb, g.n[0], outer, g.staged, -times(g.cf, g.t1 << 13) % Q if g.f else None)
        g.parties, g.hashes = [Party(g, i) for i in range(T)], 0
    @lru_cache(64)
    def pads(g, which, i, sd):
        L = g.n[0]
        if which == 1: return stream(L if g.closed else 16 * L, 1536 * g.K, "pad low", g.gid, i, sd).reshape(g.K, -1)
        return [stream(16, 1536 * g.K, "pad top", g.gid, i, sd).reshape(g.K, -1) * g.closed] + [stream(d, c * g.K, "pad fine", z, g.gid, i, sd).reshape(g.K, -1) * (not g.staged or z == 1) for z, (d, c) in enumerate(zip(g.nd, g.nb))]
    def low(g, total, sds): return (total - sum(g.pads(1, i, s) for i, s in enumerate(sds))) % (16 * g.n[0])
    def ties(g, *x): return stream(2**32, 1536 * g.K, "ties", g.gid, x).reshape(g.K, -1)
    def point(g, index, e, sets, sums):
        v = index * g.step[0] + g.pub.offset(e)[1]
        for z, s in enumerate(sums): v[sets[z]] += centre(s, g.nd[z]) * g.step[z + 1]
        return v
    def second(g, low, e, first, total, ties): return nearest(edge(g.point(low % g.n[0], e, [first], [total])), first, g.nb[1], ties)
    @lru_cache(2)
    def challenges(g, key):
        mu, low, sums, sds, sets, named, live = g.now; p = [g.pads(2, i, s) for i, s in enumerate(sds)]; index, out = (low - g.n[0] * sum(x[0] for x in p)) % (16 * g.n[0]), {}
        for j in live:
            v = g.point(index[j], named[j], sets[j], [s[j] - sum(x[z + 1][j] for x in p) for z, s in enumerate(sums)]); w0 = (v + CELL // 2) % (Q - 1) // CELL; u, dev, got = centre(v % (Q - 1), CELL), np.full(1536, float(g.w[0])), []
            for z, I in enumerate(sets[j]): dev[I] = g.w[z + 1]
            near = sets[j][0][np.argsort(edge(u[sets[j][0]]), kind="stable")[:13]]      # only refined places move
            for k in range(1 if not g.f and not g.pick else 2**13 if g.f > 1 else 2**9):
                fl = near[[b for b in range(13) if k >> b & 1]]; w1 = w0.copy(); w1[fl] = (w1[fl] + np.where(u[fl] > 0, 1, -1)) % 16; g.hashes += 1
                ct = hashlib.shake_256(mu + ML.w1_encode(ps, w1)).digest(48); c = ML.sample_in_ball(ps, ct)
                if g.rule and (c[:g.f] != 1).any(): continue
                f = spectrum(c - g.cf)
                if ((f * f).mean() - f.mean()**2) / 2 > 2048 or f.max() > 490: continue
                x = u + times(c - g.cf, g.t0); x[fl] -= np.where(u[fl] > 0, CELL, -CELL); got.append(((ndtr((x - CELL / 2) / dev) + ndtr((-x - CELL / 2) / dev)).sum() if g.pick else 0, k, w1, ct, c))
                if len(got) == (g.pick[0] if g.pick else 1): g.fit[j] = got; out[j] = sorted(got, key=lambda y: y[:2])[num(H("pick", g.gid, key, j)) % g.pick[1] if g.pick and not g.forced else 0][2:]; break
        return out


class Party:
    strict = True      # as in rime_capped_toy.py
    def __init__(p, g, i): p.g, p.i, p.count, p.sent, p.opened, p.draws, p.energy = g, i, 0, 0, 0, 0, []
    def commit(p):
        g = p.g; p.count += 1; p.tk = H("token", g.gid, p.i, H("fresh bytes", p.i, p.count, n=48)); p.sd = [H("seed", w, p.tk, n=48) for w in (1, 2)]
        p.y, p.u, p.k, p.err, n = nonces(num(H("nonce", p.tk)), g.K, g.ahat, Z, g.v1, g.v[0], g.step[0], g.most[0]); p.draws += n
        p.cm = tuple(H("commit", w + 1, g.gid, p.i, s) for w, s in enumerate(p.sd)); p.stage = "open"; p.sent += 128 + size(1536 * g.K, 16 * g.n[0])
        return p.cm, (p.k + g.pads(1, p.i, p.sd[0]) + g.n[0] * g.pads(2, p.i, p.sd[1])[0]) % (16 * g.n[0])
    def step(p, now, then): assert p.stage == now; p.stage = "dead" if p.strict else then
    def open(p, cms, total):
        g = p.g; p.step("open", "dead"); assert len(cms) == g.T and cms[p.i] == p.cm and formed(total, (g.K, 1536), 16 * g.n[0]); p.cms, p.total = cms, total; p.opened += g.K; p.sent += 48; p.stage = "refine"
        return p.sd[0]
    def narrow(p, j, z):
        g = p.g; I = p.sets[j][z]; r = g.n[z + 1] // g.n[z]; keep, d = refine(num(H("refine", p.tk, z, j)), p.u[j], p.k[j], p.err[j], I, g.v[z], g.v[z + 1], g.step[z + 1], r, g.most[z + 1])
        p.k[j][I] = r * p.k[j][I] + d
        return keep, (d + g.pads(2, p.i, p.sd[1])[z + 1][j]) % g.nd[z]
    def refine(p, sds, named):
        g = p.g; then = "again" if g.staged else "reveal"; p.step("refine", then)
        assert len(sds) == g.T and all(H("commit", 1, g.gid, i, s) == p.cms[i][0] for i, s in enumerate(sds)) and (not p.strict or formed(np.array(named), (g.K,), g.pub.J))
        p.low, p.named, p.sds, out = g.low(p.total, sds), named, sds, {}; ties = g.ties(sds); p.sets = [g.pub.nested((p.low[j] % g.n[0]).astype(np.uint8), named[j], ties[j]) for j in range(g.K)]
        for j, I in enumerate(p.sets):
            if I is None: continue
            r = [p.narrow(j, z) for z in range(1 if g.staged else len(g.nb))]
            if all(x[0] for x in r): out[j] = [x[1] for x in r]
        p.kept = set(out); p.sent += ceil(g.K / 8) + sum(size(c * len(out), d) for c, d in list(zip(g.nb, g.nd))[:1 if g.staged else 9]); p.stage = then
        return out
    def again(p, live, first):
        g = p.g; p.step("again", "reveal"); assert set(live) <= p.kept and (not p.strict or rising(live) and formed(first, (g.K, g.nb[0]), g.nd[0])); p.first, out, ties = first, {}, g.ties(p.sds, 2)
        for j in live:
            p.sets[j][1] = g.second(p.low[j], p.named[j], p.sets[j][0], first[j], ties[j]); keep, d = p.narrow(j, 1)
            if keep: out[j] = d
        p.kept = set(out); p.sent += ceil(g.K / 8) + size(g.nb[1] * len(out), g.nd[1]); p.stage = "reveal"
        return out
    def reveal(p, msg, live, sums):
        g = p.g; p.step("reveal", "sign"); assert set(live) <= p.kept and (not p.strict or rising(live) and len(sums) == len(g.nb) and all(formed(s, (g.K, c), d) for s, c, d in zip(sums, g.nb, g.nd)))
        p.mu, p.live, p.sums = ML.message_hash(g.pk, b"", msg), live, [p.first, sums[1]] if g.staged else sums; p.sent += 48; p.stage = "sign"
        return p.sd[1]
    def sign(p, sds):
        g = p.g; p.step("sign", "respond"); assert len(sds) == g.T and all(H("commit", 2, g.gid, i, s) == p.cms[i][1] for i, s in enumerate(sds))
        g.now = (p.mu, p.low, p.sums, sds, p.sets, p.named, p.live); p.ch = g.challenges(H("view", p.mu, p.cms, p.sds, sds, p.named, p.live, [s.tobytes() for s in p.sums]))
        p.flags, p.used, coin = set(), set(), np.random.default_rng(num(H("coin", p.tk, sds)))
        for j, (w1, ct, c) in p.ch.items():
            var = np.repeat([g.v1, g.v[0]], [1280, 1536])
            for z, I in enumerate(p.sets[j]): var[1280 + I] = g.v[z + 1]
            y, v = np.concatenate([p.y[j], p.err[j]]), (1 - g.x) * times(c - g.cf, g.e[p.i]) / 1024; p.energy.append((v * v / var).sum())
            if log(coin.random()) <= -(y * v / var).sum() - p.energy[-1] / 2 - log(g.M): p.flags.add(j)
        p.sent += ceil(g.K / 8); p.stage = "respond"
        return p.flags
    def respond(p, j):
        g = p.g; assert p.stage == "respond" and j in p.flags and j % g.slots not in p.used; p.used.add(j % g.slots); z = p.y[j] + times(p.ch[j][2] - g.cf, g.e[p.i][:1280] >> 10)
        assert abs(z).max() < 2**18; p.sent += 3040
        return z


def add(g, parts, live, z):
    s = np.zeros((g.K, g.nb[z]), np.int64)
    for j in live: s[j] = sum(f[j] for f in parts) % g.nd[z]
    return s
def ahead(g, cheat=None):
    P = g.parties; cms, sw = zip(*[p.commit() for p in P]); total = sum(sw) % (16 * g.n[0]); sds = [p.open(cms, total) for p in P]; low = g.low(total, sds)
    named = [g.pub.steer((x % g.n[0]).astype(np.uint8)) for x in low]; fines = [p.refine(sds, named) for p in P]; live = sorted(set.intersection(*[set(f) for f in fines]))
    sums = [add(g, [{j: f[j][z] for j in live} for f in fines], live, z) for z in range(1 if g.staged else len(g.nb))]
    if g.staged:
        if cheat: cheat(low, named, fines, live, sums[0])
        fines = [p.again(live, sums[0]) for p in P]; live = sorted(set.intersection(*[set(f) for f in fines])); sums.append(add(g, fines, live, 1))
    return low, named, fines, live, sums
def combine(g, w1, ct, c, z):
    r = (ML.mat_vec(g.ahat, z, Z) - times(c, g.t1 << 13)) % Q; h = ML.decompose(ps, r)[0] != w1
    if abs(z).max() < ps.gamma1 - ps.beta and (ML.use_hint(ps, h, r) == w1).all() and h.sum() <= 55: return ML.sig_encode(ps, ct, z, h)
def sign(g, msg, L):
    while True:
        P = g.parties; low, named, _, live, sums = ahead(g); sd2 = [p.reveal(msg, live, sums) for p in P]; good = set.intersection(*[p.sign(sd2) for p in P]); L["rounds"] += 2; L["live"] += len(P[0].ch); L["pass"] += len(good)
        for j in sorted({j % g.slots: j for j in sorted(good, reverse=True)}.values()):
            z = sum(p.respond(j) for p in P); L["rounds"] += 1; L["asked"] += 1; sig = combine(g, *P[0].ch[j], z + g.pub.offset(named[j])[0])
            if sig: return sig
def run(a):
    T, form, count, outer = a; g = Group(T, form, outer); L = dict(rounds=0, live=0, asked=0, **{"pass": 0}); good = 0
    for m in range(count): msg = b"message %d" % m; good += ML.stock_verify(ps, g.pk, b"", msg, sign(g, msg, L))
    p = g.parties[0]; per = (p.sent - 3040 * L["asked"]) / p.opened; mean = g.M**T * p.opened / L["live"] * L["asked"] / count
    return good, "  %s: widths %s, places %s, grids %s, moduli %s, M %.3f, K %d; %.1f kB, %.1f attempts, %.1f rounds; %d B per attempt; %.1f draws; live %.3f; all pass %.4f (M^-T %.4f); combined %d of %d; %.0f hashes per live attempt; at M^-T: %.1f attempts, %.1f kB" % (
        form + (" of %d in %d" % g.pick[::-1] if g.pick else ""), g.w, g.nb, g.n, g.nd, g.M, g.K, p.sent / count / 1e3, p.opened / count, L["rounds"] / count, per, p.draws / p.opened, L["live"] / p.opened, L["pass"] / L["live"], g.M**-T, count, L["asked"], g.hashes / L["live"], mean, (mean * per + 3040 * L["asked"] / count) / 1e3)


def names(closed, sessions=5):
    """All but party 0 collude. The first sum is honest. They choose the second before party 0 opens its last seed, and name the high bits."""
    g = Group(9, "three stages", closed=closed); hits = total = 0
    def push(v, z): return np.where(centre(v, CELL) < 0, 1, -1) * (g.nd[z] * 3 // 10)
    for _ in range(sessions):
        low, named, fines, live, sums = ahead(g); p = g.parties[0]; own = [g.pads(2, i, x.sd[1]) for i, x in enumerate(g.parties)]; index, guess = (low - g.n[0] * sum(x[0] for x in own[1:])) % (16 * g.n[0]), {}
        for j in live:
            d = push(g.point(index[j], named[j], p.sets[j], [sums[0][j]])[p.sets[j][1]], 1); sums[1][j] = (fines[0][j] + sum(x[2][j] for x in own[1:]) + d) % g.nd[1]
            guess[j] = (g.point(index[j], named[j], p.sets[j], [sums[0][j], d]) + CELL // 2) % (Q - 1) // CELL
        sd2 = [x.reveal(b"m", live, sums) for x in g.parties]; p.sign(sd2); hits += sum((w1 == guess[j]).all() for j, (w1, _, _) in p.ch.items()); total += len(p.ch)
    return hits, total
def chooses(T, mode, sessions=3):
    """The share of the second set that falls in a set named ahead. mode 0: honest sums; 1: the cheaters see the honest refinement; 2: they do not."""
    g = Group(T, "three stages"); rng, want, hit, total = np.random.default_rng(1), {}, 0, 0
    def cheat(low, named, fines, live, first):
        for j in live:
            I = g.parties[0].sets[j][0]; u = centre(g.point(low[j] % g.n[0], named[j], [], [])[I], CELL); pick = np.zeros((6, g.nb[0] // 6), bool)
            for r in pick: r[rng.choice(len(r), g.nb[1] // 6, replace=False)] = True
            want[j] = I[pick.ravel()]; to = np.where(pick.ravel(), np.sign(u) * CELL / 2 - u, -np.sign(u) * (g.nd[0] // 3) * g.step[1])
            if mode: first[j] = (np.rint(to / g.step[1]).astype(np.int64) + (fines[0][j][0] if mode == 2 else 0)) % g.nd[0]
    for _ in range(sessions):
        live = ahead(g, cheat)[3]; hit += sum(np.isin(g.parties[0].sets[j][1], want[j]).sum() for j in live); total += g.nb[1] * len(live)
    return hit / total
def skipped(strict, how, sessions=12):
    """The coordinator makes one step of party 0 fail and goes on: the responses that leave, and their noise over the variance that the test reads on the last set. At "twice" it names one attempt twice
    for the second refinement: how often that is taken. At "sign" it asks for an attempt that the session before has flagged: the share of responses on that session's challenge."""
    g = Group(9, "two stages" if how == "refine" else "three stages", 1); P = g.parties; p = P[0]; p.strict = strict; zero, out, rest = [np.zeros((g.K, c), np.int64) for c in g.nb], [], lambda: [x.sd[1] for x in P[1:]]
    def start(): cms, sw = zip(*[x.commit() for x in P]); total = sum(sw) % (16 * g.n[0]); sds = [x.open(cms, total) for x in P]; return sds, [g.pub.steer((x % g.n[0]).astype(np.uint8)) for x in g.low(total, sds)]
    def ask():
        if 0 in p.sign([p.reveal(b"m", [0], zero)] + rest()): p.respond(0); out.append(p.err[0][p.sets[0][-1]].var() / g.v[-1])
    def stale(j, c, live, sums): sd = p.reveal(b"other", live, [sums[0], sums[1][:, 1:]]); tried(lambda: p.sign([sd] + rest())); out.append((p.respond(j) == p.y[j] + times(c, g.e[0][:1280] >> 10)).all())
    for _ in range(sessions):
        if how == "sign":
            p.flags = live = []
            while not p.flags: _, _, _, live, sums = ahead(g); p.sign([p.reveal(b"m", live, sums)] + rest())
            j = min(p.flags); c = p.ch[j][2]; live = []
            while not live: _, _, _, live, sums = ahead(g)
            tried(lambda: stale(j, c, live, sums)); continue
        while not {0, g.K - 1} <= set(p.refine(*start())): pass
        if how == "twice": out += [1] * (tried(lambda: p.again([0, 0], zero[0])) is not None); continue
        if how == "refine": sds, named = start(); tried(lambda: p.refine(sds, [g.pub.J] * g.K))
        else: tried(lambda: p.again([g.K - 1, 0], zero[0][:1]))
        tried(ask)
    return len(out), np.mean(out or [0])
def one_party(count=1500, tests=300):
    """One party's nonces across three grids, on uniform sets: deviations over their aims, the accept rate times M, and the share of the shift on the second set that is left in
    accepted responses, for a test that reads the third variance and for one that does not."""
    g = Group(9, "three stages"); rng = np.random.default_rng(5); y, u, k, err, _ = nonces(3, count, g.ahat, Z, g.v1, g.v[0], g.step[0], g.most[0]); level_ = np.zeros((count, 1536), np.int64)
    for j in range(count):
        o = np.argsort(rng.random((6, 256)), 1) + 256 * np.arange(6)[:, None]
        for z in range(2):
            I = o[:, :g.nb[z] // 6].ravel(); r = g.n[z + 1] // g.n[z]; d = refine(2 * j + z, u[j], k[j], err[j], I, g.v[z], g.v[z + 1], g.step[z + 1], r, g.most[z + 1])[1]; k[j][I] = r * k[j][I] + d; level_[j, I] = z + 1
    full = np.stack([times(ML.sample_in_ball(ps, rng.bytes(48)), g.e[0]) / 1024 for _ in range(tests)]); v, yy, out = full * (1 - g.x), np.hstack([y, err]), [err[level_ == z].std() / sqrt(g.v[z]) for z in range(3)]
    on = np.hstack([np.zeros((count, 1280)), level_ == 2])
    for top in (2, 1):
        w = np.hstack([np.full((count, 1280), 1 / g.v1), 1 / np.array(g.v)[np.minimum(level_, top)]]); keep = np.minimum(1, np.exp(-(yy * w) @ v.T - w @ (v * v).T / 2) / g.M)
        out += [keep.mean() * g.M, 1 + (keep * ((yy * on) @ full.T)).sum() / (keep * (on @ (full * full).T)).sum()]
    return out, g.x[-1]
def picks(pick, forced, sessions=24):
    """Attempts of 13 signers under a pick: M, the rank of each fit candidate in the order of their numbers, and the mean rank of the picks that party 0 accepts."""
    g = Group(13, "two stages", pick=pick, forced=forced); ranks, real = [], []
    for m in range(sessions):
        low, named, _, live, sums = ahead(g); p = g.parties[0]; flags = p.sign([x.reveal(b"%d" % m, live, sums) for x in g.parties])
        for j, (_, ct, _) in p.ch.items():
            r = np.argsort(sorted(range(pick[0]), key=lambda i: g.fit[j][i][:2])); ranks.append(r)
            if j in flags: real.append(r[[y[3] for y in g.fit[j]].index(ct)])
    return g.M, np.array(ranks), np.mean(real)
def planted(M, ranks, k, n=400000):
    """The simulator plants its challenge at a uniform place among the fit candidates of such an attempt. Returns its accept rate times M, and the mean rank of what it accepts."""
    rng = np.random.default_rng(k); G = ranks.shape[1]; rank = ranks[rng.integers(0, len(ranks), n), rng.integers(0, G, n)]; b = (rng.random(n) < min(1, G / k / M)) & (rank < k)
    return b.mean() * M, rank[b].mean()
def refused(*a, **k):
    try: Group(*a, **k)
    except ValueError: return True


if __name__ == "__main__":
    ok, outer = [], int(sys.argv[3]) if len(sys.argv) > 3 else 8
    def check(name, holds): ok.append(bool(holds)); print("ok  " if holds else "FAIL", name, flush=True)
    for T, count in ([(int(sys.argv[1]), int(sys.argv[2]))] if len(sys.argv) > 2 else [(9, 40), (13, 8), (17, 3)]):
        with Pool(4) as pool: got = pool.map(run, [(T, f, count, outer) for f in FORMS], 1)
        print("%d of %d" % (T, T), *[x[1] for x in got], sep="\n"); check("the stock verifier accepts all %d signatures of each form" % count, all(x[0] == count for x in got))
    (h1, n1), (h0, n0) = names(True), names(False)
    check("three stages: a coalition names the high bits ahead in %d of %d attempts; with the top bits opened first in %d of %d (seen to fail)" % (h1, n1, h0, n0), h1 == 0 and h0 > 0.8 * n0)
    for T in (9, 17):
        s = [chooses(T, m, 3 if T == 9 else 1) for m in range(3)]; check("%d signers: share of the second set in a set named ahead: %.2f on honest sums, %.2f for cheaters, %.2f if the honest refinement stays hidden (seen to fail)" % (T, *s), s[0] < .4 and s[1] > .95 and s[2] > .8)
    a, b = ([skipped(strict, how) for how in ("refine", "again", "sign", "twice")] for strict in (True, False))
    check("an index past the table, a short first sum and a short second sum end the session, with %d, %d and %d responses in 12 sessions, and an attempt named twice is refined again in %d; if steps name the next stage first and test no lengths or ranges, %d, %d and %d leave, on noise at %.1f V_B, at %.1f V_C and on the last session's challenge, and %d (seen to fail)"
          % (*[x[0] for x in a], *[x[0] for x in b[:3]], b[0][1], b[1][1], b[3][0]), not any(x[0] for x in a) and min(x[0] for x in b) > 4 and b[0][1] > 3 and b[1][1] > 2 and b[2][1] == 1)
    o, aim = one_party()
    check("one party on three grids: deviations %.3f, %.3f and %.3f of their aims; accept rate times M %.3f; share of the shift left on the second set %.2f (%.2f wanted), or %.2f if the test reads the second variance there (seen to fail)"
          % (*o[:5], aim, o[6]), max(abs(x - 1) for x in o[:4]) < .01 and abs(o[4] - aim) < .15 and o[6] - aim > .3)
    e = []
    for rule in (True, False):
        g = Group(9, "two, two fixed", rule=rule); L = dict(rounds=0, live=0, asked=0, **{"pass": 0}); good = all(ML.stock_verify(ps, g.pk, b"", b"%d" % m, sign(g, b"%d" % m, L)) for m in range(12)); e.append((good, np.mean([p.energy for p in g.parties])))
    check("with no rule on the two coefficients signatures still verify, and the squared shift grows by %.3f (51/47 = 1.085; seen to fail)" % (e[1][1] / e[0][1]), e[0][0] and e[1][0] and abs(e[1][1] / e[0][1] - 1.085) < .03)
    check("a row refuses 4 in 5 at 9 signers and the best of 8 at 13 (seen to fail), and takes 7 in 8 at 9", refused(9, "three, two fixed, a pick", pick=(5, 4)) and refused(13, "two stages", pick=(8, 1)) and not refused(9, "three, two fixed, a pick"))
    (M, r5, real), (_, r8, _), (_, rf, forced) = picks((5, 4), False), picks((8, 7), False, 4), picks((5, 4), True, 4); a, b, c = planted(M, r5, 4), planted(M, r8, 1), planted(M, rf, 4)
    check("a planted challenge on the toy's candidates: accept rate times M %.3f and mean rank %.2f for 4 in 5, where the picks that a signer accepts have %.2f; rate %.2f for the best of 8; rank %.2f against %.2f if the pick is forced (both seen to fail)"
          % (*a, real, b[0], c[1], forced), abs(a[0] - 1) < .01 and abs(a[1] - real) < .25 and b[0] < .2 and c[1] - forced > 1)
    print("%d of %d checks hold" % (sum(ok), len(ok))); sys.exit(0 if all(ok) else 1)
