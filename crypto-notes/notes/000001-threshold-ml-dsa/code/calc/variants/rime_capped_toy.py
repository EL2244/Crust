"""A toy of the capped signer for a fixed set: all T parties sign, for a stock ML-DSA-65 verifier.

Run: python3 rime_capped_toy.py [T signatures [offsets / 512]]   (long runs: 9 300 128; 13 60 128; 17 24 128)

Parties round images to grids by Gaussian noise, open the low part of each index, refine the places near an edge, open the top four bits last, test
part of the shift and answer in the clear. Pads, ties and coins come from labelled hashes. Rows are near those of rime_capped_costs.py, with 4,096 offsets.
"""
import hashlib
import sys
from functools import lru_cache
from math import ceil, log, sqrt

import numpy as np

from _rime_capped_parts import CELL, ML, Q, Public, nonces, refine, round_all, times, weigh

ps, Z = ML.SETS[65], ML.ZETAS
H = lambda *x, n=64: hashlib.shake_256(repr(x).encode()).digest(n)
num = lambda b: int.from_bytes(b[:4], "little")
stream = lambda m, n, *x: (np.frombuffer(H(*x, n=4 * n), np.uint32).astype(np.int64) % m)
size = lambda count, m: ceil(count * log(m, 2) / 8)
tw = np.exp(1j * np.pi * np.arange(256) / 256)
spectrum = lambda c: abs(np.fft.ifft(c * tw)[:128] * 256) ** 2
formed = lambda x, shape, m: isinstance(x, np.ndarray) and x.shape == shape and x.dtype.kind == "i" and (0 <= x).all() and (x < m).all()
rising = lambda js: list(js) == sorted(set(js))
def tried(f):
    """The value of f, or None if the step refuses or fails."""
    try: return f()
    except Exception: return None
# T: first width, coarse, fine, refined places, steps of a cell, ratio of grids, modulus of a refinement, widths left, shares left untested, M, K, slots
ROWS = {9: (121000, 34000, 16000, 168, 31, 4, 66, (5.28, 1.75), (0.49, 0.25), 1.236, 4, 2),
        13: (127000, 38000, 17000, 204, 32, 4, 77, (5.28, 1.75), (0.33, 0.17), 1.303, 16, 4),
        17: (127000, 38000, 17000, 204, 44, 4, 106, (5.28, 1.75), (0.50, 0.26), 1.316, 56, 4)}


class Group:
    def __init__(g, T, closed=True, outer=8):
        s1, sa, sb, g.nb, g.n, g.r, g.nd, left, x, g.M, g.K, g.slots = ROWS[T]
        g.T, g.closed, g.v1, g.va, g.vb, g.x = T, closed, s1 * s1 / T, sa * sa / T, sb * sb / T, np.repeat(x, [1280, 1536])
        g.step = CELL // g.n; g.fine = g.step // g.r; w = np.empty(17)
        g.most = weigh(9.0 * g.step, g.va, g.step, w)[1]
        eta = 0.75 * g.vb * (g.va - g.vb) / (g.va - g.vb / 4)
        g.most2 = weigh(9.0 * g.fine, eta, g.fine, w)[1] * sqrt(g.vb * (g.va - g.vb) / g.va / eta)
        rho = H("rho", T, n=32); g.ahat = ML.expand_a(ps, rho); g.pub = Public(g.ahat, sa, sb, g.nb, g.n, outer)
        dev = np.repeat(np.array(left) / np.sqrt(1 - np.array(x)), [1280, 1536])
        g.e = [np.rint(1024 * dev * np.random.default_rng(num(H("piece", T, i))).normal(size=2816)).astype(np.int64) for i in range(T)]
        g.t = [(ML.mat_vec(g.ahat, e[:1280] >> 10, Z) + (e[1280:] >> 10)) % Q for e in g.e]
        g.t1, _ = ML.power2round(sum(g.t) % Q); g.pk = ML.pk_encode(rho, g.t1); g.gid = H("group", g.pk, T)
        g.parties = [Party(g, i) for i in range(T)]
    @lru_cache(64)
    def pads(g, which, i, sd):
        """Seed 1 pads the low part of each index. Seed 2 pads the top four bits and the refinements."""
        if which == 1: return stream(g.n if g.closed else 16 * g.n, 1536 * g.K, "pad low", g.gid, i, sd).reshape(g.K, -1)
        return stream(16, 1536 * g.K, "pad top", g.gid, i, sd).reshape(g.K, -1) * g.closed, stream(g.nd, g.nb * g.K, "pad fine", g.gid, i, sd).reshape(g.K, -1)
    def low(g, total, sds): return (total - sum(g.pads(1, i, s) for i, s in enumerate(sds))) % (16 * g.n)
    def sets(g, low, sds, named):
        ties = stream(2**32, 1536 * g.K, "ties", g.gid, sds).reshape(g.K, -1)
        return [g.pub.places((low[j] % g.n).astype(np.uint8), named[j], ties[j]) for j in range(g.K)]
    def high(g, index, fine, places, e):
        v = index * g.step + g.pub.offset(e)[1]; v[places] += ((fine + g.nd // 2) % g.nd - g.nd // 2) * g.fine
        return (v + CELL // 2) % (Q - 1) // CELL
    def challenges(g, mu, low, fine, sds, sets, named, live):
        p = [g.pads(2, i, s) for i, s in enumerate(sds)]; index, d, out = (low - g.n * sum(x[0] for x in p)) % (16 * g.n), fine - sum(x[1] for x in p), {}
        for j in live:
            w1 = g.high(index[j], d[j], sets[j], named[j]); ct = hashlib.shake_256(mu + ML.w1_encode(ps, w1)).digest(48); c = ML.sample_in_ball(ps, ct); f = spectrum(c)
            if ((f * f).mean() - 49**2) / 2 <= 2048 and f.max() <= 490: out[j] = (w1, ct, c)
        return out


class Party:
    strict = True      # a party that is not strict is a control: it names the next stage as a step begins, and skips the tests of lengths and ranges at Refine and Reveal
    def __init__(p, g, i): p.g, p.i, p.count, p.sent, p.opened, p.answered, p.draws, p.roots, p.rows = g, i, 0, 0, 0, 0, 0, np.zeros(128), np.zeros((6, 256, 256))
    def commit(p):
        g = p.g; p.count += 1; p.tk = H("token", g.gid, p.i, H("fresh bytes", p.i, p.count, n=48)); p.sd = [H("seed", w, p.tk, n=48) for w in (1, 2)]
        p.y, p.u, p.k, p.err, n = nonces(num(H("nonce", p.tk)), g.K, g.ahat, Z, g.v1, g.va, g.step, g.most); p.draws += n
        p.cm = tuple(H("commit", w + 1, g.gid, p.i, s) for w, s in enumerate(p.sd)); p.stage = "open"; p.sent += 128 + size(1536 * g.K, 16 * g.n)
        return p.cm, (p.k + g.pads(1, p.i, p.sd[0]) + g.n * g.pads(2, p.i, p.sd[1])[0]) % (16 * g.n)
    def step(p, now, then): assert p.stage == now; p.stage = "dead" if p.strict else then      # a step uses the state up first, and names the next stage as its last act
    def open(p, cms, total):
        g = p.g; p.step("open", "dead"); assert len(cms) == g.T and cms[p.i] == p.cm and formed(total, (g.K, 1536), 16 * g.n); p.cms, p.total = cms, total; p.opened += g.K; p.sent += 48; p.stage = "refine"
        return p.sd[0]
    def refine(p, sds, named):
        g = p.g; p.step("refine", "reveal"); assert len(sds) == g.T and all(H("commit", 1, g.gid, i, s) == p.cms[i][0] for i, s in enumerate(sds)) and (not p.strict or formed(np.array(named), (g.K,), g.pub.J))
        p.low = g.low(p.total, sds); p.sets, p.named, pad, out = g.sets(p.low, sds, named), named, g.pads(2, p.i, p.sd[1])[1], {}
        for j, I in enumerate(p.sets):
            if I is None: continue
            keep, d = refine(num(H("refine", p.tk, j)), p.u[j], p.k[j], p.err[j], I, g.va, g.vb, g.fine, g.r, g.most2)
            if keep: out[j] = (d + pad[j]) % g.nd
        p.kept = set(out); p.sent += ceil(g.K / 8) + size(g.nb * len(out), g.nd); p.stage = "reveal"
        return out
    def reveal(p, msg, live, fine):
        g = p.g; p.step("reveal", "sign"); assert set(live) <= p.kept and (not p.strict or rising(live) and formed(fine, (g.K, g.nb), g.nd))
        p.mu, p.live, p.fine = ML.message_hash(g.pk, b"", msg), live, fine; p.sent += 48; p.stage = "sign"
        return p.sd[1]
    def sign(p, sds):
        g = p.g; p.step("sign", "dead"); p.flags = set(); assert len(sds) == g.T and all(H("commit", 2, g.gid, i, s) == p.cms[i][1] for i, s in enumerate(sds))
        p.ch = g.challenges(p.mu, p.low, p.fine, sds, p.sets, p.named, p.live); p.flags, p.used = set(), set(); coin = np.random.default_rng(num(H("coin", p.tk, sds)))
        for j, (w1, ct, c) in p.ch.items():
            var = np.repeat([g.v1, g.va], [1280, 1536]); var[1280 + p.sets[j]] = g.vb; y, full = np.concatenate([p.y[j], p.err[j]]), times(c, g.e[p.i]) / 1024; v = (1 - g.x) * full
            if log(coin.random()) <= -(y * v / var).sum() - (v * v / var).sum() / 2 - log(g.M): p.flags.add(j)
        p.sent += ceil(g.K / 8); p.stage = "respond"
        return p.flags
    def respond(p, j):
        g = p.g; assert p.stage == "respond" and j in p.flags
        if j % g.slots in p.used: raise PermissionError("the slot is spent")
        p.used.add(j % g.slots); c = p.ch[j][2]; p.answered += 1; p.roots += spectrum(c); z = p.y[j] + times(c, g.e[p.i][:1280] >> 10)
        if p.i == 0:
            C = np.stack([times(c, r) for r in np.eye(256, dtype=np.int64)], 1); w = np.full(1536, 1 / g.va); w[p.sets[j]] = 1 / g.vb
            p.rows += np.einsum("ia,ri,ib->rab", C, w.reshape(6, 256), C, optimize=True)
        assert abs(z).max() < 2**18; p.sent += 3040
        return z


def ahead(g):
    P = g.parties; cms, sw = zip(*[p.commit() for p in P]); total = sum(sw) % (16 * g.n); sds = [p.open(cms, total) for p in P]; low = g.low(total, sds)
    named = [g.pub.steer((x % g.n).astype(np.uint8)) for x in low]; fines = [p.refine(sds, named) for p in P]
    live = sorted(set.intersection(*[set(f) for f in fines])); fine = np.zeros((g.K, g.nb), np.int64)
    for j in live: fine[j] = sum(f[j] for f in fines) % g.nd
    return sw, sds, low, named, fines, live, fine
def combine(g, w1, ct, c, z):
    r = (ML.mat_vec(g.ahat, z, Z) - times(c, g.t1 << 13)) % Q; h = ML.decompose(ps, r)[0] != w1
    if abs(z).max() < ps.gamma1 - ps.beta and (ML.use_hint(ps, h, r) == w1).all() and h.sum() <= 55: return ML.sig_encode(ps, ct, z, h)
def sign(g, msg, log_):
    P = g.parties
    while True:
        sw, sds, low, named, fines, live, fine = ahead(g); sd2 = [p.reveal(msg, live, fine) for p in P]; good = set.intersection(*[p.sign(sd2) for p in P])
        log_["rounds"] += 2; log_["live"] += len(P[0].ch); log_["pass"] += len(good)
        for j in sorted({j % g.slots: j for j in sorted(good, reverse=True)}.values()):
            zs = [p.respond(j) for p in P]; w1, ct, c = P[0].ch[j]; log_["rounds"] += 1; log_["asked"] += 1; u = g.pub.offset(named[j])[0]
            def valid(i, z):
                k = (sw[i][j] - g.pads(1, i, sds[i])[j] - g.n * g.pads(2, i, sd2[i])[0][j]) % (16 * g.n)
                return abs(ML.centred(k * g.step - ML.mat_vec(g.ahat, z, Z) + times(c, g.t[i]))).max() < 7 * sqrt(g.va)
            assert all(valid(i, z) for i, z in enumerate(zs))
            sig = combine(g, w1, ct, c, sum(zs) + u)
            if sig:
                if "bare" not in log_:
                    log_["bare"] = combine(g, w1, ct, c, sum(zs)) is None; bad = zs[1].copy(); bad[7] += 1; log_["named"] = not valid(1, bad)
                    try: P[0].respond(j); log_["slot"] = False
                    except PermissionError: log_["slot"] = True
                return sig


def coalition(closed, sessions=6):
    """All but party 0 collude with the coordinator. Before party 0 opens its last seed they choose the sum of refinements and name the high bits."""
    g = Group(9, closed); hits = total = 0
    for _ in range(sessions):
        sw, sds, low, named, fines, live, fine = ahead(g); sets = g.parties[0].sets; own = [g.pads(2, i, p.sd[1]) for i, p in enumerate(g.parties)]; guess = {}
        index = (low - g.n * sum(x[0] for x in own[1:])) % (16 * g.n)
        for j in live:
            v = (index[j] * g.step + g.pub.offset(named[j])[1] + CELL // 2)[sets[j]] % CELL; push = np.where(v < CELL // 2, 1, -1) * (g.nd * 3 // 10)
            fine[j] = (fines[0][j] + sum(x[1][j] for x in own[1:]) + push) % g.nd; guess[j] = g.high(index[j], push, sets[j], named[j])
        sd2 = [p.reveal(b"m", live, fine) for p in g.parties]; g.parties[0].sign(sd2)
        hits += sum((w1 == guess[j]).all() for j, (w1, _, _) in g.parties[0].ch.items()); total += len(g.parties[0].ch)
    return hits, total


def skipped(strict, named, sessions=12):
    """After a session in which party 0 kept attempt 0, the coordinator names this list of offsets and goes on with attempt 0. How often Refine ends well, the responses, and their noise over V_B."""
    g = Group(9, True, 1); P = g.parties; p = P[0]; p.strict = strict; taken, left = 0, []
    def rest():
        if 0 in p.sign([p.reveal(b"m", [0], np.zeros((g.K, g.nb), np.int64))] + [x.sd[1] for x in P[1:]]): p.respond(0); left.append(p.err[0][p.sets[0]].var() / g.vb)
    for _ in range(sessions):
        while 0 not in ahead(g)[4][0]: pass
        cms, sw = zip(*[x.commit() for x in P]); sds = [x.open(cms, sum(sw) % (16 * g.n)) for x in P]; taken += tried(lambda: p.refine(sds, named)) is not None; tried(rest)
    return taken, len(left), np.mean(left or [0])


def one_party(g, count=1500, tests=300):
    """One party's nonces, refined on uniform sets, against many challenges: the accept rate times M, and the share of the whole shift left in the response."""
    rng = np.random.default_rng(5); y, u, k, err, _ = nonces(3, count, g.ahat, Z, g.v1, g.va, g.step, g.most); w = np.tile(np.repeat([1 / g.v1, 1 / g.va], [1280, 1536]), (count, 1))
    for j in range(count):
        I = np.concatenate([256 * r + rng.choice(256, g.nb // 6, replace=False) for r in range(6)]); w[j, 1280 + I] = 1 / g.vb
        refine(j, u[j], k[j], err[j], I, g.va, g.vb, g.fine, g.r, g.most2)
    full = np.stack([times(ML.sample_in_ball(ps, rng.bytes(48)), g.e[0]) / 1024 for _ in range(tests)]); v = full * (1 - g.x); yw = np.hstack([y, err]) * w
    keep = np.minimum(1, np.exp(-yw @ v.T - w @ (v * v).T / 2) / g.M); along, energy, aim = yw @ full.T + w @ (full * full).T, w @ (full * full).T, w @ (full * full * g.x).T
    return keep.mean() * g.M, (keep * along).sum() / (keep * energy).sum(), along.sum() / energy.sum(), aim.sum() / energy.sum()


def ripple(correct, count=3000, places=256, step=16368, rho=0.5):
    """The mean of cos(2 pi e / step) over rounding errors, which is exp(-2 pi^2 rho^2) for an exact Gaussian."""
    rng, var, k, e, s = np.random.default_rng(9), (rho * step) ** 2, np.empty(places, np.int64), np.empty(places, np.int64), 0.0
    most = weigh(9.0 * step, var, step, np.empty(13))[1]
    for _ in range(count):
        while not round_all(rng.integers(0, Q, places), var, step, most, correct, k, e): pass
        s += np.cos(2 * np.pi * e / step).mean()
    return s / count


if __name__ == "__main__":
    ok = []
    def check(name, holds): ok.append(bool(holds)); print("ok  " if holds else "FAIL", name, flush=True)
    for T, count in ([(int(sys.argv[1]), int(sys.argv[2]))] if len(sys.argv) > 2 else [(9, 60), (13, 10), (17, 3)]):
        g = Group(T, outer=int(sys.argv[3]) if len(sys.argv) > 3 else 8); L = dict(rounds=0, live=0, asked=0, **{"pass": 0}); good = 0
        for m in range(count): msg = b"message %d" % m; good += ML.stock_verify(ps, g.pk, b"", msg, sign(g, msg, L))
        p = g.parties[0]; per = 128 + 96 + size(1536 * g.K, 16 * g.n) + size(g.nb * g.K, g.nd) + 2 * ceil(g.K / 8)
        print("%d of %d: %.1f kB, %.1f attempts and %.1f rounds after the message per signature; %d B per attempt; %.2f draws per nonce; live %.3f; all pass %.4f (M^-T %.4f); combined %d of %d"
              % (T, T, max(x.sent for x in g.parties) / count / 1e3, p.opened / count, L["rounds"] / count, per / g.K, p.draws / p.opened, L["live"] / p.opened, L["pass"] / L["live"], g.M**-T, count, L["asked"]))
        mean = 49 * ((1536 - g.nb) / g.va + g.nb / g.vb) / 1536 * p.answered
        print("   ledger after %d responses: largest root %.1f and largest eigenvalue %.1f times the mean" % (p.answered, p.roots.max() / 49 / p.answered, max(np.linalg.eigvalsh(r)[-1] for r in p.rows) / mean))
        check("the stock verifier accepts %d of %d" % (good, count), good == count)
        check("controls: no signature without the offset, a changed response is named, a spent slot refuses", L["bare"] and L["named"] and L["slot"])
    rate, left, bare, aim = one_party(g)
    check("one party: accept rate times M %.3f; share of the shift left %.2f (%.2f wanted); with no test %.2f (seen to fail)" % (rate, left, aim, bare), abs(rate - 1) < 0.01 and abs(left - aim) < 0.1 and bare - aim > 0.4)
    a, b = ripple(True), ripple(False)
    check("rounding errors: mean cosine %.4f with the redraw (0.0072 wanted), %.4f without (seen to fail)" % (a, b), abs(a - 0.0072) < 0.0025 and abs(b) < 0.0025)
    (h1, n1), (h0, n0) = coalition(True), coalition(False)
    check("a coalition names the high bits ahead in %d of %d attempts; with the top bits opened first in %d of %d (seen to fail)" % (h1, n1, h0, n0), h1 == 0 and h0 > 0.8 * n0)
    a, b = ([skipped(strict, x) for x in ([0], [512] * 4, [-1] * 4)] for strict in (True, False))
    check("a short list of offsets, an index past the table and a negative index end the session, with %d, %d and %d responses in 12 sessions; if Refine names the next stage first and tests no range, %d and %d leave, on noise at %.1f and %.1f V_B, and the negative index is taken in %d (seen to fail)"
          % (*[x[1] for x in a], b[0][1], b[1][1], b[0][2], b[1][2], b[2][0]), not any(x[0] or x[1] for x in a) and min(b[0][1], b[1][1]) > 4 and min(b[0][2], b[1][2]) > 3 and b[2][0] == 12)
    print("%d of %d checks hold" % (sum(ok), len(ok))); sys.exit(0 if all(ok) else 1)
