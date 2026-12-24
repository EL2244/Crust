"""A toy of Rime under two counts for any T of N, on group estimates, for a stock ML-DSA-65 verifier.

Run: python3 rime_capped_any_toy.py [T N signatures [offsets / 512]]   (long runs: 3 5 300 128; 5 9 200 128; 7 10 150 128)

Pieces, noises and keys come from seeds, as after a key generation. A signer tests part of the shift of its rest, answers with whole pieces under masks
modulo 2^20 whose label holds the view and the challenge, and runs Sign only on tags of all co-signers. Rows are near those of rime_capped_any.py at 2^24, with 4,096 offsets. No Omega, key check or counts.
"""
import sys
from itertools import combinations
from math import ceil, comb, exp, log, pi, sqrt

import numpy as np

import _capped_joint_glaze as GL
import rime_capped_toy as B
from _rime_capped_parts import CELL, ML, Q, Public, nonces, refine, times, weigh
from rime_capped_any import sharing

H, num, stream, size, ps, Z, UNIT = B.H, B.num, B.stream, B.size, B.ps, B.Z, 420*2**16
ROWS = {(3, 5): (112000, 36000, 14000, 240, 16, 4, 38, (5.28, 1.748), (0.06, 0.03), 1.26, 1, 1), (5, 9): (121000, 34000, 15000, 168, 22, 4, 48, (5.28, 1.748), (0.02, 0.01), 1.39, 2, 2),
        (7, 10): (124000, 36000, 17000, 204, 24, 4, 54, (5.28, 1.748), (0.02, 0.01), 1.452, 6, 4)}
def weights(T, N):
    """Least squares for the weight of an estimate, by the size of its group and the number of other signers in it, in steps of 2^-16."""
    m, gam, v = sharing(T, N); ty = [(k, 0) for k in v]; A, cnt, M, feats = GL.feats_for(T, N, T, ty); F = np.array([n for _, n, _ in feats]); sq = np.sqrt(gam*cnt)
    w = np.linalg.lstsq(np.vstack([(F*sq).T, np.diag([sqrt(s*v[ty[t][0]]) for t, _, s in feats])]), np.concatenate([M*sq, np.zeros(len(feats))]), rcond=None)[0]
    keys = [(k, a) for k in v for a in range(k) if comb(T - 1, a)*comb(N - T, k - 1 - a)]
    return {k: int(round(x*2**16)) for k, x in zip(keys, w)}


class Group(B.Group):
    def __init__(g, T, N, outer=8, bound=2):
        s1, sa, sb, g.nb, g.n, g.r, g.nd, left, x, g.M, g.K, g.slots = ROWS[T, N]
        g.T, g.N, g.closed, g.bound, g.v1, g.va, g.vb, g.x = T, N, True, bound, s1*s1/T, sa*sa/T, sb*sb/T, np.repeat(x, [1280, 1536])
        g.step = CELL//g.n; g.fine = g.step//g.r; w = np.empty(17); g.most = weigh(9.0*g.step, g.va, g.step, w)[1]
        eta = .75*g.vb*(g.va - g.vb)/(g.va - g.vb/4); g.most2 = weigh(9.0*g.fine, eta, g.fine, w)[1]*sqrt(g.vb*(g.va - g.vb)/g.va/eta)
        rho = H("rho", T, N, n=32); g.ahat = ML.expand_a(ps, rho); g.pub = Public(g.ahat, sa, sb, g.nb, g.n, outer)
        g.dev = np.repeat(np.array(left)/np.sqrt(1 - np.array(x)), [1280, 1536]); _, gam, v = sharing(T, N); g.w = weights(T, N)
        draw = lambda var, *label: np.rint(1024*sqrt(var)*g.dev*np.random.default_rng(num(H(*label))).normal(size=2816)).astype(np.int64)
        g.seed = {U: H("seed", T, N, U, n=32) for U in combinations(range(N), T - 1)}; g.held = lambda G: [s for U, s in g.seed.items() if not set(U) & set(G)]
        g.piece = {U: draw(gam, "piece", s, U) for U, s in g.seed.items()}; g.noise = {G: draw(v[k], "noise", H("noise key", G, g.held(G)), G) for k in v for G in combinations(range(N), k)}
        s = sum(x + 512 >> 10 for x in g.piece.values()); g.t1, _ = ML.power2round((ML.mat_vec(g.ahat, s[:1280], Z) + s[1280:]) % Q); g.pk = ML.pk_encode(rho, g.t1); g.gid = H("group", g.pk, T, N)
        g.estimate(); g.everyone = [Party(g, i) for i in range(N)]
    def estimate(g): g.est = {G: z + sum(x for U, x in g.piece.items() if not set(U) & set(G)) for G, z in g.noise.items()}; g.rests = {}
    def rest(g, i, S):
        """In units of 2^-10 / UNIT."""
        if (i, S) not in g.rests: g.rests[i, S] = sum(x*(UNIT//len(set(S) - set(U))) for U, x in g.piece.items() if i not in U) - 420*sum(e*g.w[len(G), len(set(G) & set(S)) - 1] for G, e in g.est.items() if i in G)
        return g.rests[i, S]
    def whole(g, i, S): return sum((x + 512 >> 10 for U, x in g.piece.items() if min(set(S) - set(U)) == i), np.zeros(2816, np.int64))
    def low(g, total, sds): return (total - sum(g.pads(1, i, s) for i, s in sds)) % (16*g.n)
    def sets(g, low, sds, named, words=1):
        """Each key of the order takes this many words of 4 bytes from the stream, and the toy reads the first."""
        ties = stream(2**32, 1536*g.K*words, "ties", g.gid, sds)[::words].reshape(g.K, -1)
        return [g.pub.places((low[j] % g.n).astype(np.uint8), named[j], ties[j]) for j in range(g.K)]
    def challenges(g, mu, low, fine, sds, sets, named, live):
        p = [g.pads(2, i, s) for i, s in sds]; index, d, out = (low - g.n*sum(x[0] for x in p)) % (16*g.n), fine - sum(x[1] for x in p), {}
        for j in live:
            w1 = g.high(index[j], d[j], sets[j], named[j]); ct = B.hashlib.shake_256(mu + ML.w1_encode(ps, w1)).digest(48); c = ML.sample_in_ball(ps, ct); f = B.spectrum(c)
            if ((f*f).mean() - 49**2)/2 <= 2048 and f.max() <= 490: out[j] = (w1, ct, c)
        return out


class Party(B.Party):
    words = 1
    def key(p, l): return H("pair key", p.g.gid, sorted((p.i, l)), p.g.held((p.i, l)))
    def open(p, S, cms, total):
        p.step("open", "dead"); assert len(set(S) & set(range(p.g.N))) == len(S) == p.g.T and sorted(cms) == list(S) and cms[p.i] == p.cm and B.formed(total, (p.g.K, 1536), 16*p.g.n)
        p.S, p.cms, p.total = S, cms, total; p.opened += p.g.K; p.sent += 48; p.view = H("view", p.g.gid, S, sorted(cms.items()), total.tobytes()); p.stage = "refine"
        return p.i, p.sd[0]
    def refine(p, sds, named):
        g = p.g; p.step("refine", "reveal"); assert [i for i, _ in sds] == list(p.S) and all(H("commit", 1, g.gid, i, s) == p.cms[i][0] for i, s in sds) and (not p.strict or B.formed(np.array(named), (g.K,), g.pub.J))
        p.low = g.low(p.total, sds); p.sets, p.named, pad, out = g.sets(p.low, sds, named, p.words), named, g.pads(2, p.i, p.sd[1])[1], {}; p.view = H("view 2", p.view, sds, named)
        for j, I in enumerate(p.sets):
            if I is None: continue
            keep, d = refine(num(H("refine", p.tk, j)), p.u[j], p.k[j], p.err[j], I, g.va, g.vb, g.fine, g.r, g.most2)
            if keep: out[j] = (d + pad[j]) % g.nd
        p.kept = set(out); p.sent += ceil(g.K/8) + size(g.nb*len(out), g.nd); p.stage = "reveal"
        return out
    def reveal(p, msg, live, fine):
        sd = super().reveal(msg, live, fine); p.view = H("view 3", p.view, p.mu, live, fine.tobytes()); p.sent += 32*(p.g.T - 1)
        return (p.i, sd), {l: H("tag", p.key(l), p.view, p.i, l, n=32) for l in p.S if l != p.i}
    def sign(p, sds, tags):
        g = p.g; p.step("sign", "respond")
        if p.strict: p.flags = set(); assert [i for i, _ in sds] == list(p.S)
        assert all(H("commit", 2, g.gid, i, s) == p.cms[i][1] for i, s in sds)
        if any(tags[l] != H("tag", p.key(l), p.view, l, p.i, n=32) for l in p.S if l != p.i): raise PermissionError("a tag fails")
        p.ch = g.challenges(p.mu, p.low, p.fine, sds, p.sets, p.named, p.live); p.flags, p.used = set(), set(); coin = np.random.default_rng(num(H("coin", p.tk, sds)))
        for j, (w1, ct, c) in p.ch.items():
            var = np.repeat([g.v1, g.va], [1280, 1536]); var[1280 + p.sets[j]] = g.vb; y, v = np.concatenate([p.y[j], p.err[j]]), (1 - g.x)*times(c, g.rest(p.i, p.S))/(1024*UNIT)
            if log(coin.random()) <= -(y*v/var).sum() - (v*v/var).sum()/2 - log(g.M): p.flags.add(j)
        p.sent += ceil(g.K/8); p.stage = "respond"
        return p.flags
    def respond(p, j):
        g = p.g; assert p.stage == "respond" and j in p.flags
        if j % g.slots in p.used: raise PermissionError("the slot is spent")
        p.used.add(j % g.slots); p.answered += 1; p.sent += 3200; z = p.bare = p.y[j] + times(p.ch[j][2], g.whole(p.i, p.S)[:1280])
        label = H("mask label", j, *(p.view, p.ch[j][1])[:g.bound])      # bound is 2; the controls drop the challenge (1) or the view too (0)
        for l in p.S:
            if l != p.i: z = z + (1 if p.i < l else -1)*stream(2**20, 1280, "mask", p.key(l), label)
        return z % 2**20


def opened(g, S): P = [g.everyone[i] for i in S]; cms, sw = zip(*[p.commit() for p in P]); total = sum(sw) % (16*g.n); return P, total, [p.open(S, dict(zip(S, cms)), total) for p in P]
def ahead(g, S):
    P, total, sds = opened(g, S); low = g.low(total, sds)
    named = [g.pub.steer((x % g.n).astype(np.uint8)) for x in low]; fines = [p.refine(sds, named) for p in P]; live = sorted(set.intersection(*[set(f) for f in fines])); fine = np.zeros((g.K, g.nb), np.int64)
    for j in live: fine[j] = sum(f[j] for f in fines) % g.nd
    return P, named, live, fine
def sign(g, S, msg, L):
    while True:
        P, named, live, fine = ahead(g, S); sds, tags = zip(*[p.reveal(msg, live, fine) for p in P]); good = set.intersection(*[p.sign(sds, {a.i: t.get(p.i) for a, t in zip(P, tags)}) for p in P])
        L["rounds"] += 2; L["attempts"] += g.K; L["live"] += len(P[0].ch); L["pass"] += len(good)
        for j in sorted({j % g.slots: j for j in sorted(good, reverse=True)}.values()):
            zs = [p.respond(j) for p in P]; L["rounds"] += 1; L["asked"] += 1; L["first"].append((j, P[0].i, zs[0]))
            sig = B.combine(g, *P[0].ch[j], (sum(zs) + 2**19) % 2**20 - 2**19 + g.pub.offset(named[j])[0])
            if sig: return sig
def two_builds(bound, count=8):
    """Signer 1 reads keys of the order of 16 bytes and the others keys of 4. Of count sessions that all flag on unequal challenges, in how many do the masks cancel?"""
    g = Group(3, 5, 8, bound); g.everyone[1].words = 4; seen = cancel = 0
    while seen < count:
        P, named, live, fine = ahead(g, (0, 1, 2)); sds, tags = zip(*[p.reveal(b"m", live, fine) for p in P])
        for j in set.intersection(*[p.sign(sds, {a.i: t.get(p.i) for a, t in zip(P, tags)}) for p in P]):
            if P[0].ch[j][1] != P[1].ch[j][1]: seen += 1; cancel += not ((sum([p.respond(j) for p in P]) - sum(p.bare for p in P)) % 2**20).any()
    return cancel
def after_refusal(strict):
    """Does a signer pass Sign on a short list of seeds? Does it respond after a refused Sign, on a flag of the session before?"""
    g = Group(3, 5); flags, out = set(), []
    for p in g.everyone: p.strict = strict
    def revealed(): P, named, live, fine = ahead(g, (0, 1, 2)); sds, tags = zip(*[p.reveal(b"m", live, fine) for p in P]); return P, sds, lambda p: {a.i: t.get(p.i) for a, t in zip(P, tags)}
    while not flags: P, sds, tags = revealed(); flags = P[2].sign(sds, tags(P[2]))
    P, sds, tags = revealed()
    for act in (lambda: P[0].sign(sds[:2], tags(P[0])), lambda: P[2].sign(sds, tags(P[1])), lambda: P[2].respond(0)):
        try: act(); out.append(True)
        except (AssertionError, PermissionError): out.append(False)
    return out
def skipped(g, strict, ahead, opened, sessions=12):
    """After a session with live attempts, the coordinator names an index past the table and goes on with them. The responses of one signer, and their noise over V_B."""
    left = []
    for p in g.everyone: p.strict = strict
    def rest():
        sds, tags = zip(*[x.reveal(b"m", live, fine) for x in P]); p = P[0]
        for j in sorted(p.sign(sds, {a.i: t.get(p.i) for a, t in zip(P, tags)}))[:1]: p.respond(j); left.append(p.err[j][p.sets[j]].var()/g.vb)
    for _ in range(sessions):
        live = []
        while not live: P, _, live, fine = ahead()
        sds = opened()[-1]
        for x in P: B.tried(lambda: x.refine(sds, [g.pub.J]*g.K))
        B.tried(rest)
    return len(left), np.mean(left or [0])
def moved(g, C, by):
    """The same group with the hidden piece moved by a vector and the noises of its holders' groups moved back, so that no estimate changes."""
    g.piece[C] = g.piece[C] + by
    for G in g.noise:
        if not set(G) & set(C): g.noise[G] = g.noise[G] - by
    g.estimate()
def slopes(g, C, S, count=1500, tests=300):
    """How far accepted responses follow a move of the hidden piece at fixed estimates: the signer who answers with it alone, and the sum of the honest signers."""
    rng = np.random.default_rng(5); by = np.rint(2048*g.dev*rng.normal(size=2816)).astype(np.int64)//1024*1024; cs = [ML.sample_in_ball(ps, rng.bytes(48)) for _ in range(tests)]; d = np.stack([times(c, by)/1024 for c in cs]); out = {}
    w = np.repeat([1/g.v1, 1/g.va], [1280, 1536]); honest = [i for i in S if i not in C]
    for side in (0, 1):
        for i in honest:
            y, u, k, err, _ = nonces(3 + i, count, g.ahat, Z, g.v1, g.va, g.step, g.most); yw = np.hstack([y, err])*w; v = np.stack([(1 - g.x)*times(c, g.rest(i, S))/(1024*UNIT) for c in cs])
            keep = np.minimum(1, np.exp(-yw @ v.T - (v*v) @ w/2)/g.M); out[side, i] = ((keep*(yw @ d.T)).sum(0)/keep.sum(0) + (np.stack([times(c, g.whole(i, S)) for c in cs])*d) @ w).sum()/((d*d) @ w).sum()
        moved(g, C, by if side == 0 else -by)
    return out[1, honest[0]] - out[0, honest[0]], sum(out[1, i] - out[0, i] for i in honest), float((g.x*(d*d).sum(0)*w).sum()/((d*d) @ w).sum())
def joint(h, eta, va, vb, step, at):
    """The largest total mass of a joint refinement by h signers over one place, against the h-th power of the lattice bound at the variance at."""
    phi = lambda x, v: np.exp(-x*x/(2*v))/sqrt(2*pi*v); k = np.arange(-400, 401)*step; f = phi(k, va - vb); c = f
    for _ in range(h - 1): c = np.convolve(c, f, "same")
    top = max((phi(n + k, (h - eta)*vb)*c).sum()/phi(n, h*va - eta*vb) for n in np.linspace(0, 40*step, 1601))
    return top/((1 + 2*sum(exp(-2*pi**2*j*j*at/step**2) for j in (1, 2, 3)))/step)**h


if __name__ == "__main__":
    ok = []
    def check(name, holds): ok.append(bool(holds)); print("ok  " if holds else "FAIL", name, flush=True)
    for T, N, count in ([tuple(map(int, sys.argv[1:4]))] if len(sys.argv) > 3 else [(3, 5, 60), (5, 9, 40), (7, 10, 20)]):
        g = Group(T, N, int(sys.argv[4]) if len(sys.argv) > 4 else 8); L = dict(rounds=0, attempts=0, live=0, asked=0, first=[], **{"pass": 0}); rng = np.random.default_rng(T); good = 0
        for m in range(count): msg = b"message %d" % m; good += ML.stock_verify(ps, g.pk, b"", msg, sign(g, tuple(sorted(rng.choice(N, T, replace=False).tolist())), msg, L))
        print("%d of %d: %.1f kB, %.1f attempts and %.1f rounds after the message per signature; all pass %.3f (M^-T %.3f); combined %d of %d" % (T, N, sum(p.sent for p in g.everyone)/T/count/1e3, L["attempts"]/count, L["rounds"]/count, L["pass"]/L["live"], g.M**-T, count, L["asked"]))
        check("the stock verifier accepts %d of %d, on random signer sets" % (good, count), good == count)
        r = np.mean([((x/(1024*UNIT)/g.dev)**2).mean() for x in g.rests.values()]); bare = np.mean([((sum(x/len(set(S) - set(U)) for U, x in g.piece.items() if i not in U)/1024/g.dev)**2).mean() for i, S in list(g.rests)[:5]])
        check("rests have variance %.2f (%.2f wanted); with no estimates %.1f (seen to fail)" % (r, sharing(T, N)[0], bare), abs(r/sharing(T, N)[0] - 1) < .03 and bare > 3*r)
    C = tuple(range(T - 1)); _, gam, v = sharing(T, N); inside = [G for G in g.noise if not set(G) & set(C)]; prec = 1/gam + sum(1/v[len(G)] for G in inside)
    centre = sum((g.piece[C] + g.noise[G])/v[len(G)] for G in inside)/prec; x = (((g.piece[C] - centre)/1024/g.dev)**2).mean()
    check("the hidden piece keeps variance %.2f given its %d estimates (precision %.3f); with one noise known it keeps none (seen to fail)" % (x, len(inside), prec), abs(x - 1) < .08 and abs(prec - 1) < 1e-9 and not (g.est[inside[0]] - g.noise[inside[0]] - sum(y for U, y in g.piece.items() if not set(U) & set(inside[0]) and U != C) - g.piece[C]).any())
    sets = list(combinations(range(N), T))[::7]; total = lambda: [sum(g.rest(i, S) for i in S if i not in C) for S in sets]; by = np.arange(2816) % 7*1024; a = total(); moved(g, C, by); b = total(); moved(g, C, -by)
    g.piece[C] = g.piece[C] + by; g.estimate(); c = total(); g.piece[C] = g.piece[C] - by; g.estimate()
    check("at fixed estimates the honest rests sum to the hidden piece plus a constant, on %d sets; if the estimates move they do not (seen to fail)" % len(sets), all((y - x == by*UNIT).all() for x, y in zip(a, b)) and not any((y - x == by*UNIT).all() for x, y in zip(a, c)))
    S = tuple(range(1, T - 1)) + (T - 1, T); one, both, aim = slopes(g, C, S)
    check("two honest signers: their sum follows the hidden piece by %.2f (%.2f wanted); one clear response would by %.2f (seen to fail)" % (both, aim, one), abs(both - aim) < .1 and one > .4)
    spread = lambda z: np.std((z + 2**19) % 2**20 - 2**19)/2**20; res = []
    for bound in (2, 0):
        h = Group(3, 5, 8, bound); L = dict(rounds=0, attempts=0, live=0, asked=0, first=[], **{"pass": 0})
        for m in range(2): sign(h, (0, 1, 2), b"m%d" % m, L)
        res.append(spread(L["first"][0][2] - L["first"][-1][2]))
    check("two masked responses differ by a uniform string (deviation %.3f of 2^20); with no view or challenge in the label of the mask %.3f (seen to fail)" % tuple(res), abs(res[0] - 12**-.5) < .02 and res[1] < .12)
    x = two_builds(2), two_builds(1)
    check("two builds that order ties by keys of other lengths pass all tags on unequal challenges: masks cancel in %d of 8 sessions; with no challenge in the label in %d of 8 (seen to fail)" % x, x == (0, 8))
    P, named, live, fine = ahead(h, (0, 1, 2)); sds, tags = zip(*[p.reveal(b"a" if p.i else b"b", live, fine) for p in P]); refused = 0
    for p in P:
        try: p.sign(sds, {a.i: t.get(p.i) for a, t in zip(P, tags)})
        except PermissionError: refused += 1
    check("with two messages in one session %d of 3 signers refuse Sign" % refused, refused == 3)
    check("a signer refuses a short list of seeds, and does not respond after a refused Sign; with neither rule it does both (seen to fail)", after_refusal(True) == [False]*3 and after_refusal(False) == [True, False, True])
    x = [skipped(h, strict, lambda: ahead(h, (0, 1, 2)), lambda: opened(h, (0, 1, 2))) for strict in (True, False)]
    check("an index past the table ends the session, with %d responses in 12 sessions; if Refine names the next stage first and tests no range, %d leave, on noise at %.1f V_B (seen to fail)" % (x[0][0], *x[1]), x[0][0] == 0 and x[1][0] > 4 and x[1][1] > 3)
    va, vb = 25.0, 5.0; low = lambda e: (1 - e)*vb*(va - vb)/(va - e*vb); x = [joint(h, e, va, vb, 3.5, low(.25)) for h in (1, 2, 3, 4, 7) for e in (0, .25)]
    check("a joint refinement has total mass at most %.4f of the bound; with the bound read at V' it has %.4f (seen to fail)" % (max(x), joint(1, .25, va, vb, 3.5, va - vb)), max(x) < 1 + 1e-9 and joint(1, .25, va, vb, 3.5, va - vb) > 1)
    print("%d of %d checks hold" % (sum(ok), len(ok))); sys.exit(0 if all(ok) else 1)
