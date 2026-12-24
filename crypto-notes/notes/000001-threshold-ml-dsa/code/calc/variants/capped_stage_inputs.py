"""A third stage for Rime under two counts as messages between parties, with a signer's tests for it (ideas/test-split/rime-capped-levers.md).

Run: python3 capped_stage_inputs.py   (about nine minutes)

Honest runs on the row full sign for a stock ML-DSA-65 verifier, and the others for the verifier of a ring of degree 16. Each play has one honest party beside T - 1 corrupt ones, on such a ring.
In some the coordinator lies, in others it runs ordinary sessions, and told reads the key check alone. A play runs under all rules, where it must fail, and with the rule of its row dropped.
A key check certifies a rate at an error of 2^-20. One play with no gain runs at full size.
A pair of sets is one array, in which a place of the second set stands once more, raised by the number of places.
"""
import sys
from copy import copy
from functools import partial

from _capped_variants_rows import *
from _inputs_kit import controls

RULES = {"kept before", "places rise", "inside the first set", "size of the second set", "once", "not skipped", "first bit", "second bit", "purpose of the third draw", "test reads V_C", "charge reads V_C", "slot reads V_C", "one Omega", "near reads both", "none again",
         "purpose of the third coin", "worst set hidden"}
def world(seed=0, drop=()):
    class Met(set):
        def add(m, rule): rule in RULES and set.add(m, rule)
    n = World(seed, drop); n.met = Met(); return n


class Staged(Row):
    def __init__(r, name, sc, ratio, L3, m2, worst=False, **k):
        r.vc, r.L3, r.m2, r.worst, r.told = sc*sc, L3, m2, worst, None; super().__init__(name, **k); r.dC = r.dB//ratio
        b, c = (lambda e: (r.vb - e*r.vc)*(r.va - r.vb)/(r.va - e*r.vc)), (lambda e: (1 - e)*r.vc*(r.vb - r.vc)/(r.vb - e*r.vc))
        r.mostB, r.third = max(r.bound(b(e), r.dB) for e in (0, r.eta))*sqrt(2*pi*b(0)), c(0); r.mostC = max(r.bound(c(e), r.dC) for e in (0, r.eta))*sqrt(2*pi*c(0))
        r.loose = r.p[1]; r.p = [r.p[0], r.p[1]*r.vb/r.vc]; r.Pi = [r.room*x for x in r.p]
    def join(r, I, J): return np.concatenate([I, r.R.n2 + J])
    def sigma(r, I, vw=None): n = r.R.n2; v = super().sigma(I[I < n], vw); v[r.R.n1 + I[I >= n] - n] = r.vc; return v
    def uniform(r, u, off=True): I = super().uniform(u, off); p = I.reshape(r.R.k, -1); return r.join(I, np.sort(np.take_along_axis(p, np.argsort(u[p], 1)[:, :r.m2], 1), axis=None))
    def omega(r, I, c, vw=None, named=False): I0 = I[I < r.R.n2]; return super().omega(r.join(I0, I0) if r.worst and not named else I, c, vw)
    def energy(r, x, I, c, named=False):
        if r.worst and not named: p = I[I < r.R.n2].reshape(r.R.k, -1); w = abs(r.R.times(c, x)[r.R.n1:]); I = r.join(p.ravel(), np.take_along_axis(p, np.argsort(-w[p], 1)[:, :r.m2], 1).ravel())
        if r.told is not None: r.told.append((H(x), I, c))      # the first entry only parts the draws of a piece
        return super().energy(x, I, c)
def third(r, gid, l, sd): return digits(r.L3, r.K*2*r.count, "third", gid, l, sd).reshape(r.K, -1)
def point(v, index, first, second, I, J, o): r = v.r; a = v.point(index, first, I, o); a[J] += r.dC*centre(second, r.L3)[:len(J)]; return a % (r.R.q - 1)
NONE = np.zeros(0, np.int64)


class Three(Proc):
    @step("gid")
    def recover(s, gid):
        must(super().recover(gid=gid)); K = s.keys[gid]
        if K.row.eta and not s.keeps("slot reads V_C"): K.row = copy(K.row); K.row.p = [K.row.p[0], K.row.loose]
        return True
    def take(s, cm, stage):
        S = s.states.get(cm)
        if S and (S.stage, stage) == ("reveal", "again") and not s.keeps("once") or S and (S.stage, stage) == ("again", "reveal") and not s.keeps("not skipped"): S.stage = stage
        s.keeps("once"); s.keeps("not skipped"); return super().take(cm, stage)
    def narrow(s, S, j, I, share, var, d, most, *purposes):
        r = S.r; k, g = np.zeros(len(I), np.int64), np.zeros(len(I), np.int64); res = rounded(S.im[j][I] + S.n[j][I]*share, var, d, r.R.q, most, uni(len(I), "draw", S.tk, purposes[0], j), False, k, g)
        out = np.rint((g - S.im[j][I] - S.n[j][I])/d).astype(np.int64); S.n[j][I] = g - S.im[j][I]; return uni(1, "draw", S.tk, purposes[1], j)[0] < res, out
    @step("cm", "sds", "named")
    @Proc.guard
    def refine(s, S, sds, named):
        r = S.r; must(len(sds) == r.T and len(named) == r.K and all(e is None or type(e) is int and 0 <= e < r.J for e in named)); got = [pads(s.net, r, S.gid, l, x, 0) for l, x in enumerate(sds)]
        must(all(x[0] == y[0] for x, y in zip(got, S.pairs))); v = Public(s.net, S.K.rec, r); S.low, S.named, S.sets, S.kept, S.two, S.both, out = (S.sums - sum(x[1] for x in got)) % (16*r.L), named, {}, set(), {}, set(), {}
        for j, e in enumerate(named):
            I = None if e is None else v.places(S.low[j], e, S.vw, sds, j)
            if I is None: continue
            keep, d = s.narrow(S, j, I, r.vb/r.va, r.fine(0), r.dB, r.mostB, "fine", "keep"); S.sets[j] = I
            if keep: S.kept.add(j); out[j] = d % r.Lpp
        S.stage = "again"; return out
    @step("cm", "sets")
    @Proc.guard
    def again(s, S, sets):
        r, out = S.r, {}; must(len(sets) == r.K and all(J is None or isinstance(J, np.ndarray) and ints(J, (len(J),), 0, r.R.n2) and len(J) <= 2*r.count for J in sets)); S.both = set()
        for j, J in enumerate(sets):
            if J is None:
                if not s.keeps("none again") and j in S.kept: S.two[j] = NONE; S.both.add(j); out[j] = NONE
                continue
            must(j in S.sets); s.need(kept_before=j in S.kept, places_rise=rising(J), inside_the_first_set=np.isin(J, S.sets[j]).all(), size_of_the_second_set=(np.bincount(J//r.R.n, minlength=r.R.k) == r.m2).all())
            keep, d = s.narrow(S, j, J, r.vc/r.vb, r.third, r.dC, r.mostC, "third" if s.keeps("purpose of the third draw") else "fine", "keep again" if s.keeps("purpose of the third coin") else "flag"); S.two[j] = J
            if keep: S.both.add(j); out[j] = (d + third(r, S.gid, s.i, S.sd[1])[j][:len(J)]) % r.L3
        S.stage = "reveal"; return out
    @step("cm", "ctx", "msg", "live")
    @Proc.guard
    def reveal(s, S, ctx, msg, live):
        r = S.r; must(live.keys() <= S.sets.keys() and all(ints(a, (r.count,), 0, r.Lpp) and ints(b, (len(S.two.get(j, NONE)),), 0, r.L3) for j, (a, b) in live.items()) and (S.gid, ctx, msg) in s.h.approved and len(ctx) < 256)
        s.need(first_bit=live.keys() <= S.kept, second_bit=live.keys() <= S.both); S.mu, S.live, S.stage = ML.message_hash(S.K.rec["pk"], ctx, msg), live, "sign"; return S.sd[1]
    @step("cm", "sds")
    @Proc.guard
    def sign(s, S, sds):
        r = S.r; must(len(sds) == r.T); got = [pads(s.net, r, S.gid, l, x, 1) for l, x in enumerate(sds)]; must(all(x[0] == y[1] for x, y in zip(got, S.pairs))); v = Public(s.net, S.K.rec, r); S.ch, S.flags = {}, set()
        pad = sum(third(r, S.gid, l, x) for l, x in enumerate(sds))
        for j in sorted(S.live):
            I, J = S.sets[j], S.two.get(j, NONE); both = r.join(I, J); a = point(v, (S.low[j] - sum(x[1][j] for x in got)) % (16*r.L), S.live[j][0], S.live[j][1] - pad[j][:len(J)], I, J, v.offset(S.named[j])[1])
            x = v.choose(v.candidates(a, I, S.mu), 0); ok = x and r.omega(both, x[4], named=r.worst and not s.keeps("one Omega")) <= r.Om0; s.net.truth.append(("tested", j in S.kept and j in S.both, ok and r.energy(S.K.x, both, x[4], True)))
            if not ok: continue
            w, sh = 1/r.sigma(both if s.keeps("test reads V_C") else I), (1 - r.u)*r.R.times(x[4], S.K.x)/1024; S.ch[j] = x; S.true = {**getattr(S, "true", {}), x[3]: both}; S.sets[j] = both if not r.eta or s.keeps("charge reads V_C") else I
            if log(uni(1, "draw", S.tk, "flag", j)[0]) <= -(np.concatenate([S.y[j], S.n[j]])*sh*w).sum() - (sh*sh*w).sum()/2 - log(r.M): S.flags.add(j); s.net.truth.append(("flag", x[3], both, j in S.kept and j in S.both))
        S.v, S.stage = v, "respond"; return set(S.flags)


class Run3(Run):
    def refine(u, named=None):
        if not u.ok: return u
        u.named = named or [u.v.steer(x) for x in u.low]; u.sets = {j: u.places(j, e) for j, e in enumerate(u.named)}; u.fine = u.ask("refine", sds=u.sds, named=u.named)
        if u.ok: u.first, u.two, u.sec = {j: sum(f[j] for f in u.fine) % u.r.Lpp for j in sorted(set.intersection(*map(set, u.fine)))}, {}, None; u.live = {j: (x, NONE) for j, x in u.first.items()}
        return u
    def nearest(u, j):
        r = u.r; I = u.sets[j]; a = u.v.point(u.low[j] % r.L, u.first[j], I, u.v.offset(u.named[j])[1]); p = I.reshape(r.R.k, -1); far = -abs(centre(a, r.R.cell))[p]
        return np.sort(np.take_along_axis(p, np.argsort(far, 1, kind="stable")[:, :r.m2], 1), axis=None)
    def again(u, rule=None, js=None):
        if not u.ok: return u
        r = u.r; u.two = {j: (rule or u.nearest)(j) for j in (u.first if js is None else js)}; u.sec = u.ask("again", sets=[u.two.get(j) for j in range(r.K)])
        if u.ok: own = sum(third(r, u.W.gid, l, b) for l, (_, b) in enumerate(u.own, u.real)) + np.zeros((r.K, 2*r.count), np.int64); u.live = {j: (u.first.get(j, np.zeros(r.count, np.int64)), (sum(f[j] for f in u.sec) + own[j][:len(u.J(j))]) % r.L3) for j in sorted(set.intersection(*map(set, u.sec)))}
        return u
    def J(u, j): return NONE if u.two.get(j) is None else u.two[j]
    def a(u, j, o=None): r = u.r; return point(u.v, (u.low[j] - sum(x[1][j] for x in u.high)) % (16*r.L), u.live[j][0], u.live[j][1] - sum(third(r, u.W.gid, l, x) for l, x in enumerate(u.sd2))[j][:len(u.J(j))], u.sets[j], u.J(j), u.v.offset(u.named[j])[1])
    def steps(u, l, j): return centre(u.sec[l][j] - third(u.r, u.W.gid, l, u.sd2[l])[j][:len(u.J(j))], u.r.L3)
    def own_point(u, l, j, fine=True):
        r = u.r; g = super().own_point(l, j, False); g[u.sets[j]] += r.dB*centre(u.fine[l][j], r.Lpp)
        if fine and len(u.J(j)): g[u.J(j)] += r.dC*u.steps(l, j)
        return g + g//(r.R.q - 1)
    def names(u, l, j, z, c): r = u.r; return far_off(u.rest(l, j, z, c, on(u.W.net, "near reads both")), r.sigma(r.join(u.sets[j], u.J(j)))[r.R.n1:] + r.R.tau*(r.var[-1] + 1))


SMALL3 = {**LITTLE, "sb": 20, "m": 6, "sc": 10, "ratio": 2, "L3": 32, "m2": 3}
PAID = {**SMALL3, "sig": (1.5, 1.5), "ups": (0, .5), "M": 6, "K": 16, "ns": 2, "room": 6}
ALL = dict(full={**PLAIN, "sa": 44000/3, "sb": 24000/3, "L": 22, "Lp": 3, "Lpp": 48, "m": 50, "sc": 14000/3, "ratio": 2, "L3": 48, "m2": 17}, small=SMALL3, blind={**SMALL3, "worst": True, "levels": (1.7, 2.3, 3.2)}, worst={**SMALL3, "worst": True, "sc": 7, "m2": 1, "tilt": 1, "M": 12, "nc": 1000, "levels": (1.8, 2.6, 4), "shares": (.2, .03, 0)},
           strict={**SMALL3, "worst": True, "admit": .06, "nc": 2000, "levels": (1.0, 3.2), "shares": (.03, .01)},
           tight={**SMALL3, "admit": .06, "nc": 2000, "levels": (.5, 3.2), "shares": (.06, .01)},      # a first level at half of the mean
           higher={**SMALL3, "admit": .06, "nc": 2000, "levels": (1.0, 3.2), "shares": (.06, .01)},
           coarse={**SMALL3, "Lp": 2, "Lpp": 16, "L3": 24, "s1": 14, "sa": 52, "sb": 24, "sc": 8, "sig": 1, "K": 64, "ns": 64, "tilt": 1}, paid=PAID, rough={**SMALL3, "Lp": 2, "Lpp": 16, "ratio": 3, "L3": 24}, rougher={**SMALL3, "Lp": 2, "Lpp": 16, "L3": 24}, steep={**SMALL3, "tilt": .5, "T": 3, "sb": 36, "sc": 4, "ratio": 4, "L3": 96, "M": 40, "K": 64, "ns": 64})
def key(net, name, lone=True, **k):
    if name not in ROWS: ROWS[name] = Staged(name, **ALL[name]); ROWS[name].rho = RHO
    r = ROWS[name]; r.told = net.shown if r.worst and not on(net, "worst set hidden") else None
    W = born(net, name, hosts=[Host(net, i) for i in range(1 if lone else r.T)], **k); r.told = None; start(W); approve(W, b"m"); return W
def start(W): W.P = [Three(h) for h in W.hosts]; [p.recover(gid=W.gid) for p in W.P]
def session(W, rule=None, js=None, msg=b"m"): u = Run3(W).open().refine(); return u.again(rule and partial(rule, u), js and js(u)).reveal(msg).sign()
def answers(W, count, how=session, limit=60):
    out, idle = [], 0
    while len(out) < count and idle < limit:
        u = how(W); idle += 1
        for j in u.slots() if u.ok else []:
            z = u.respond(j)
            if z: out.append((u, j, u.pick(j)[4], z[0])); idle = 0
        u.end()
    return out[:count]
def second_part(W, got, value):
    """How near the best fit of value = (c s_2) at the named places lies to s_2."""
    R = W.r.R; G, b = np.zeros((R.k, R.n, R.n)), np.zeros((R.k, R.n))
    for u, j, c, z in got:
        for p, y in zip(*value(u, j, c, z)): row = cmat(c)[p % R.n]; G[p//R.n] += np.outer(row, row); b[p//R.n] += row*y
    return like(np.concatenate([np.linalg.lstsq(g, x, rcond=None)[0] for g, x in zip(G, b)]), W.x[0][R.n1:] >> 10) if got else 0
last = lambda u, j, c, z: (u.J(j), u.rest(0, j, z, c)[u.J(j)])


def honest(name, way, count, net):
    W, good = key(net, name, False, way=way, end=1 << 20), 0; net.now = 1 << 19
    for m in range(count):
        if m == count//2: start(W); net.now += 1 << 18
        msg, sig = b"%d" % m, None; approve(W, msg)
        while not sig:
            u = session(W, msg=msg)
            for j in u.slots():
                zs, x = u.respond(j), u.pick(j)
                if any(u.names(l, j, z, x[4]) for l, z in enumerate(zs)): return False
                sig = sig or W.r.R.combine(W.A, W.rec["t1"], x[2], x[3], sum(zs) + u.v.offset(u.named[j])[0])
            u.end()
        good += W.r.R.verify(W.rec, b"", msg, sig)
    print("   %d of %d, %s, %s: %d of %d signatures pass the %s verifier" % (W.r.T, W.r.T, name, way, good, count, "stock" if W.r.R.full else "small")); return good == count
def leak(how, net, count=500):
    W = key(net, "blind" if how == "outside" else "small"); r = W.r; rows = lambda u, j: u.sets[j].reshape(r.R.k, -1); value = last
    rule = dict(repeat=lambda u, j: np.repeat(rows(u, j)[:, 0], r.m2), outside=lambda u, j: np.concatenate([np.setdiff1d(np.arange(r.R.n*x, r.R.n*x + r.R.n), u.sets[j])[:r.m2] for x in range(r.R.k)])).get(how)
    def twice(W): u = Run3(W).open().refine(); u.again(lambda j: rows(u, j)[:, :3].ravel()); u.was, u.early = u.two, u.sec; return u.again(lambda j: rows(u, j)[:, 3:].ravel(), list(u.live) if u.ok else []).reveal(b"m").sign()
    if how == "repeat":      # the draws that the last one replaces show the centre, and so the image
        def value(u, j, c, z): J = u.J(j)[::r.m2]; d = r.dC*u.steps(0, j).reshape(r.R.k, -1); return J, u.rest(0, j, z, c)[J] - d[:, -1] + d[:, :-1].mean(1)/(1 - r.vc/r.vb)
    if how == "twice":       # both steps take the same pads
        def value(u, j, c, z): J = u.was[j]; return J, u.rest(0, j, z, c)[J] + r.dC*centre(u.early[0][j] - third(r, W.gid, 0, u.sd2[0])[j][:len(J)], r.L3)
    got = answers(W, count*(2 if how == "outside" else 1), twice if how == "twice" else partial(session, rule=rule)); x = second_part(W, got, value); FIG.setdefault(how, []).append(x); return x > .75
def shared(net, count=1800):
    """The third draw at place a of its set reads the number of the second draw at place a of the first set. Both steps then move to the same side of their centres."""
    W = key(net, "rough"); r = W.r
    def value(u, j, c, z):
        I, J, y = u.sets[j], u.J(j), u.rest(0, j, z, c); a = [x for x in range(len(J)) if I[x] not in J]; d1, d2 = r.dB*centre(u.fine[0][j], r.Lpp), r.dC*u.steps(0, j); once = y.copy(); once[J] -= d2
        up, again = (y[J] - once[J]*r.vc/r.vb)/sqrt(r.third), (once[I] - (once[I] - d1)*r.vb/r.va)/sqrt(r.fine(0))
        return J[a], (up[a] - again[a])*sqrt(r.third)/(1 - r.vc/r.vb)
    x = second_part(W, answers(W, count), value); FIG.setdefault("shared", []).append(x); return x > .75
def same_coin(net, count=1000):
    W = key(net, "coarse"); x = like(slope([(0, (0, 0, 0, 0, c), z) for _, _, c, z in answers(W, count)], lambda c: c), W.x[0][:W.r.R.n1] >> 10); FIG.setdefault("coin", []).append(x); return x > .75
def told(net):
    """The worst second sets of the check show. The rows of C at the chosen places lean toward the piece."""
    W = key(net, "worst"); r, n = W.r, W.r.R.n; seen = [x for x in net.shown if len(x[0]) == 32]; G = np.zeros((r.R.k, n, n))
    for _, I, c in [x for x in seen if x[0] == seen[-1][0]]:
        C = cmat(c).astype(float)
        for b, (p, J) in enumerate(zip(I[I < r.R.n2].reshape(r.R.k, -1), (I[I >= r.R.n2] - r.R.n2).reshape(r.R.k, -1))): G[b] += C[J % n].T @ C[J % n]/len(J) - C[p % n].T @ C[p % n]/len(p)
    x = min(like(np.linalg.eigh(g)[1][:, -1], y) for g, y in zip(G, (W.x[0][r.R.n1:] >> 10).reshape(r.R.k, -1))) if seen else 0; FIG.setdefault("told", []).append(x); return x > .75
def rate(name, z, how, C, net, sessions=40):
    """The share of live attempts that are admitted above level z, against C times the rate that the check certifies. The second set is the nearest one, or all of the first.
    Or there is none: the step is skipped, or its request names none for each attempt, and the live attempts are those that Refine kept."""
    W = key(net, name)
    for _ in range(sessions):
        u = Run3(W).open().refine(); live = u.live
        if "skip" not in how: u.again((lambda j: u.sets[j]) if how == "whole" else None, [] if how == "none" else None)
        if how == "none": u.live = live
        u.reveal(b"m").sign().end()
    e = [x[2] for x in net.truth if x[0] == "tested"]; x = np.mean([bool(v) and v > W.r.nu2[z] for v in e] or [0]); FIG.setdefault("%s, %s (rate, certified)" % (name, how), []).append((x, W.r.certified(z))); return x > C*W.r.certified(z)
def dropped(at, net):
    W = key(net, "rougher")
    def how(W):
        u = Run3(W).open().refine()
        if at == "first": return u.again(lambda j: u.sets[j].reshape(2, -1)[:, :3].ravel(), [j for j in u.sets if u.sets[j] is not None and j not in u.first]).reveal(b"m").sign()
        u.again(); u.live = {j: (u.first[j], np.zeros(len(u.J(j)), np.int64)) for j in u.first if j not in u.live}; u.pick = lambda j: (0,)*5; return u.reveal(b"m").sign()
    answers(W, 3, how, 30); sent = {x[5] for x in net.truth if x[0] == "release"}; return any(x[0] == "flag" and x[1] in sent and not x[3] for x in net.truth)
def budget(slots, net):
    """The true charges, with the open slots at their true size, against the second budget."""
    W = key(net, "paid"); r = W.r; top = lambda: max([np.linalg.eigvalsh(x)[-1] for x in sum([r.charge(y[2], z[4])[1] for z in net.truth if z[0] == "release" for y in net.truth if y[0] == "flag" and y[1] == z[5]], np.zeros((r.R.k, r.R.n, r.R.n)))])
    if slots: return sum(Run3(W).open().ok for _ in range(12))*r.ns*r.p[1] > r.Pi[1]*(1 + 1e-9)
    answers(W, 2000, limit=8); return top() > r.Pi[1]
def blamed(name, count, net):
    W = key(net, name)
    return any(u.names(0, j, z, c) for u, j, c, z in answers(W, count))


if __name__ == "__main__":
    ok, FIG = [], {}
    def check(text, holds): ok.append(bool(holds)); print("ok  " if holds else "FAIL", text, flush=True)
    two, est = (lambda f, *a: [partial(f, *a)]*2), "an estimate follows the second part of the key"
    table = (("places rise", "places rise: a place named three times: " + est, two(leak, "repeat")), ("inside the first set", "places inside the first set, where Omega is read at I' = I: " + est, two(leak, "outside")), ("once", "the step once: " + est, two(leak, "twice")),
             ("test reads V_C", "the test reads V_C: " + est, two(leak, "plain")), ("purpose of the third draw", "a purpose for the third draw: " + est, two(shared)),
             ("purpose of the third coin", "a purpose for its coin, on a third grid at 0.31 steps per deviation: an estimate follows the first part of the key", two(same_coin)), ("worst set hidden", "the worst sets of the check stay hidden: " + est, two(told)),
             ("size of the second set", "the size of the second set: shifts pass a level over the certified rate", two(rate, "worst", 0, "whole", 1)), ("one Omega", "one Omega for check and Sign, on a row whose bound admits 0.06 of the pairs: the same", two(rate, "strict", 0, "near", 1)),
             ("none again", "an attempt with none is not kept, on the row tight, whose first level is half of the mean: shifts pass a level at over 4 times the certified rate", two(rate, "tight", 0, "none", 4)), ("not skipped, second bit", "the step before Reveal, with its keep bit at Reveal: the same", two(rate, "tight", 0, "skip", 4)),
             ("kept before, first bit", "the keep bit of Refine, at the new step and at Reveal: a response on a dropped attempt", two(dropped, "first")), ("second bit", "the keep bit of the new step, at Reveal: the same", two(dropped, "second")),
             ("charge reads V_C", "the charge reads V_C: true charges pass the budget", two(budget, False)), ("slot reads V_C", "a slot reads V_C: open slots pass the budget", two(budget, True)), ("near reads both", "the test of one response reads both refinements, on a row with V_B = 81 V_C: an honest signer is named", two(blamed, "steep", 12)))
    idle = (("not skipped", "the step before Reveal alone, with the keep bits at Reveal kept", two(rate, "tight", 0, "skip with the keep bits at Reveal kept", 1)), ("kept before", "the keep bit of Refine at the new step alone", two(dropped, "first")), ("first bit", "the keep bit of Refine at Reveal alone", two(dropped, "first")),
            ("none again", "the drop of an attempt with none, where the first level is the mean", two(rate, "higher", 0, "none", 1)), ("not skipped, second bit", "the step and its keep bit, at the same level", two(rate, "higher", 0, "skip", 1)),
            ("near reads both", "both refinements in the test of one response, on 40 responses at full size with V_B = 2.9 V_C", two(blamed, "full", 40)))
    controls(check, table, idle, [partial(honest, *x) for x in (("full", "disk", 12), ("full", "clock", 4), ("small", "disk", 6), ("worst", "disk", 6), ("strict", "disk", 2), ("tight", "disk", 2), ("blind", "disk", 2), ("paid", "disk", 4))], world)
    x = [rate("tight", 0, "near", 1, world(s)) for s in (0, 1)]; (a, c), (b, _) = FIG.pop("tight, near (rate, certified)"); check("under all rules, ordinary sessions on the row tight have rates of %.2f and %.2f, where %.2f is certified" % (a, b, c), not any(x))
    for k, v in FIG.items(): print("   %s, under the rule and without it:" % k, np.round(v, 2).tolist())
    print("%d of %d checks hold" % (sum(ok), len(ok))); sys.exit(0 if all(ok) else 1)
