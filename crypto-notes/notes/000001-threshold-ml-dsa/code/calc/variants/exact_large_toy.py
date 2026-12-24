"""Yedoma on packed wires (proofs/exact-on-large.md), at full size, for OpenSSL's ML-DSA-65 verifier.

Run:  python3 exact_large_toy.py        (a few minutes)
Batches run on values, with the code for 33 corrupt among 100. Eight attempts then share each wire, in two slots and four lanes, among seven parties
with two corrupt. All steps after the message run on real points, pads, levels, blinds and lists. Check rings have 30 to 72 bits, and MACs are a test of equal digests.
Plays pick attempts by the standard's outcome, and those on the count, the blind, the last reply, panels and one slot leave out check 1.
Parties keep no state between runs, so the two runs on one slot have no control.
"""
import sys
from collections import Counter

from _exact_large import *
from _large_rings import H, Ring, mm

M, F, KAPPA, done = 7, 2, 2, []
B, Pp, Qq = Ring("B", 2), Ring("p", p), Ring("q", Q)
assert pow(10, (p - 1) // 3, p) != 1      # y^3 - 10 is irreducible modulo p too
rng = np.random.default_rng(7)
for R in (B, Pp, Qq):
    R.pts, R.slots = np.array([R.at(j + 2) for j in range(M)]), np.array([R.at(s) for s in range(KAPPA)])
    R.theta = R.OUT.T @ R.dual % R.mod
    R.weights = {}


def say(name, good, text):
    done.append(bool(good)); print("ok  " if good else "FAIL", name + ":", text, flush=True)


def share(R, v):
    """v[slot, ..., w]: points of a random polynomial through these slots and F more points. One slot gives a single wire."""
    k, nodes = len(v), np.r_[R.slots[:len(v)], R.pts[:F]]
    flat = np.r_[v.reshape(k, -1, R.w), rng.integers(0, R.mod, (F, v[0].size // R.w, R.w))].transpose(1, 0, 2).reshape(-1, (k + F) * R.w)
    return mm(flat, R.big(R.lagrange(nodes, R.pts)), R.mod).reshape(-1, M, R.w).transpose(1, 0, 2).reshape((M,) + v.shape[1:])


def wt(R, panel, s):
    if (panel, s) not in R.weights: R.weights[panel, s] = dict(zip(panel, R.lagrange(R.pts[list(panel)], R.slots[s:s + 1])[0]))
    return R.weights[panel, s]


res = lambda R, xs: share(R, np.array(xs)[..., None] % R.mod)                               # one residue in each slot
bits = lambda xs: share(B, np.moveaxis(np.array(xs), 1, -1) @ B.IN % 2)                     # xs[slot][lane]
whole = lambda R, n, k=KAPPA: share(R, rng.integers(0, R.mod, (k, n, R.e, R.w)))            # elements of L, as points
wide = lambda R: share(R, rng.integers(0, R.mod, (KAPPA, R.e, R.w, R.w))).transpose(0, 3, 1, 2)      # an element of W
def blind(R, equal):
    b = rng.integers(0, R.mod, (1 if equal else KAPPA, R.e, R.w, 1)) * R.one
    return share(R, np.repeat(b, KAPPA, 0) if equal else b).transpose(0, 3, 1, 2)


def pack(g, atts, gates):
    """Attempt 4 s + b stands in slot s and lane b. Gives for each attempt the wires that its run reads."""
    grid, out = [atts[:4], atts[4:]], []
    slot = lambda get: {x: bits([[getattr(get(a), x) for a in row] for row in grid]) for x in ("lam", "A", "B")}
    both = {"w": slot(lambda a: a.w), "K": slot(lambda a: a.K.slots), "F": slot(lambda a: a.F.slots)}
    w1 = bits([[(a.w1 >> np.arange(4)[:, None] & 1).ravel() for a in row] for row in grid])
    for b in range(4):
        col = [grid[0][b], grid[1][b]]; S = {"w": [a.w for a in col], "K": [a.K.slots for a in col], "F": [a.F.slots for a in col]}
        w = {t: Box(**both[t], **{x: res(Pp, [getattr(z, x) for z in S[t]]) for x in ("pa", "pb", "zeta")}, mask=res(Pp, rng.integers(0, p, (2, RAW[t][2], 24)))) for t in S}
        y = {t: res(Qq, [getattr(a, t).raw for a in col]) for t in "KF"}
        kit = {R: Box(x0=wide(R), y0=wide(R), beta=blind(R, False), level=whole(R, 60)) for R in (B, Pp)}
        for s in range(2): out.append((4 * s + b, Box(a=col[s], s=s, b=b, w=w, y=y, w1=w1, kit=kit, last={R: whole(R, 1, 1)[:, 0] for R in (B, Pp)})))
    m = [res(Qq, gates[i:i + 2]) for i in range(0, len(gates), 2)]
    return [x for _, x in sorted(out, key=lambda t: t[0])], [Box(m=m[i // 2], s=i % 2, kit=[(blind(Qq, True), whole(Qq, 1, 1)[:, 0]) for _ in range(2)]) for i in range(len(gates))]


class Stop(Exception):
    pass


class Run:
    """All parties in step. lie(name, reply) gives the reply that the coordinator returns, or one for each party."""

    def __init__(r, g, key, msg, lie=None, drop=()):
        r.g, r.key, r.msg, r.lie, r.drop, r.dig, r.log, r.n = g, key, msg, lie or (lambda n, e, log: e), drop, [H("run", msg)] * M, {}, 0
        r.memo = {}

    def send(r, R, name, terms):
        """terms[j]: the weighted terms of the senders. Pads read each sender's digest."""
        total = 0
        for j, t in terms.items():
            total = total + t + sum((1 if j < l else -1) * R.rnd(t.shape, "pad", min(j, l), max(j, l), name, r.dig[j]) for l in terms if l != j)
        r.log[name] = e = total % R.mod; told = r.lie(name, e.copy(), r.log); told = told if isinstance(told, list) else [told] * M
        r.dig = [H(d, x) for d, x in zip(r.dig, told)]
        return told

    def value(r, R, name, form, s, b=0, panel=tuple(range(M))):
        return r.send(R, name, {j: R.mul(wt(R, panel, s)[j], form[j]) @ R.OUT[:, b] % R.mod for j in panel})

    def check(r, R, X, Y, Z, s, kit, last):
        """X, Y: entries over W at each party, Z: points in L. The claim is T<X, Y> = Z in slot s."""
        X, Y, used, L = np.concatenate([X, kit.x0[:, None], 0 * kit.x0[:, None]], 1), np.concatenate([Y, 0 * kit.y0[:, None], kit.y0[:, None] * ("y0" not in r.drop)], 1), 0, wt(R, tuple(range(M)), s)
        while X.shape[1] > 1:
            n = min(8, X.shape[1]); fill = np.zeros((M, -X.shape[1] % n) + X.shape[2:], np.int64)
            X, Y = (np.concatenate([t, fill], 1).reshape((M, n, -1) + fill.shape[2:]) for t in (X, Y))
            nodes = np.array([R.at(i) for i in range(2 * n - 1)]); ext = R.lagrange(nodes[:n], nodes[1:]); mask = kit.level[:, used:used + 2 * n - 2]; used += 2 * n - 2
            at = lambda t, i: sum(R.sl(ext[i, m], t[m]) for m in range(n)) % R.mod
            e = r.send(R, ("level", R.name, used), {j: (np.array([R.txy(R.sw(L[j], at(X[j], i)), at(Y[j], i)).sum(0) for i in range(2 * n - 2)]) - R.sl(L[j], mask[j])) % R.mod for j in range(M)})
            out = []
            for j in range(M):
                z = R.rnd((R.e, R.w), "coin", r.dig[j]); Gp = (mask[j] + e[j]) % R.mod; Gp = np.r_[(Z[j] - Gp[:n - 1].sum(0))[None] % R.mod, Gp]
                def basis(k):      # Lagrange weights at z over the first k nodes, in L
                    ws = []
                    for m in range(k):
                        top, low = R.up(R.one), R.one
                        for t in range(k):
                            if t != m: top, low = R.lm(top, (z - R.up(nodes[t])) % R.mod), R.mul(low, (nodes[m] - nodes[t]) % R.mod)
                        ws.append(R.sl(R.inv(low), top))
                    return np.array(ws)
                if z.tobytes() not in r.memo: r.memo[z.tobytes()] = basis(n), basis(2 * n - 1)
                a, c = r.memo[z.tobytes()]
                out.append((sum(R.lm(a[m], X[j, m]) for m in range(n)) % R.mod, sum(R.lm(a[m], Y[j, m]) for m in range(n)) % R.mod, R.lm(c, Gp).sum(0) % R.mod))
            X, Y, Z = (np.array(t) for t in zip(*out))
        y = r.send(R, ("open", R.name), {j: R.sw(L[j], Y[j, 0]) for j in range(M)})
        left = lambda z: R.wm(R.eps, z[None] * R.one[:, None, None])
        return r.end(R, [R.sw(L[j], (R.wm(y[j], X[j, 0]) - left(Z[j])) % R.mod) for j in range(M)], kit.beta, last)

    def end(r, R, delta, beta, last):
        """Blind and the last list. delta[j]: the weighted point of the tested value."""
        r.n += 1; L, before = wt(R, tuple(range(M)), 0), list(r.dig)
        if "blind" in r.drop: beta = [R.right(R.one)] * M
        r.log["last"] = sum(R.sl(w, last[j]) for j, w in wt(R, tuple(range(F + 1)), 0).items()) % R.mod
        e = r.send(R, ("blind", R.name, r.n), {j: (R.txy(beta[j], delta[j]) - R.sl(L[j], last[j])) % R.mod for j in range(M)})
        seen = before if "e in the MACs" in r.drop else r.dig
        return np.array([all(seen[l] == seen[j] for l in range(F, M)) and not ((r.log["last"] + e[j]) % R.mod).any() for j in range(M)])

    def go(r, att, gate, S, omega=55):
        g, key, s, b, a = r.g, r.key, att.s, att.b, att.a
        top = r.value(B, "top", att.w1, s, b, S)[F]; w1 = (top.reshape(4, -1) << np.arange(4)[:, None]).sum(0)
        ct = challenge(message_rep(g.pk, r.msg), w1); c = sample_in_ball(ct); mul = lambda x, m: np.moveaxis(times(c, np.moveaxis(x, -1, 1), m), 1, -1)
        e1, e2 = mul(key.p1, p).reshape(M, -1, 1), mul(key.p2, p).reshape(M, -1, 1)
        rows = {B: [([], att.w1, top)], Pp: []}
        for stage in ("w", "KF"):
            for t in stage:
                w, pub, (n, raw, J, _, (b0, b1)) = att.w[t], (a.w if t == "w" else getattr(a, t).slots), RAW[t]; h = -(-raw // 2**b0)
                e = np.zeros((M, h << b0, 1), np.int64); e[:, np.arange(1536) if t == "w" else getattr(a, t).at] = e2 if t == "w" else e1[:, :768] if t == "K" else e1[:, 768:]
                hot = lambda pw, th, k: np.einsum("mji,jik->mjk", pw[..., 0], LAGRANGE[k][:, np.arange(2**k) ^ th[:, None]].transpose(1, 0, 2)) % p
                va, vb, e, mask = hot(w.pa, pub.ta, b1)[..., :h], hot(w.pb, pub.tb, b0), e.reshape(M, h, -1), w.mask[:, :, :h]
                got = r.value(Pp, ("fetch", t), (np.einsum("mji,mhi->mjh", vb, e)[..., None] - mask) % p, s); Y = np.array([(mask[j, ..., 0] + got[j]) % p for j in range(M)])
                v = r.value(Pp, ("shift", t), ((va * Y).sum(2)[..., None] + w.zeta) % p, s)[F]
                T = (np.arange(37 * 32).reshape(1, 37, 32) + v[:, None, None] + 196) % p < 393; full, some = T.all(2), T.any(2) & ~T.all(2); assert some.sum(1).max() <= 3
                at = np.argsort(~some, 1, kind="stable")[:, :3]; i = np.arange(J)
                prods = [(w.A[:, i, at[:, k]] * some[i, at[:, k]][None, :, None], (w.B * T[i, at[:, k]][None, :, :, None]).sum(2) % 2) for k in range(3)]
                lin = (w.lam + (w.A * full[None, :, :, None]).sum(2)) % 2
                mark = r.value(B, ("mark", t), (lin + sum(B.mul(x, y) for x, y in prods)) % 2, s, b)[F]
                if "row of Mark" not in r.drop: rows[B].append((prods, lin, mark))
                rows[Pp] += [("fetch", vb, e, Y), ([(va[..., k:k + 1], Y[..., k:k + 1]) for k in range(h)], w.zeta, v)]
                r.log["marked", t] = mark.any()
            if any(r.log["marked", t] for t in stage): raise Stop("low" if stage == "w" else "z")
        ok = np.ones(M, bool)
        for R in (Pp, B) * ("check 1" not in r.drop):
            X, Y, Z = [[] for _ in range(M)], [[] for _ in range(M)], np.zeros((M, R.e, R.w), np.int64)
            for j in range(M):
                lin, om = 0, lambda n, i: R.rnd((n, R.e, R.w), "weights", r.dig[j], i)
                big = lambda w, x: R.sw(x, R.theta[b if R is B else 0][:, None, None] * w[:, None] % R.mod)
                for i, row in enumerate(rows[R]):
                    if row[0] == "fetch":
                        _, vb, e, Yw = row; al, be = om(vb.shape[1], (i, 0)), om(e.shape[1], (i, 1))
                        X[j].append(np.einsum("jk,jtw->ktw", vb[j], al)[:, None] % p); Y[j].append(np.einsum("hk,htw->ktw", e[j], be)[:, None] % p)
                        lin = lin - R.lm(al, np.einsum("jh,htw->jtw", Yw[j], be) % p).sum(0)[None]; continue
                    w = om(len(row[2]), i)
                    for x, y in row[0]: X[j].append(big(w, x[j])); Y[j].append(R.right(y[j]))
                    lin = lin + R.sw(R.theta[b if R is B else 0], np.einsum("ity,ir->rty", w, row[1][j]) % R.mod); Z[j] = (Z[j] + (w * row[2][:, None, None]).sum(0)) % R.mod
                X[j].append(lin[None] % R.mod); Y[j].append(R.right(R.one)[None])
            ok &= r.check(R, np.array([np.concatenate(x) for x in X]), np.array([np.concatenate(y) for y in Y]), Z, s, att.kit[R], att.last[R])
        if not ok[F:].any(): raise Stop("check 1")
        y = np.concatenate([att.y["K"][:, a.K.at], att.y["F"][:, a.F.at]], 1).reshape(M, 5, 256); panel = (1, 3, 4, 6)["panel" in r.drop:]
        part = ((Q - 1) // 2 - 16 * g.mv(y).reshape(M, -1) - w1) * pow(16, -1, Q) % Q; cs2, m = mul(key.q2, Q).reshape(M, -1), gate.m[..., 0]
        term = lambda P: {j: (wt(Qq, P, s)[j] * part[j] + wt(Qq, P, 0)[j] * cs2[j] + wt(Qq, P, gate.s)[j] * m[j]) % Q for j in P}
        V = r.send(Qq, "low", term(panel))[F]; e0 = centre(times(c, g.t0, Q).ravel()); R_ = 2**BITS - 1
        if V.min() < 197 or V.max() > G - 197 + R_: raise Stop("range")
        hint = lambda u, e, w: np.where(e > 0, u < e, (e < 0) & (u >= G + e + (w == 0)))
        lo, hi = hint(np.maximum(V - R_, 197), e0, w1), hint(np.minimum(V, G - 197), e0, w1)
        if (lo & hi).sum() > omega: raise Stop("hints")
        def linear(terms, told, k):
            every = tuple(range(M)); L = wt(Qq, every, 0)
            d = [((Qq.rnd((len(told), 3, 1), "weights", r.dig[j]) * ((terms[j] - L[j] * told) % Q)[:, None, None] % Q).sum(0) % Q)[None] for j in every]
            r.log["weights"] = Qq.rnd((len(told), 3, 1), "weights", r.dig[F])
            if not r.end(Qq, d, *gate.kit[k])[list(panel)].all(): raise Stop("check %d" % (k + 2))
        linear(term(tuple(range(M))), V, 0)
        if (lo | hi).sum() > omega:
            at = np.nonzero(lo ^ hi)[0]; r.log["band"] = True
            mm_ = r.send(Qq, "band", {j: wt(Qq, panel, gate.s)[j] * m[j][at] % Q for j in panel})[F]
            if mm_.min() < 0 or mm_.max() > R_ or (lo & hi).sum() + hint(V[at] - mm_, e0[at], w1[at]).sum() > omega: raise Stop("hints")
            linear({j: wt(Qq, tuple(range(M)), gate.s)[j] * m[j][at] % Q for j in range(M)}, mm_, 1)
        cs1 = mul(key.q1, Q)[..., 0]
        z = r.send(Qq, "release", {j: (wt(Qq, panel, s)[j] * y[j] + wt(Qq, panel, 0)[j] * cs1[j]) % Q for j in panel})[F]
        return Box(z=centre(z), ct=ct, c=c, w1=w1.reshape(6, 256))


def run(g, key, att, gate, msg, S=(0, 2, 3, 5, 6), omega=55, **o):
    r = Run(g, key, msg, **o)
    try: return r.go(att, gate, S, omega), r.log
    except Stop as e: return str(e), r.log



g = Maker((100, 33), 1)
say("key", g.same, "both forms hold the same integers")
s = np.arange(p * 97 * 8) % p
for twice in (True, False):
    m = g.lines(s, p, lambda c, T, hi: g.folded(c, T, hi, twice), worst=True)[0]; kept = m >> 6 > 0; false = int((kept & (m != s + 3)).sum())
    top = [int(((m >> 6 != s + 3 >> 6) | kept & (m >> b != s + 3 >> b)).sum()) for b in (6, 5, 4)]
    say("two folds" if twice else "control, one fold", (false == 0) == (max(top) == 0) == twice, f"of {len(s)} lines with all inner numbers at 1023, {false} are kept with bits that are not their residue, "
        f"and the opened part is not that of the residue in {top[0]}, {top[1]} and {top[2]}, for digits of 6, 5 and 4 bits")
state, taken = g.rng.bit_generator.state, []
for select in (True, False):      # the same lines, with the bit chosen and without it
    g.rng.bit_generator.state = state
    taken.append(sum(int((x.h[x.slots.place[x.slots.A.sum(1) > 0]] == 0).sum()) for x in g.parts("F", 60, select)))
say("control, no selection", taken[0] == 0 < taken[1], "lines that were dropped take %d slots under the rule, and %d without it" % tuple(taken))
key = Box(q1=share(Qq, g.s1[None, ..., None] % Q), q2=share(Qq, g.s2[None, ..., None] % Q), p1=res(Pp, [g.s1] * 2), p2=res(Pp, [g.s2] * 2))
tally, agree, good, free, carried, most = Counter(), 0, 0, [], 0, 0
for batch in range(4):
    K = (free + g.parts("K", 9))[:8]; carried += len(free); atts, gates = pack(g, g.attempts(K, g.parts("F", 9)[:8]), g.gates(8)); free = []
    for i, a in enumerate(atts):
        msg = b"message %d" % batch; out, log = run(g, key, a, gates[7 - i], msg); ref = g.stock(a.a.y, msg); end = out if isinstance(out, str) else "sign"
        agree += end == ref.why and (end != "sign" or g.signature(out) == ref.sig); good += end == "sign" and g.verify(g.signature(out), msg); tally[end] += 1
        free += [a.a.K] * (end == "low"); most = max(most, a.a.w.n.max())
say("runs", agree == 32 and good == tally["sign"] > 0, f"32 attempts, {carried} on a carried part: {dict(sorted(tally.items()))}; each ends as the standard's pass on its nonce; OpenSSL accepts {good}; tables reach {most}")

atts, gates = pack(g, g.attempts(g.parts("K", 9)[:8], g.parts("F", 9)[:8]), g.gates(8))
find = lambda why, start=0: next((a, m) for i in range(start, 4000) for a in atts for m in [b"m%d" % i] if g.stock(a.a.y, m).why == why)
hints = lambda a, m: next(w for w in range(60) if g.stock(a.a.y, m, w).why == "sign")
res_, fast = [], ("check 1",)
for i in range(12):
    a, m = find("sign", 3 * i); n = hints(a, m)
    for om in (n, n - 1): out, log = run(g, key, a, gates[i % 8], m, omega=om, drop=fast); res_.append(((om == n) != isinstance(out, str) and out != "check 2" and out != "check 3", "band" in log))
say("the count", all(x for x, _ in res_) and any(b for _, b in res_), f"24 runs with the bound at the true count and one under it end as they must; Band ran {sum(b for _, b in res_)} times")

a, m = find("z"); clear = lambda n, e, log: 0 * e if n[0] == "mark" else e
x, y = run(g, key, a, gates[0], m, lie=clear)[0], run(g, key, a, gates[0], m, lie=clear, drop=("row of Mark",))[0]
say("the row of Mark", x == "check 1" and abs(y.z).max() >= G1 - BETA, "false marks stop at check 1, and with no row they release a response that the standard refuses")
a, m = find("sign")
def shifted(n, e, log):      # a false low part, and the known error taken off the last sum
    if n == "low": e[5] += 7
    return (e + 7 * log["weights"][5]) % Q if n[0] == "blind" else e
x, y = run(g, key, a, gates[1], m, lie=shifted, drop=fast)[0], run(g, key, a, gates[1], m, lie=shifted, drop=fast + ("blind",))[0]
say("the blind", x == "check 2" and not isinstance(y, str), "a false low part stops at check 2, and with no blind it passes")
def late(n, e, log):      # one honest party lists first, and the others get the reply that fits
    if n == "low": e[5] += 7
    return [e if j == F else -log["last"] % Q for j in range(M)] if n[0] == "blind" else e
x, y = run(g, key, a, gates[1], m, lie=late, drop=fast)[0], run(g, key, a, gates[1], m, lie=late, drop=fast + ("e in the MACs",))[0]
say("the last reply in the MACs", x == "check 2" and not isinstance(y, str), "a reply that follows one list stops all, and passes if the MACs leave it out")
split = lambda n, e, log: [(e + (j == 4)) % p for j in range(M)] if n == ("shift", "w") else e
x, log = run(g, key, a, gates[1], m, lie=split)
say("a split reply", x == "low" and 4 < log["mark", "w"].sum() < 22, f"the next sum is noise, with {log['mark', 'w'].sum()} ones in 26")
say("control, panels of f + 1", run(g, key, a, gates[1], m, drop=fast + ("panel",))[0] in ("range", "hints", "check 2"), "an honest run fails")
m2 = next(t for t in (b"n%d" % i for i in range(999)) if g.stock(a.a.y, t).why == "sign")
x, y = run(g, key, a, gates[2], m, drop=fast)[0], run(g, key, a, gates[3], m2, drop=fast)[0]; d = ntt((x.c - y.c)[None] % Q)[0]
got = centre(intt(ntt((x.z - y.z) % Q) * np.array([pow(int(t), -1, Q) for t in d]) % Q))
say("slot and lane in the address", (got == g.s1).all(), "two runs that read one slot under two names give all of s1")
def bump(name, mod, at=0):      # one false value in the reply to this place
    def lie(n, e, log):
        if n == name or (isinstance(n, tuple) and n[:len(name)] == name):
            e = e.copy(); e.flat[at] = (e.flat[at] + 1) % mod
        return e
    return lie
ends = [run(g, key, a, gates[4], m, lie=bump(*x))[0] for x in ((("fetch", "w"), p, -1), (("shift", "w"), p, -1), (("shift", "K"), p, -1), (("fetch", "F"), p, -1), (("level", "p"), p), (("level", "B"), 2),
                                                              (("open", "p"), p), (("open", "B"), 2), (("blind", "p"), p), (("blind", "B"), 2), ("low", Q, 5))]
say("eleven lies under all checks", all(isinstance(x, str) for x in ends), f"each run stops: {dict(sorted(Counter(map(str, ends)).items()))}")
print(f"{sum(done)} of {len(done)} checks hold"); sys.exit(not all(done))
