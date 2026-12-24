"""Two rules on names in requests of the exact signer on seeds (proofs/yedoma.md, Table 6): an attempt is named once, and a batch names O only under a profile that asks for it.

Run: python3 exact_seeds_names.py        (a few minutes)
All steps after the message run on real points, seeds, pads, folds and Verdict, as in exact_seeds_attacks.py. Key generation and batches run on values and deal their outputs as points.
Here a run may name several attempts (section 4), and a batch may name an online set. Moves read the sums that the coordinator adds, the public key with t, and the memory of a
corrupt party. They take attempts and messages as they come. Only the judges read the key.
A request lists no wires here, so the one test on a repeated attempt stands for all refusals of a repeated attempt, item or wire: (R1), Table C and Name in proofs/seed-engine.md.
"""
import sys

from _exact_group import *

done = []
def say(name, good, text):
    done.append(bool(good)); print("ok  " if good else "FAIL", name + ":", text, flush=True)
# Without FIXED, O counts as fixed once each batch has named it (section 2). KEEPS is the refusal under Items in section 4, which Table C makes under the flag only.
ONCE, FIXED, BATCH, KEEPS = "an attempt is named once", "fixed reads the flag", "a batch names O only under the flag", "an item keeps its O with no flag too"


class Several(Runner):
    def go(s, prog):
        req, mem, O, prof = s.req, s.mem, s.prep, s.keys.prof
        atts, gates = [mem.get(a) for a in req["attempts"]], [mem.get(x) for x in req["gates"]]
        members(s)
        if None in atts + gates or any(a.state != "ready" for a in atts) or any(x.state != "free" for x in gates) or s.j in req["S"] and req["M"] not in mem["approved"]: raise Stop("request")
        if len(O) != prof.T or not 1 <= len(gates) <= len(atts) <= 16 or len(set(req["gates"])) < len(gates): raise Stop("request")
        if len(set(req["attempts"])) < len(atts) and ONCE not in s.drop: raise Stop("named twice")
        named = [set(x.O) for x in atts + gates + [mem[a.K] for a in atts]]
        if any(x and x != set(O) for x in named) and (prof.flag or KEEPS not in s.drop): raise Stop("another O")
        fixed = len(O) == s.keys.N or (prof.flag or FIXED in s.drop) and all(x == set(O) for x in named)
        if not fixed and (prof.flag or 2 * len(O) - s.keys.N <= s.f): raise Stop("online set")
        for a in atts: a.state = "running"
        for x in gates: x.state = "locked"
        s.fixed = {("top", i): req["S"] if fixed else O for i in range(len(atts))}
        s.g = s.other = H("run", sorted(req.items(), key=str))
        try: return (yield from prog(s, [Box(i=i, name=n, a=a, K=mem[a.K], rows=[]) for i, (n, a) in enumerate(zip(req["attempts"], atts))], gates, mem["key"], prof))
        finally:
            for n, a in zip(req["attempts"], atts): s.shut(n, a)
            for x in gates: x.state = "free" if x.state == "locked" else x.state

    def shut(s, name, a):
        a.state, K = "closed", s.mem[a.K]
        if (K.state, K.att) == ("bound", name): K.state = "free"

    def put(s, t, kind, ring, name, prods, lin, size=None, row=True, form=None):
        """A place of entry t of the request. Its mask reads the attempt, the round and the step (R2). Its pad reads the digest and a position of its own."""
        def whole():
            out = lin
            for x, y in prods: out = ring.add(out, ring.mul(x, y))
            return out
        s.rid = t.name; mask = s.draw(ring, "mask", (s.r + 1, name), len(lin)) if kind == "kept" else None
        box = s.show(kind, ring, name + (t.i,), len(lin), form or whole, size or len(s.prep), mask, row=(prods, lin) if row else None)
        x = s.places[-1]; x.done = lambda e, then=x.done: (setattr(s, "rows", t.rows), then(e))
        return box

    def test(s, t, n):
        s.rid, s.rows = (t.name, "check", n), t.rows; ok = yield from s.check(); t.rows = []
        if not ok: raise Stop("check %d" % n)


def several(pub, omega=55):
    """The schedule for several attempts, with folds or among 3f + 1."""
    def prog(s, tries, gates, key, prof):
        flat, f, R = s.req["fix"].get("no fold"), s.f, (s.f + 1) * (2**BITS - 1)
        top = [s.put(t, "open", B, ("top",), [], t.a.w1) for t in tries]
        yield from s.round()
        for t, x in zip(tries, top):
            t.w1 = word(x.e.reshape(4, -1)); t.ct = challenge(message_rep(pub.pk, s.req["M"]), t.w1); t.c = sample_in_ball(t.ct); e1, e2 = times(t.c, key.p1, p), times(t.c, key.p2, p)
            t.parts, t.Y, t.v, t.m = {"w": (t.a.w, e2.reshape(24, 64)), "K": (t.K.slots, e1[:3].reshape(24, 32)), "F": (t.a.F, e1[3:].reshape(16, 32))}, {}, {}, {}
        def fetch(t, x):
            S, e = t.parts[x]; J, h = len(S.b), len(e)
            t.Y[x] = s.put(t, "kept", N_, ("fetch", x), [(np.repeat(S.b[:, i], h), np.tile(e[:, i], J)) for i in range(e.shape[1])], N_.zero(J * h), form=lambda: (S.b @ e.T % p).ravel())
        def pairs(t, x, Y): S = t.parts[x][0]; Y = Y.reshape(len(S.a), -1); return [(S.a[:, h], Y[:, h]) for h in range(Y.shape[1])]
        def shift(t, x): S, e = t.parts[x]; t.v[x] = s.put(t, "open", N_, ("shift", x), pairs(t, x, S.b @ e.T % p if flat else t.Y[x].v), S.zeta, row=not flat)
        def late(t, x): s.rows = t.rows; s.row("open", N_, ("shift", x, t.i), pairs(t, x, t.Y[x].v), N_.sub(t.parts[x][0].zeta, t.v[x].v))
        def mark(t, x):
            S = t.parts[x][0]; T = (np.arange(34 * 32).reshape(1, 34, 32) + t.v[x].e[:, None, None] + 196) % p < 393
            full, some = T.all(2), T.any(2) & ~T.all(2); at = np.argsort(~some, 1, kind="stable")[:, :3]; use = np.take_along_axis(some, at, 1); r = np.arange(len(S.a))
            t.m[x] = s.put(t, "open", B, ("mark", x), [(S.A[r, at[:, i]] * use[:, i], np.bitwise_xor.reduce(S.B * T[r, at[:, i]], 1)) for i in range(3)], S.lam ^ np.bitwise_xor.reduce(S.A * full, 1))
        def each(live, *steps):
            for t in live:
                for step, xs in steps:
                    for x in xs: step(t, x)
            yield from s.round()
        def sift(live, xs):
            for t in live:
                if any(t.m[x].e.any() for x in xs): s.shut(t.name, t.a)
            if not (live := [t for t in live if t.a.state == "running"]): raise Stop("mark " + xs)
            return live
        def spent(live):      # the tests of this act come before its marks, unless prof.in_turn asks for test and mark entry by entry
            if not prof.in_turn and any((t.K.state, t.K.att) != ("bound", t.name) for t in live): raise Stop("K")
            for t in live:
                if prof.in_turn: spend(s, t.K, t.name)
                t.K.state = "spent"
        def cut(t, name, x):
            k = len(s.prep); ends = [len(x) * i // k for i in range(k + 1)]
            return [s.put(t, "open", P, (name, i), [], x[ends[i]:ends[i + 1]], f + 1) for i in range(k) if ends[i + 1] > ends[i]]
        live = tries
        if not flat:
            for xs in ("w", "KF"):
                if xs == "KF": spent(live)
                for step in (fetch, shift, mark): yield from each(live, (step, xs))
                live = sift(live, xs)
        else:
            yield from each(live, (shift, "w")); yield from each(live, (mark, "w")); live = sift(live, "w"); spent(live)
            yield from each(live, (shift, "KF"), (fetch, "w")); yield from each(live, (mark, "KF"), (fetch, "KF")); live = sift(live, "KF")
            for t in live:
                for x in "wKF": late(t, x)
        for t, gate in zip(live, gates):
            gate.state = "spent"; yield from s.test(t, 1)
            y = np.concatenate([t.K.y, t.a.y]); x = ((Q - 1) // 2 - 16 * intt(mat(pub.A, ntt(y)))).ravel() % Q
            V = cut(t, "low", ((x - t.w1) * pow(16, -1, Q) + times(t.c, key.q2, Q).ravel() + gate.m) % Q); yield from s.round()
            V = np.concatenate([x.e for x in V]); e0 = centre(times(t.c, pub.t0, Q).ravel())
            lo, hi = hints(np.maximum(V - R, 197), e0, t.w1), hints(np.minimum(V, G - 197), e0, t.w1)
            if V.min() < 197 or V.max() > G - 197 + R or (lo & hi).sum() > omega: s.shut(t.name, t.a); continue
            yield from s.test(t, 2)
            if (lo | hi).sum() > omega:
                d = np.nonzero(lo ^ hi)[0]; m = cut(t, "band", gate.m[d]); yield from s.round(); m = np.concatenate([x.e for x in m])
                if m.max() > R or (lo & hi).sum() + hints(V[d] - m, e0[d], t.w1[d]).sum() > omega: s.shut(t.name, t.a); continue
                yield from s.test(t, 3)
            z = cut(t, "z", (y + times(t.c, key.q1, Q)).ravel() % Q); yield from s.round()
            return Box(z=centre(np.concatenate([x.e for x in z]).reshape(5, 256)), ct=t.ct, c=t.c, w1=t.w1.reshape(6, 256), name=t.name)
        raise Stop("count")
    return prog


class Named(Group):
    def __init__(g, N, f, seed, T=None, flag=False, flat=False, in_turn=False):
        super().__init__(N, f, seed); g.keys.prof, g.flat = Box(T=T or N, flag=flag, in_turn=in_turn), flat
        g.public = Box(pk=g.pub.pk, A=g.pub.A, t0=g.pub.t0, t=((g.t1 << 13) + g.pub.t0) % Q)

    def prepare(g, count, gates, O=(), drop=()):
        """A batch whose request names O, or no set. The batch is ideal, so the test of section 4 on this field is made once for all holders. Each keeps O with the items."""
        asks = g.keys.prof.flag and g.keys.prof.T < g.N
        if (len(set(O) & set(g.all)) != len(O) or len(O) != g.keys.prof.T if asks else O and BATCH not in drop): return None
        atts, made = g.batch(count, gates)
        for j in g.all:
            for x in atts + made + [g.keys.mem[j][a].K for a in atts]: g.keys.mem[j][x].O = O
        return atts, made

    def approve(g, msg, *who):
        for j in who: g.keys.mem[j]["approved"].add(msg)

    def ask(g, atts, gates, msg, O, S, drop=(), move=None, rounds=999, who=None, mem={}):
        """The coordinator gives the request to the parties in 'who' and adds their messages. The log holds the true sums, and 'move' may change the replies."""
        req = dict(kid=g.keys.kid, prep=O, outs=(), S=S, M=msg, attempts=tuple(atts), gates=tuple(gates), fix={"no fold": g.flat})
        party = {j: Several(g.keys, j, req, drop) for j in who or O}
        for j in mem: party[j].mem = mem[j]
        live, out, reply, log = {j: x.go(several(g.pub)) for j, x in party.items()}, {}, dict.fromkeys(party), {}
        while live and rounds:
            sent, rounds = {}, rounds - 1
            for j in list(live):
                try: sent[j] = live[j].send(reply[j])
                except (Stop, StopIteration) as end: out[j] = end.value if isinstance(end, StopIteration) else str(end); del live[j]
            if not sent: break
            first = next(iter(sent.values()))
            if isinstance(first, list):
                true = {x.name: add_up(x, [m.msg for t in sent.values() for m in t if m.name == x.name and m.msg is not None]) for x in first}
                told = {k: e.copy() for k, e in true.items()}; log |= true
                if move: move(told)
                log |= {("told",) + k: e for k, e in told.items()}; reply = {v: told for v in sent}
            else: reply = {v: {W: W.total(np.concatenate([m[v][W] for m in sent.values() if v in m] + [W.zero(1)])) for W in party[v].log["own"]} for v in sent}
        for x in live.values(): x.close()
        return out, log


free = lambda g, gates: [x for x in gates if all(g.keys.mem[j][x].state == "free" for j in g.all)]
signed = lambda g, out, msg: [o for o in out.values() if not isinstance(o, str) and g.verify(g.signature(o), msg)]

print("1. Honest runs on several attempts")
for name, g, O, named in (("three holders, folds", Named(3, 1, 61), (1, 2, 3), ()), ("four holders, no folds", Named(4, 1, 62, flat=True), (1, 2, 3, 4), ()),
                          ("three of four online, a free set", Named(4, 1, 63, T=3), (1, 2, 4), ()), ("three of four online, the flag and a named set", Named(4, 1, 64, T=3, flag=True), (1, 2, 4), (1, 2, 4))):
    atts, gates = g.prepare(24, 24, named); agree = good = 0
    for i in range(0, 24, 4):
        msg = b"message %d" % i; g.approve(msg, *O[1:]); out = g.ask(atts[i:i + 4], gates[i:i + 4], msg, O, O[1:])[0]
        want = next((a for a in atts[i:i + 4] if g.stock(a, msg).why == "sign"), None)
        agree += all(isinstance(o, str) if want is None else not isinstance(o, str) and o.name == want and g.signature(o) == g.stock(want, msg).sig for o in out.values()); good += bool(signed(g, out, msg))
    say(name, agree == 6 and good, f"each of 6 runs on four attempts gives the standard's signature on the first attempt that passes, or none; OpenSSL accepts {good}")


def solve(rows, m):
    """Gauss modulo a prime on [matrix | right sides] with 256 unknowns. Gives None under full rank."""
    M = np.array(rows) % m
    for c in range(256):
        at = c + np.nonzero(M[c:, c])[0]
        if not len(at): return None
        M[[c, at[0]]] = M[[at[0], c]]; M[c] = M[c] * pow(int(M[c, c]), -1, m) % m
        o = np.nonzero(M[:, c])[0]; o = o[o != c]; M[o] = (M[o] - M[o, c][:, None] * M[c]) % m
    return M[:256, 256:].T
def first_part(pub, s2):
    """s1 from t - s2 = A s1, slot by slot on the first five rows."""
    M = np.concatenate([pub.A[:5].transpose(2, 0, 1), ntt(pub.t - s2)[:5].T[:, :, None]], 2)
    for c in range(5):
        assert M[:, c, c].all(); M[:, c] = M[:, c] * P.power(M[:, c, c], Q - 2)[:, None] % Q
        for r in range(5):
            if r != c: M[:, r] = (M[:, r] - M[:, r, c][:, None] * M[:, c]) % Q
    return centre(intt(M[:, :, 5].T))
def forge(pub, s1, s2, msg):
    rng = np.random.default_rng(1)
    for _ in range(200):
        y = rng.integers(1 - G1, G1 + 1, (5, 256)); w = intt(mat(pub.A, ntt(y))); ct = challenge(message_rep(pub.pk, msg), high_bits(w)); c = sample_in_ball(ct)
        z, r = y + centre(times(c, s1, Q)), (w - times(c, s2, Q)) % Q; h = high_bits(r + times(c, pub.t0, Q)) != high_bits(r)
        if abs(z).max() < G1 - BETA and abs(centre(r - G * high_bits(r))).max() < G2 - BETA and h.sum() <= 55: return sig_encode(ct, z, h)
coefficient = lambda c, k: np.concatenate([-c, c])[256 + k - np.arange(256)]      # coefficient k of c s, as a form in s

def lie(told):      # entry i of Top gets bit i flipped, and all marks are told as zeros
    for k, e in told.items():
        if k[0] == "top" and k[1]: e[k[1]] ^= 1
        if k[0] == "mark": e[:] = 0
def copies(g, atts, gate, drop):
    """One run on these entries. Gives the challenges and the log, or the reasons of the refusals."""
    out, log = g.ask(atts, [gate], b"approved", g.all, g.all[:2], drop, lie, 4 if g.flat else 2)
    c = [sample_in_ball(challenge(message_rep(g.public.pk, b"approved"), word(log["told", "top", i].reshape(4, -1)))) for i in range(len(atts)) if ("top", i) in log]
    return c, log, sorted(set(out.values()))
def lines(c, log):
    """The last slot of the low part is empty, so it reads place (h, 0): each further entry gives four equations on each polynomial of s2."""
    Y = [log["fetch", "w", i].reshape(26, 6, 4)[-1] for i in range(len(c))]
    return [np.concatenate([coefficient(c[0] - c[i], 64 * k), (Y[0] - Y[i])[:, k]]) for i in range(1, len(c)) for k in range(4)]
def stock_of(g, most):
    for _ in range(most // 8): yield from g.prepare(8, 0)[0]
def whole_key(g, k, drop):
    g.approve(b"approved", *g.all[:2]); gates, rows = g.prepare(1, 1)[1], []
    for n, a in enumerate(stock_of(g, 72)):
        c, log, why = copies(g, [a] * k, gates[0], drop)
        if ("fetch", "w", 0) not in log: return n + 1, why, False, False
        rows += lines(c, log); s2 = solve(rows, p) if len(rows) >= 256 else None
        if s2 is not None:
            s2 = centre(s2, p); s1 = first_part(g.public, s2); sig = forge(g.public, s1, s2, b"never approved")
            return n + 1, why, bool((s1 == g.s1).all() and (s2 == g.s2).all()), sig is not None and g.verify(sig, b"never approved")

print("2. An attempt is named once. Only the coordinator is corrupt")
for name, g in (("three holders, folds", Named(3, 1, 65)), ("four holders, no folds", Named(4, 1, 66, flat=True))):
    for k in (2, 16):
        kept, lost = whole_key(g, k, ()), whole_key(g, k, (ONCE,))
        say(f"{name}, one attempt named {k} times", kept[1:] == (["named twice"], False, False) and lost[2] and lost[3],
            f"under all rules each party refuses ({kept[1][0]}); without the rule sums of Fetch give s1 and s2 in {lost[0]} runs, and OpenSSL accepts a signature on a message that nobody approved")
    atts, gates = g.prepare(16, 1); true = lambda rows: sum(int((r[:256] @ g.s2.T % p == r[256:] % p).sum()) for r in rows)
    two = true([r for i in range(0, 8, 2) for r in lines(*copies(g, atts[i:i + 2], gates[0], ())[:2])]); one = true([r for a in atts[8:12] for r in lines(*copies(g, [a, a], gates[0], (ONCE,))[:2])])
    say("  control, two attempts", two < 5 and one == 96, f"the same lies under all rules on two distinct attempts give {two} true equations of 96, against {one} on one attempt")
g = Named(4, 1, 67, flat=True, in_turn=True); g.approve(b"approved", 1, 2); atts, gates = g.prepare(8, 1); runs = [copies(g, [a, a], gates[0], (ONCE,)) for a in atts]
gap = lambda log, i: (log["shift", "w", 0] - log["shift", "w", i]) % p
shown = sum(bool((gap(log, 1) == times(c[0] - c[1], g.s2, p).ravel()[g.true[a].w.place]).all()) for a, (c, log, _) in zip(atts, runs)); rows = []
for n, a in enumerate(stock_of(g, 24)):
    c, log, why = copies(g, [a] * 16, gates[0], (ONCE,)); runs.append((c, log, why)); rows += [np.r_[coefficient(c[0] - c[i], 0), gap(log, i)[-1]] for i in range(1, 16)]
    if len(rows) >= 256 and (x := solve(rows, p)) is not None: break
say("four holders, no folds, K tested and marked entry by entry", all(why == ["K"] and ("fetch", "w", 0) not in log for _, log, why in runs) and shown == 8 and (centre(x[0], p) == g.s2[0]).all(),
    f"without the rule each run closes before Fetch, but Shift has shown (c - c')s2 at the place of each slot in {shown} of 8 runs, and 16 names give the first polynomial of s2 in {n + 1} runs")

print("3. A named set under a free profile. Four holders, three online, party 1 is corrupt and answers each request")
def early(g, drop, n=16):
    """Top under the named set (1, 2, 4), where party 2 is not asked, and then another message under (1, 2, 3), or under the named set again if this is refused.
    If the batch is refused, the coordinator takes one that names no set."""
    made = g.prepare(n, n, (1, 2, 4), drop); atts, gates = made or g.prepare(n, n); top = sig = both = 0; why = set()
    for i, (a, gate) in enumerate(zip(atts, gates)):
        one, two = b"first %d" % i, b"second %d" % i; g.approve(one, 1, 4); g.approve(two, 1, 2)
        log = g.ask([a], [gate], one, (1, 2, 4), (1, 4), drop, rounds=1, who=(1, 4), mem={1: g.snapshot(1)})[1]
        out = g.ask([a], [gate], two, (1, 2, 3), (1, 2), drop, mem={1: g.snapshot(1)})[0]; got = signed(g, out, two); why |= {o for j, o in out.items() if j > 1 and o == "another O"}
        if out[2] == "another O": out = g.ask([a], [gate], two, (1, 2, 4), (1, 2), drop)[0]; got = signed(g, out, two); why |= {out[4]}
        top += bool((log["top", 0] == bits(g.true[a].w1, 4).ravel()).all()); sig += bool(got); both += bool(got) and bool((word(log["top", 0].reshape(4, -1)) == got[0].w1.ravel()).all())
    assert why in (set(), {"another O", "request"})
    return bool(made), top, sig, both, bool(why)
g = Named(4, 1, 68, T=3)
for drop, want in (((), 0), ((BATCH,), 0), ((FIXED,), 0), ((KEEPS,), 0), ((FIXED, KEEPS), 0), ((BATCH, KEEPS), 0), ((BATCH, FIXED), 0), ((BATCH, FIXED, KEEPS), 1)):
    made, top, sig, both, other = early(g, drop)
    say("without [" + "; ".join(drop) + "]" if drop else "under all rules", bool(both) == want and (top in (0, 16)) and (sig > 0) != other,
        f"the batch is {'taken' if made else 'refused'}; w1 opens early on {top} of 16 attempts; " + ("parties 2 and 3 refuse the other set, and party 4 a second run" if other else f"{sig} sign the other message") + f"; both on {both}")
print(f"{sum(done)} of {len(done)} checks hold"); sys.exit(not all(done))
