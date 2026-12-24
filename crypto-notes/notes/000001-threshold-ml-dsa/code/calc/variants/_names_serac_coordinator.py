"""The honest coordinator of Serac with names, with audits and disputes, for names_serac_toy.py."""
from collections import Counter

from _names_serac_group import *


class Coordinator(Group):
    served = 0
    def view(g, a, j): return g.mem[j][a.name].v
    def attempt(g, a, msg, kit, form="slow"):
        S, v = a.S, Box(msg=msg, d=[H("d1", a.g, a.name, msg)], psi={}, D=None, at={}); a.v, a.started = v, True
        parts = lambda j, s, ring, n: {(s, b): ring.zero(n * len(at)) for b, at, O in g.blocks(a, s) if j in O}
        got = g.ask(S, "top", lambda j: g.top(j, a, msg), lambda j: (parts(j, 0, B, 4) | parts(j, 1, B, 4), b""), top=2, att=a); bad = [j for j in S if H("token", a.name, j, got[j][1]) != a.notes[j].token]
        if bad: raise Event(bad, at="token")
        W = np.zeros((4, 1536), np.uint8)
        for s in (0, 1):
            for b, at, O in g.blocks(a, s):
                W[:, at] = B.total(np.stack([got[j][0][s, b] for j in O])).reshape(4, -1); a.msgs |= {(j, "top", s, b): got[j][0][s, b] for j in O}
        good = g.after_top(a, v, W.ravel())
        for j in S: g.take_top(j, a, W.ravel(), {l: got[l][1] for l in S})
        for s in (0, 1):
            if not good: return g.refused(a)
            use = kit() if s else None; a.spent.add(s); g.served += hasattr(a.core[s], "moved"); x, D = np.zeros(1536, np.int64), None
            got = g.ask(S, "low", lambda j: g.stage(j, a, s, use), lambda j: parts(j, s, Fq, 1) | ({"D": FP.zero(1)} if use else {}), att=a, s=s)
            if use: v.kit = use; v.d.append(H(v.d[-1], use.name)); D = sum(got[j]["D"] for j in S) % P; a.msgs |= {(j, "D"): got[j]["D"] for j in S}
            v.at[s] = v.d[-1]
            for b, at, O in g.blocks(a, s): x[at] = sum(got[j][s, b] for j in O) % q; a.msgs |= {(j, "low", s, b): got[j][s, b] for j in O}
            x = x[768 * s:768 * s + 768]; good = g.after_stage(v, s, x, D)
            for j in S: g.take_stage(j, a, s, x, D)
        if not good: return g.refused(a)
        a.spent.add(2); g.served += hasattr(a.nonce, "moved")
        if form == "fast":
            like = {(i, n): ring.zero(size) for i in S[:g.f + 1] for n, (ring, size) in enumerate(((B, KEY), (Fq, 11), (FP, 6), (B, KEY)))}, Fq.zero(1280)
            a.first = g.unlock(a, v.d[-1], g.ask(S, "fast", lambda j: g.fast(j, a), lambda j: like, att=a))
            if g.finish(v, a.first): return "signed"
        return g.slow(a)
    def check(g, a, name, before):
        good, m = g.tally(a.S, name, lambda j: (g.view(a, j).d[-1], g.wires(a, g.view(a, j))), before)
        if not good: g.trace(a, name, m)
    def refused(g, a):
        if "audit of refusals" not in g.drop: g.check(a, ("audit", a.name), lambda j: g.step(j, a, ("held",), "audited"))
        return "refused"
    def slow(g, a):
        g.check(a, ("check", a.name), lambda j: g.begin(j, a))
        for j in a.S: g.step(j, a, ("checking",), "passed")
        b, pts = g.fit(a.S, ("b", a.name), B, lambda ev: g.verdict(ev, a.v), g.ask(a.S, "b", lambda j: g.bpoint(j, a), lambda j: B.zero(1), att=a))
        if b.any(): return "refused by the test"
        Pi = dict(list(pts.items())[:g.f + 1]); a.resp = g.ask(a.S, "response", lambda j: g.respond(j, a, Pi), lambda j: Fq.zero(1280), att=a)
        a.vx = H("answer", a.v.d[-1], b"" if "polynomial in masks" in g.drop else [through(B, Pi, x) for x in range(g.f + 1)])
        a.other = hasattr(a, "first") and (a.first != sum(a.resp.values()) % q).any()      # the fast form was spoiled
        if g.finish(a.v, sum(a.resp.values()) % q): return "signed"
        g.dispute(a); return "missed"

    # ---- after a failed tally: an echo, then claims in the clear
    def bare(g, j, a, x):
        if g.mem[j][a.name].state != "echoed" and "echo" not in g.drop and j not in g.cheat: raise Refuse("no echo")
        return x
    def claim(g, a, name, ring, fn): return g.fit(a.S, name, ring, fn, g.ask(a.S, name[0], lambda j: g.bare(j, a, fn(g.me(j))), att=a, what=name))
    def pads(g, a, O, ring, n, label, term, sent):
        sign = lambda j, l, x: ring.sub(ring.zero(n), x) if j > l else x
        cl = g.ask(O, "pads", lambda j: {l: g.bare(j, a, g.stream(g.key(j, l), ring, n, label, j, l)) for l in O if l != j}, att=a)
        bad = [j for j in O if (ring.total(np.stack([term(j)] + [sign(j, l, x) for l, x in cl[j].items()])) != sent(j)).any()]
        if bad: raise Event(bad, at="message")
        for j, l in combinations(O, 2):
            if (cl[j][l] != cl[l][j]).any(): D = H(label, j, l); g.key_dispute(j, l, {j: D, l: D}, {j: cl[j][l], l: cl[l][j]}, lambda i, key, x: g.stream(key, ring, n, label, j, l))
    def trace(g, a, failed, m):
        S, v = a.S, a.v
        g.echo(S, ("echo", a.name), lambda j: g.view(a, j).d[-1], lambda j: g.step(j, a, ("audited", "checking"), "echoing"))
        for j in S: g.step(j, a, ("echoing",), "echoed")
        pts = {}
        for ring, fn in g.wires(a, v).items():
            val, pts[ring] = g.claim(a, ("sum", a.name, ring.name), ring, fn)
            if not val.any(): continue
            if ring is FP: g.pads(a, S, FP, 1, ("mask", v.at[1]), lambda j: lag(FP, 0, j, S) * (pts[FP][j][:1] + v.D) % P, lambda j: a.msgs[j, "D"])
            for s in (0, 1) if ring is B else v.psi if ring is Fq else ():
                for b, at, O in g.blocks(a, s):
                    whole = (lambda ev: g.Wb(ev, a, at)) if ring is B else (lambda ev: g.psi(ev, a, v.c)[at]); told = v.W.reshape(4, -1)[:, at].ravel() if ring is B else v.psi[s][at - 768 * s]
                    om = weights(ring, ring.copies, len(told), v.d[-1], s, b)
                    if g.claim(a, ("block sum", a.name, ring.name, s, b), ring, lambda ev: dot(ring, om, ring.sub(whole(ev), told)))[0].any():
                        p = g.claim(a, ("block", a.name, ring.name, s, b), ring, whole)[1]; kind = "top" if ring is B else "low"
                        g.pads(a, O, ring, len(told), (kind, v.d[0] if ring is B else v.at[s], s, b), lambda j: ring.mul(lag(ring, 0, j, O), p[j]) & (1 if ring is B else -1), lambda j: a.msgs[j, kind, s, b])
        for ring in pts:      # all values are true, so a value in the tally was false
            n = ring.copies; blind = g.claim(a, ("blind", a.name, ring.name), ring, lambda ev: ev.draw(ring, ("blind", failed, v.d[-1]) + g.tag(ring), n, True))[1]
            word = lambda ev: ring.mul(lag(ring, 0, ev.j, S), ev.word(ring, ("word", failed, v.d[-1]) + g.tag(ring), n, S)); wd = g.ask(S, "word", lambda j: g.bare(j, a, word(g.me(j))), att=a, ring=ring)
            bad = [j for j in S if (ring.add(ring.mul(lag(ring, 0, j, S), ring.mul(blind[j], pts[ring][j])), wd[j]) != m[j][ring.name]).any()]
            if bad: raise Event(bad, at="term")
            if ring.total(np.stack(list(wd.values()))).any(): g.accounts(S, ("word", a.name, ring.name, wd), lambda ev: {ring: ring.sub(word(ev), wd[ev.j])})
        raise Event(at="nothing found")

    # ---- lists under masks: the dispute on responses and the audit of an attempt
    def index(g, a):
        used = g.__dict__.setdefault("used", {}).setdefault(a.name[1], set()); free = [i for i in range(MASKS) if i not in used]
        if free: i = free[g.rng.integers(len(free))]; used.add(i); return i
    def show(g, j, a, i, before, after):
        rec, used = g.step(j, a, before, after), g.mem[j]["used", a.name[1]]
        if i not in range(MASKS) and "range of the index" not in g.drop and j not in g.cheat: raise Refuse("index")
        if i in used and "one opening" not in g.drop and j not in g.cheat: raise Refuse("mask")
        used.add(i); return rec
    def mask(g, key, vx, j, l): return g.stream(key, Fq, 1280, ("response", vx), j, l)
    def veil(g, ev, vx, dl, j, l): return ev.own(Fq, ("sketch",) + (() if "view in sketches" in g.drop else (vx, dl)) + (min(j, l), max(j, l)), 3, (j, l))
    def sketch(g, j, a, dl):
        vx = g.mem[j][a.name].vx; om = weights(Fq, 3, 1280, vx, dl)
        return {l: (dot(Fq, om, g.mask(g.key(j, l), vx, j, l)) - g.veil(g.me(j), vx, dl, j, l)) % q for l in a.S if l != j}
    def dispute(g, a):
        i, S, vx = g.index(a), a.S, a.vx
        if i is None: return
        got = a.lists = g.ask(S, "list", lambda j: (lambda x: (x.lists[i], x.salts[i]))(g.show(j, a, i, ("answered",), "disputed")), lambda j: (Fq.zero(1280), b""), att=a, i=i)
        bad = [j for j in S if H("list", a.name, j, i, got[j][1], got[j][0]) != a.notes[j].seals[i]]
        if bad: raise Event(bad, at="list")
        dl = H(a.resp, {j: x[0] for j, x in got.items()}); om = weights(Fq, 3, 1280, vx, dl); sk = g.ask(S, "sketch", lambda j: g.sketch(j, a, dl), lambda j: {l: Fq.zero(3) for l in S if l != j}, att=a, om=om)
        for j, l in combinations(S, 2):
            if (sk[j][l] != sk[l][j]).any():
                D = H(vx, dl, j, l); g.key_dispute(j, l, {j: D, l: D}, {j: sk[j][l], l: sk[l][j]}, lambda _, key, x: (dot(Fq, om, g.mask(key, vx, j, l)) - x) % q, lambda ev: g.veil(ev, vx, dl, j, l))
        def rows(ev):
            j = ev.j; x = dot(Fq, om, (a.resp[j] - got[j][0] - g.cover(ev, a, j, i) - lag(Fq, 0, j, S) * (times(a.v.c, ev.wire(g.k1)) % q)) % q)
            return {Fq: (x - sum((1 if j < l else -1) * (sk[j][l] + g.veil(ev, vx, dl, j, l)) for l in S if l != j)) % q}
        try: g.accounts(S, ("response", a.name, dl, sk), rows)
        except Event as e:
            if e.named or e.late: raise
    def audit(g, a):
        i, S = g.index(a), a.S; dg = H("audit", a.g, a.name, i); a.spent, a.started = {0, 1, 2}, True
        def before(j):
            g.bound(j, a, (a.nonce,) + (a.core if g.mem[j][a.name].state == "ready" else ()))
            g.show(j, a, i, ("ready", "void") + (("opened 0", "stage 1", "release") if "audit before Top" in g.drop else ()), "opening")
            for it in a.core + (a.nonce,): g.mem[j][it.name].state = "dropped"
        g.echo(S, ("opening", a.name), lambda j: dg, before)
        for j in S: g.step(j, a, ("opening",), "echoed")
        def say(j):
            x = g.mem[j][a.name]; pads = {l: g.stream(k, Fq, 1536, ("term", a.name), j, l) for l, k in x.keys.items()} if "pad keys in audits" in g.drop else x.keys
            return g.bare(j, a, Box(kappa=x.kappa, a=x.a, low=x.d if x.void else x.d % OM, u=x.u, keys=pads, list=x.lists[i], salt=x.salts[i]))
        key = Fq.zero(1536) if "pad keys in audits" in g.drop else B.zero(KEY)
        like = lambda j: Box(kappa=B.zero(KEY), a=Fq.zero(1280), low=Fq.zero(1536), u=Fq.zero(1536), keys={l: key for l in S if l != j}, list=Fq.zero(1280), salt=b"")
        cl = a.opened = g.ask(S, "opening", say, like, att=a, i=i); wide = [j for j, c in cl.items() if (c.a >= R17).any() and "forms" not in g.drop]
        if wide: raise Event(wide, at="form")      # a share has 17 bits, and ask has tested that no value is negative
        dw, bad = H(dg, {j: list(vars(c).values()) for j, c in cl.items()}, g.rng.bytes(32)), set()
        zero = lambda ev: Ev(g, ev.l, 0); value = lambda name, ring, fn: g.claim(a, (name[0], a.name) + name[1:], ring, fn)
        chi, wx, wu, wm = (words(40 * 1280, "x", dw) % np.uint64(R17)).astype(np.int64).reshape(40, -1), weights(Fq, 3, 1536, dw), weights(B, 16, 6144, dw), weights(Fq, 3, 1280, dw)
        X = value(("nonce sums",), RR, lambda ev: chi @ ev.wire(a.nonce.x) % R17)[1]; xi = value(("core sums",), Fq, lambda ev: dot(Fq, wx, g.xi(ev, a)))[1]
        keys = {} if "pad keys in audits" in g.drop else {(j, l): value(("pad key", j, l), B, lambda ev: g.padkey(zero(ev), a, j, l))[0] for j, l in combinations(S, 2)}
        for j in S:
            c = cl[j]; y, yp = g.noise(a, j, c.kappa, c.a); d = a.notes[j].cells * OM + c.low
            tests = [value(("coins", j), B, lambda ev: g.kappa(zero(ev), a, j))[0] == c.kappa, RR.mul(lag(RR, 0, j, S), K * X[j] % R17)[:, 0] == chi @ c.a % R17,
                     H("list", a.name, j, i, c.salt, c.list) == a.notes[j].seals[i], value(("mask sums", j), Fq, lambda ev: dot(Fq, wm, g.cover(zero(ev), a, j, i)))[0] == dot(Fq, wm, (y - c.list) % q),
                     (d == q - 1).any() and (d < q).all() if a.notes[j].void else c.low < OM, (c.u >= 0) & (c.u < 16)]
            if j in S[:g.f + 1]: tests.append(value(("dither sums", j), B, lambda ev: dot(B, wu, g.dither(zero(ev), a, j)))[0] == dot(B, wu, B.up(c.u >> np.arange(4)[:, None] & 1).ravel()))
            else: tests.append(c.u == 0)
            if keys: tests += [keys[min(j, l), max(j, l)] == k for l, k in c.keys.items()]; rest = g.rest(a, j, y, yp, c.u, lambda _, l: c.keys[l])
            else:      # the control: pads are claimed, and both ends are compared
                tests += [cl[l].keys[j] == k for l, k in c.keys.items()]
                rest = (g.mv(y) + yp + c.u * inv16 + G2 * (j == S[0]) + sum((1 if j < l else -1) * k for l, k in c.keys.items())) % q
            tests.append(dot(Fq, wx, (d - rest) % q) == -lag(Fq, 0, j, S) * xi[j] % q * inv16 % q)
            if not all(np.all(x) for x in tests): bad.add(j)
        if bad: raise Event(bad, at="audit")

    # ---- the service: batches, attempts, audits and events
    def serve(g, msgs, form="slow", rho=0.0, size=8, cap=400):
        st = g.__dict__.setdefault("st", Box(named=set(), late=set(), spare=[], moved=set(), freed=set(), last=[], ready=[], kits=[], log=Counter(), events=[], order=list(g.all), form=form))
        held = lambda it, M: set(M) <= set(it.holders)
        def kit():
            st.kits = [k for k in st.kits if held(k, st.S)] or [g.kit(st.M) for _ in range(8)]; return st.kits.pop()
        def refill():
            st.M = M = tuple(j for j in g.all if j not in st.named | st.late); st.S = tuple(sorted([j for j in st.order if j in M][:g.T])); pool = [[], [], [x for x in st.spare if held(x, M)]]; st.freed |= {x.name for x in pool[2]}; st.spare = []
            for a in st.last:
                for s, it in enumerate(a.core + (a.nonce,)):
                    if s not in a.spent and held(it, M) and (s == 2 or not a.started or set(a.S) <= set(M)) and not (a.void and s < 2): 
                        pool[s].append(it)
                        if a.S != st.S: it.moved = True; st.moved.add(it.name)
                    elif s not in a.spent: st.log["items lost"] += 1
            plan = [tuple(pool[s].pop() if pool[s] else (g.core, g.core, g.nonce)[s](M) for s in range(3)) for _ in range(max(size, *map(len, pool)))]
            st.last = []
            try: st.last = g.batch(M, st.S, plan)
            except Event:      # a failed batch drops its stage items and frees its nonces
                for row in plan:
                    for s, it in enumerate(row):
                        for j in M: g.mem[j].setdefault(it.name, Box(started=None, att=None)).state = "free" if s == 2 else "dropped"
                st.spare = [row[2] for row in plan]; raise
            st.ready = sorted(st.last, key=lambda a: not a.void)      # void attempts are audited first
        for msg in msgs:
            while cap:
                cap -= 1
                try:
                    if not st.ready: refill()
                    a = st.ready.pop(0)
                    if len(g.__dict__.get("used", {}).get(a.name[1], ())) == MASKS: st.ready = []; continue      # no index is left
                    if a.void or g.rng.random() < rho:
                        g.audit(a); st.log["audits"] += 1; continue
                    end = g.attempt(a, msg, kit, st.form); st.log[end] += 1; st.log["attempts"] += 1
                    if getattr(a, "other", False): st.form = "slow"
                    if end == "signed": st.log["hints"] += a.v.hints; break
                except Event as e:
                    st.events.append(e); st.named |= e.named; st.late |= e.late - e.named; g.out = st.named; st.ready = []
        return st
