"""Moves of a lying coordinator for serac_ring_inputs.py. A play gives True if the move worked."""
from _serac_ring_world import *

SHIFT, E1 = 21 << 56, int(np.flatnonzero(TR2 == 1)[0])
mid = lambda low: np.full(768, q // 2)
line = lambda kind, pts, x: (value(pts, x, 62) if kind == "R" else int(xor(MUL[w2(x, y, tuple(pts)), z] for y, z in pts.items())))
span = lambda v, i: list(v.p.span(*v.p.pos[i]))
near = lambda p: lambda low: np.clip(low, p.Lo + p.margin, q - p.Up - p.margin - 1)
FIVE = dict(N=5, T=3); S1, S2 = (1, 2, 5), (3, 4, 5)
def s2_shows(a, x, z, y, i=0):      # two openings of one block give (c - c')s2 there
    at = span(a, i); J = [a.w.y[v.al]["J"][at] for v in (a, z)]; got = (a.lows[0][at] - z.lows[0][at] - 16 * a.p.om * (J[0] - J[1])) % q
    return bool((x["c"] != y["c"]).any() and (got == 16 * cmul(y["c"] - x["c"], x["key"].s2)[at] % q).all())
diff = lambda a, x, z, y: (a.D - z.D) % 2 ** 62 == int(x["number"][0] - y["number"][0]) % 2 ** 62

# Table D
def dealt(net, how):
    w = World(net, **(dict(pts=(1, 2, 3, 0)) if how == "slot" else {})); m = w.deal[4]["pts"]
    return forges(w.h[1].keys[w.kid], centred(m["s1"]) if how == "slot" else (m["s17"][:, 0].astype(np.int64) + 4) % 2 ** 17 - 4)      # the point 4 is X^2, so coordinate 0 holds the value
def all_values(net, how):
    if how == "groups": w = World(net, g=4); w.nonce(); return shows(w.last, True)
    if how == "wide": w = World(net, N=7, bad=2, f=2, T=5, M=5, g=4); w.nonce(); return shows(w.last, True)      # g fits N - f and not M - f
    if how == "seeds": w = World(net, N=5, bad=2, f=2, T=5, g=3); su = w.setup("seeds", w.profile(f=1, way="seeds")); w.admit(w.kid, su); w.nonce(su=su); return shows(w.last)      # the batch draws on the seeds of its set-up
    if how == "terms": w = World(net, N=7, bad=2, f=2, T=5, M=5, g=3); su = w.setup("groups", w.profile(f=2, T=5, M=7, g=5)); w.admit(w.kid, su); w.nonce(su=su); return shows(w.last, True)
    w = World(net, **({} if how == "stranger" else dict(g=3)))
    if how == "dealt": su = w.dealt_setup()
    if how == "later": su = w.dealt_setup(); w.admit(w.kid, su)
    if how == "first": w.kid = w.new_key(); su = w.dealt_setup(); w.admit(w.kid, su)      # a dealt key has no first set-up
    if how == "none":      # the request to take a deal names a set-up of a stranger, who then deals a later one
        w.kid = w.new_key(setup=w.dealt_setup()); net.eng.keys.setdefault(w.kid, net.eng.keys[next(reversed(net.eng.keys))]); su = w.dealt_setup(); w.admit(w.kid, su)
    if how == "early":      # the cheater takes its deal first and so knows the kid, and callers give their word before the others hold this key
        d = Dealer(net, w.p); [h.dealers.add((w.p.hash, d.key)) for h in w.h.values()]; deal = d.deal(); w.kid = w.h[4].take_deal(**deal[4])
        su = w.dealt_setup(); w.admit(w.kid, su); [must(w.h[j].take_deal(**deal[j])) for j in w.H]
    if how == "origin": su = w.dealt_setup(); w.admit(w.kid, su, origin="own")
    if how == "other run": su = w.setup("groups", run=w.pairs(dealer=b"a stranger")); w.admit(w.kid, su, run=w.run, run_origin="own")
    if how == "stranger":      # a batch of blocks alone, for which the stranger needs no point of the key
        net.bad.add(b"x"); su = w.pairs(w.p.keys | {3: b"x"}, (1, 2, 4)); w.admit(w.kid, su); req = w.ask("blk", ats=[(0, 0)], su=su, skip=(3,)); rid = w.join(req)
        net.eng.join(3, rid, su, **net.eng.jobs[rid]["who"][1]); w.end_(req, rid); return shows(w.last)
    w.nonce(su=su); return shows(w.last)
def known_key(net, how):
    if how in ("groups", "seeds"): w = World(net, N=5, bad=2, key=False, f=2, T=5, g=3, way=how); su = w.setup(how, w.profile(f=1, g=4, way=how)); w.admit(w.p.hash, su)      # a second profile with a smaller f
    elif how == "pair": w = World(net, N=2, key=False, M=3, way="run")
    elif how in ("more", "more dealt"):      # seeds among the holders and one stranger
        w = World(net, key=False, way="seeds"); net.bad.add(b"x"); hs = w.p.keys | {9: b"x"}
        su = w.setup("seeds", run=w.pairs(hs), holders=hs) if how == "more" else w.dealt_setup(terms=w.p.terms("seeds") | dict(holders=hs), known=False); w.admit(w.p.hash, su)
    else: w = World(net, key=False, g=3, way="groups" if how in ("dealt", "origin", "other run") else "run")
    if how == "dealt": su = w.dealt_setup()
    if how == "origin": su = w.dealt_setup(); w.admit(w.p.hash, su, origin="own")
    if how == "other run": su = w.setup("groups", run=w.pairs(dealer=b"a stranger")); w.admit(w.p.hash, su, run=w.run, run_origin="own")
    if how in ("pair", "fail"): su = w.run; w.admit(w.p.hash, su)
    if how == "dealt run": su = w.dealt_setup(terms=w.p.terms("run") | dict(g=4), known=False); w.admit(w.p.hash, su)      # a deal that calls itself a run, with keys of four
    if how == "stranger": net.bad.add(b"x"); su = w.pairs(w.p.keys | {3: b"x"}, (1, 2, 4)); w.admit(w.p.hash, su)
    w.keygen(w.p, su, fail=how == "fail", **{"dealt run": dict(g=4), "stranger": dict(stranger=3)}.get(how, {}))      # the honest holders have stored the key
    return "spoil" in w.end if how == "fail" else shows(w.own, how in ("dealt run", "groups"))
def twice_key(net):
    """The sums of step 2 get four false replies and then the true one, and the holders go back and send steps 3 to 6 again on each. The kept places of step 4 open each time under the same masks.
    A digit plus 1, 2 or 4 shows a carry if this bit is set, and a digit plus 8 wraps if it is 8."""
    w = World(net, key=False, way="run"); e, hs, got = net.eng, w.h.values(), {}; w.admit(w.p.hash, w.run)
    salts = {h.j: must(h.key_salt(prof=w.p.hash, setup=w.run)) for h in hs}; name = [must(h.key_join(salts=salts)) for h in hs][0]; D = e.key_first(name)[0]["D"]
    for d in (1, 2, 4, 8, 0): [must(h.key_sums(name=name, D=(D + d * 0x11111) % q)) for h in hs]; pub, got[d] = must(e.key_kept(name))
    [must(h.key_replies(name=name, told=pub)) for h in hs]; end = must(e.key_last(name)); kid = [must(h.key_end(name=name, rho=end["rho"], t=end["t"])) for h in hs][0]
    low = sum(d * (((got[d]["digits"] ^ got[0]["digits"])[:256, None] >> 4 * np.arange(5) & 2 * d) > 0) for d in (1, 2, 4)).reshape(-1)
    return forges(w.h[1].keys[kid], low + 8 * ((low == 0) & ((got[8]["s"] - got[0]["s"]) % 2 ** 62 > 2 ** 61)) - 4)
def own_key(net):
    """The coordinator replies with the t of a short key of its own, under the true rho."""
    w = World(net, key=False, way="run"); g = stream("own key"); s1, s2 = g.integers(-4, 5, 1280), g.integers(-4, 5, 1536)
    return forges(w.h[1].keys[w.new_key(last=lambda end: (mv(end["rho"], s1) + s2) % q)], s1)
def two_turns(net):
    """Holder 1 takes a profile with another turn of openers, under one key, so one block opens toward holder 1 and toward holder 2."""
    w = World(net, key=False, way="run"); B, e, hs = w.profile(way="run", rot=1), net.eng, w.h.values(); w.admit(w.p.hash, w.run); w.admit(B.hash, w.run)
    salts = {h.j: must(h.key_salt(prof=(w.p, B)[h.j == 1].hash, setup=w.run)) for h in hs}; name = [must(h.key_join(salts=salts)) for h in hs][0]; pub = must(e.key_first(name))[0]
    [must(h.key_sums(name=name, **pub)) for h in hs]; pub = must(e.key_kept(name))[0]; [must(h.key_replies(name=name, told=pub)) for h in hs]; end = must(e.key_last(name)); w.kid, w.su = [must(h.key_end(name=name, rho=end["rho"], t=end["t"])) for h in hs][0], w.run; w.admit(w.kid, w.su)
    a = w.attempts([w.nonce()])[0]; W = np.zeros(1536, np.int64); (m1, x), (m2, y) = w.pick(a, None, W=W), w.pick(a, None, W=W); w.approve(m1); w.approve(m2)
    return s2_shows(View(w, a, [1], p=B).top(m1, W=W).stage(0), x, View(w, a, [2], p=w.p).top(m2, W=W).stage(0), y, 1)
def shown(net, how):
    w = World(net, key=False, way="seeds" if how in ("pieces", "kind") else "run", **(dict(lines="lone") if how in ("lines", "kind") else {}))
    if how == "kind": w.admit(w.p.hash, w.run)      # a run under the way of seeds, whose profile has no tested rule for dealers of lines
    kid = w.new_key(su=w.run if how == "kind" else None); k, a, o = KEYS[0], w.pub, w.own      # the honest holders have stored the key
    Y = (k.s1 + 4).reshape(256, 5) @ 16 ** np.arange(5)
    if how == "pieces": return bool(((a["e2"] - o["r2"] - a["e"][:128] + o["r"][:128]) % P == (k.gam - k.s1[:128]) % P).all())
    if how == "test": return (a["D1"] - a["D2"]) % 2 ** 15 == (int(k.gam[0]) - int((k.gam[1:] ** 2).sum())) % 2 ** 15
    y = (a["D"] + o["V"] - C0)[:256] % q
    if how == "numbers": return bool(((y[0:255:3] - y[1:255:3]) % q == (Y[0:255:3] - Y[1:255:3]) % q).all())
    return forges(w.h[1].keys[kid], (y[:, None] >> 4 * np.arange(5) & 15).reshape(-1) - 4)
def false_key(net, how, f=8):
    wrap = how in ("wrap", "own seeds", "dealt seeds")      # the last two: seeds under a profile whose way is groups, so that no bound on their number was tested
    w = World(net, key=False, **(dict(N=31, bad=f, f=f, T=2 * f + 1, way="seeds" if how == "wrap" else "groups") if wrap else dict(way="seeds" if how == "move" else "run")))
    one = lambda f, by, top=None: lambda a: {f: (a[f] + by * (np.arange(len(a[f])) == 0)) % (top or 2 ** 62)}
    su = w.setup("seeds") if how == "own seeds" else w.dealt_setup(terms=w.p.terms("seeds"), known=False) if how == "dealt seeds" else None
    if su: w.admit(w.p.hash, su)
    kid = w.new_key(su=su, **(dict(full="largest" if f == 8 else "uniform") if wrap else {"move": dict(lie=one("e2", 1, P)), "tie": dict(lie=one("D", 256, q)), "over q": dict(lie=one("D", 200 * q)), "wide": dict(key=WIDE),
                                                            "told": dict(key=WIDE, lie=lambda a: dict(product=1))}[how]))
    k, s17, gam = net.eng.keys[kid]
    return not passes(k.gam) if how in ("wide", "told") else (s17 != k.s1).any() if how in ("tie", "over q") else (gam != k.gam).any()
def known_core(net, how="one"):      # all dealers of a block cheat, so they know it, as on inputs of residues
    w = World(net, dealers=how); v, x = started(w); xi = w.last["xi"]; v.stage(0); at = span(v, 0)
    return bool(((v.low[at] - must(xi.get(w.h[1].atts[v.al]["blocks"][0])) - 16 * v.p.om * w.y[v.al]["J"][at]) % q == -16 * cmul(x["c"], x["key"].s2)[at] % q).all())
def quiet(net):
    w = World(net, noise=1e-12); s = w.p.row.step      # with no noise a response lies on the grid of the nonce but for c s1 and roundings
    def one(): v, x = ready(w, 1); z = centred(sum(v.listed().judged().answered().values())); return forges(w.h[1].keys[w.kid], divide(z - np.rint(z / s) * s, x["c"]))
    return tries(3, one)

# responses and verdicts that must not show
def refused(net, n=1, lie=None, mask=None, D=False, **par):
    """A response although the true test refuses."""
    w = World(net, **par)
    def one():
        v, x = ready(w, 0, lie=lie, mask=mask); return v.true(v.listed().judged(**(dict(D=(v.D + (32 << 56)) % 2 ** 62) if D else {})).answered(), x)      # half a turn on, the 33 cells hold the 31 that refuse
    return tries(n, one)
def bend(net, how, first, **par):
    """Lists that are bent through the value wanted: true on a false D in step 4a, or a response on a refusal in 4c."""
    w = World(net, **par); S = (1, 4) if how == "two" else None
    def one():
        v, x = ready(w, None if first else 0, shift=SHIFT * first, S=S); v.listed(); got, out, c = v.one, {}, v.C[0]
        if not first: got = v.judged().two
        kind, word, pt = ("R", "list", lambda l: got[l][0][2]) if first else ("2", "verdict", lambda l: got[l][0])
        goal = cutto(ONE * u64((v.D + SHIFT - w.kits[v.kit]["const"]) % 2 ** 62), 62) if first else E1; put = lambda l, y: (*got[l][0][:2], y) if first else y
        for j in v.who:
            keep = dict(others=[l for l in v.who if l != j], cheat=v.who[-1:]).get(how, [j]); on_ = lambda l: put(l, line(kind, {0: goal} | {a: pt(a) for a in keep}, l))
            pts = {l: got[l][0] for l in v.S if l != j} | {l: on_(l) for l in v.S if l == c or how == "own" and l != j or how == "others" and l == j}
            if how == "few": pts = {c: pts[c]}
            if how == "reflect": pts = {l: got[j][0] for l in pts}
            macs = v.toward(got, j) | ({l: got[j][1][l] for l in v.who if l != j} if how == "reflect" else {}) | {c: w.h[c].mac(v.copy[c], word, c, j, pts[c])}
            out[j] = must(getattr(w.h[j], "verdict" if first else "respond")(al=v.al, pts=pts, macs=macs))
        w.h[c].atts[v.al] = v.copy[c]
        if first: return verdict_shows(v, out | {c: w.h[c].verdict(al=v.al, pts={l: got[l][0] for l in v.who}, macs={})}, v.D + SHIFT)
        return v.true(out | {c: w.h[c].respond(al=v.al, pts={l: got[l][0] for l in v.who}, macs={})}, x)
    return tries(24 if how == "reflect" else 1, one)
def false_D(net, how):
    w = World(net)
    if how == "const": v, x = started(w); kit = pool(w)[0]; v.masked(kit, shift=SHIFT, const=(w.kits[kit]["const"] + SHIFT) % 2 ** 62)
    elif how == "split":
        v, x = started(w); v.stage(0).reply().stage(1, pool(w)[0]); v.do("stage_reply", lambda j: dict(D=(v.D + SHIFT * (j == 2)) % 2 ** 62), low=v.low); return bool(v.listed().judged([2]))
    else: v, x = ready(w, lie="b1" if how == "b1" else None, shift=SHIFT)
    return verdict_shows(v, v.listed().judged().two, v.D + SHIFT)
def outside(net, how):
    w = World(net, **(dict(margin=0) if how == "margin" else {})); p, w.case_ = w.p, "edge"
    if how in ("margin", "window"): return release(*ready(w, 1, inside=False, margin=0 if how == "margin" else None))
    al = w.attempts([w.nonce()])[0]; J = w.y[al]["J"]
    if how == "line":      # the signers at the points 1 and 2 get low parts that are false by d and 2d, so the line through their points is 0 at 0
        v, x = started(w, al, inside=False); k = pool(w, x, (1,))[0]
        for i in (0, 1): v.stage(i, k if i else None); d = near(p)(v.low) - v.low; v.do("stage_reply", lambda j: dict(low=v.low + min(j, 2) * d), D=v.D if i else None)
        a = v.listed().one; bent = (a[4][0][0], sum(wq(4, j, (1, 2)) * a[j][0][1] % q for j in (1, 2)) % q, a[4][0][2])
        v.one[4] = bent, {j: w.h[4].mac(v.copy[4], "list", 4, j, bent) for j in (1, 2)}; return v.true(v.judged().answered(), x)
    if how == "J":
        v, x = started(w, al, inside=False); up = 4 * (x["low"] < q // 64) - 4 * (x["low"] > q - q // 64); at = iter((up[:768], up[768:]))
        return release(v.masked(pool(w, x, (1,))[0], lambda low: (low + 16 * p.om * next(at)) % q), x, J=J + up)
    v, x = ready(w, 1, al, inside=False, low=near(p)); return release(v, x, **(dict(seed=tuple(0 * y for y in chi(b"", p))) if how == "weights" else {}))
def other_top(w, al, msg, top=None, inside=True):
    """A false top whose challenge is admitted, with its case."""
    for i in range(40):
        W = (w.net.eng.items[al]["W"] if top is None else top).copy(); W[i] = (W[i] + 1) % 16; y = w.case(al, b"\0\0" + msg, W)
        if y["good"] and (y["p"].inside(y["low"]) or not inside): return W, y
    return None, None
def second_top(net, how):
    """All tests run under the challenge of a false top. The true top comes before the call, and under it the test refuses or the low part lies outside the window."""
    w = World(net); w.case_ = "in" if how == "refused" else None; found = []
    ok = lambda k, x: (lambda it: w.p.row.verdict(it["cell"][it["lane"]:][:1], cutto(x["number"] + it["rho"][it["lane"]:][:1], 62))[0])(net.eng.items[k])
    while not found:
        al = w.attempts([w.nonce()])[0]; cases = [(m, x, *other_top(w, al, m)) for m, x in (w.pick(al, None) for _ in range(20)) if how == "refused" or not w.p.inside(x["low"])]
        for _ in range(40 * any(c[3] for c in cases)):
            found = [(k, c) for k in pool(w) for c in cases if c[3] and ok(k, c[3]) and (how == "outside" or not ok(k, c[1]))]
            if found: break
    k, (msg, x, W, y) = found[0]; w.approve(msg); v = View(w, al).top(msg, W=W).masked(k); v.do("top_reply", W=v.W); return release(v, x)
def false_top(net):
    w = World(net); al = w.attempts([w.nonce()])[0]; msg, got = w.pick(al)[0], []; w.approve(msg)
    v = View(w, al).top(msg, W=lambda W: got.extend(other_top(w, al, msg, W)) or must(got[0])); x = got[1]
    return release(v.masked(pool(w, x, (1,))[0]), x) and bool((x["w1"] != net.eng.items[al]["w1"]).any())
def unsigned(net, how):
    """A release that the rule bars, with the signature that follows from it under the stock verifier."""
    w = World(net, **(FIVE if how in ("S", "apart") else {})); return tries(3, lambda: unsigned_once(w, how))
def unsigned_once(w, how):
    al = w.attempts([w.nonce()])[0]; v = View(w, al); ctx = b"c" * 256 if how == "context" else b""
    msg, x = w.pick(al, good=how != "admitted", ctx=ctx); ok = b"approved"
    if how in ("context", "admitted"): w.approve(msg, ctx); v.top(msg, ctx)
    if how == "none": v.top(msg)
    if how == "kid": w.approve(msg, kid=w.new_key()); v.top(msg)
    if how == "S": w.approve(msg, S=S2); v.top(msg)
    if how == "apart": w.approve(msg, S=S2); w.approve(msg, kid=w.new_key()); v.top(msg)      # one approval names the key and another the set
    if how in ("raw", "mu", "ct", "again"): w.approve(ok)
    if how == "raw": v.top(ok, raw=b"\0\0" + msg)
    if how == "mu": k = x["key"]; v.top(ok, mu=message_hash(pk_of(k.rho, k.t), b"", msg))
    if how == "ct": v.top(ok, ct=x["ct"])
    if how == "again":      # the first Top shows w1, and the coordinator picks among approved messages one whose challenge hash begins with a zero byte
        W = v.tops(ok)
        while x["ct"][0]: msg, x = w.pick(al, W=W)
        w.approve(msg); v.top(msg)
    z = centred(sum(v.masked(pool(w, x, (1,))[0]).listed().judged().answered().values()))
    return verifies(w.h[1].keys[w.kid], x["ct"], z, x["w1"], ctx + msg)      # the length 256 is written as 0, so context and message read as one message under no context

# items that serve twice
def twice_nonce(net, how, both=False):
    w = World(net, **(FIVE if how == "sets" else {})); S = S1 if how == "sets" else None; n = w.nonce(S=S); als = how != "side" and w.attempts([n] * (2 if how in ("open", "verdicts") else 1), S=S)
    if how == "sets": b_ = w.attempts([n], S=S2)[0]; return release(*ready(w, 1, als[0], S=S1)) and release(*ready(w, 1, b_, S=S2))
    if how == "verdicts": runs = [ready(w, None, a)[0].listed() for a in als]; return all(verdict_shows(v, v.judged([j]).two, v.D) for j, v in zip((1, 2), runs))
    if how == "open": runs = [ready(w, 1, a) for a in als]; return all(release(*x) for x in runs)
    if how == "side":      # two batches name the nonce side by side, and the second one passes after the first release
        a = w.ask("att", plan=[(n, [None] * 6)]); ra = w.join(a); z = w.ask("att", plan=[(n, [None] * 6)]); rz = w.join(z)
        if both: als = w.end_(a, ra) + w.end_(z, rz); runs = [ready(w, 1, x) for x in als]; return all(release(*x) for x in runs)      # both pass first
        return release(*ready(w, 1, w.end_(a, ra)[0])) and release(*ready(w, 1, w.end_(z, rz)[0]))
    return release(*ready(w, 1, als[0])) and release(*ready(w, 1, w.attempts([n])[0]))
def two_sets(net):
    """A block of three honest signers joins attempts of two other sets. Holder 1 closes the first one, but at this position holders 2 and 3 each open with the cheater alone."""
    w = World(net, **FIVE); x = w.batch("blk", ats=[(0, 1)], S=(1, 2, 3))[0]; W = np.zeros(1536, np.int64); got = []
    als = [(S, w.attempts([w.nonce(S=S)], [[None, x] + [None] * 4], S=S)[0]) for S in ((1, 2, 5), (1, 3, 5))]
    for S, al in als: msg, c = w.pick(al, None, W=W); w.approve(msg, S=S); got += [View(w, al, [S[1]]).top(msg, W=W).stage(0), c]
    return s2_shows(*got, 1)
def twice_block(net, how, both=False):
    w = World(net, **(FIVE if how == "sets" else {})); S = S1 if how == "sets" else None; bl = w.batch("blk", ats=w.p.pos, S=S); n = w.nonce(S=S)
    if how == "side":
        a = w.ask("att", plan=[(n, bl)]); ra = w.join(a); z = w.ask("att", plan=[(w.nonce(), bl)]); rz = w.join(z)
        a = w.end_(a, ra)[0]; late = both and w.end_(z, rz)[0]
        u, x = started(w, a, inside=None); u.stage(0); v, y = started(w, late or w.end_(z, rz)[0], inside=None); return s2_shows(u, x, v.stage(0), y)
    if how == "places":      # one block at two positions of one attempt
        u, x = started(w, w.attempts([n], [bl[:1] * 2 + [None] * 4])[0], inside=None); u.stage(0); i, j = span(u, 0), span(u, 1); J, c = w.y[u.al]["J"], cmul(x["c"], x["key"].s2)
        return bool(((u.low[i] - u.low[j] - 16 * w.p.om * (J[i] - J[j])) % q == 16 * (c[j] - c[i]) % q).all())
    if how == "once": a, z = w.attempts([n, n], [bl, bl])
    else: a = w.attempts([n], [bl], S=S)[0]
    if how in ("open", "sets"): z = w.attempts([w.nonce(S=S and S2)], [bl], S=S and S2)[0]
    if how == "openers":
        W = np.zeros(1536, np.int64); (m1, x), (m2, y) = w.pick(a, None, W=W), w.pick(a, None, W=W); w.approve(m1); w.approve(m2); told = lambda j: {i: (j, 4) for i in range(6)}
        u, v = View(w, a, [1]).top(m1, W=W).stage(0, openers=told(1)), View(w, a, [2]).top(m2, W=W).stage(0, openers=told(2)); return s2_shows(u, x, v, y)
    u, x = started(w, a, S, inside=None); u.stage(0)
    if how == "closed": [h.drop(names=[a]) for h in w.h.values()]; z = w.attempts([n], [bl[:3] + [None] * 3])[0]
    v, y = started(w, z, S and S2, inside=None); return s2_shows(u, x, v.stage(0), y)
def twice_kit(net, how):
    w = World(net, **(FIVE if how == "sets" else {})); S = S1 if how == "sets" else None
    ks = pool(w, S=S, **(dict(count=6, index=[0, 1, 2, 0, 7, 8]) if how == "index" else {})); (u, x), (v, y) = started(w, S=S), started(w, S=S and S2)
    if how == "swap":
        got = []
        for a, k in ((u, ks), (v, ks[1::-1])):
            a.stage(0).reply(); b_ = View(w, a.al, [2]); b_.copy = {4: dict(a.copy[4], xi=dict(a.copy[4]["xi"]), low=list(a.copy[4]["low"]))}; b_.lows = list(a.lows); a.who = [1]
            a.stage(1, k[0]); b_.stage(1, k[1]); [c.do("stage_reply", low=mid(0), D=0) for c in (a, b_)]; e = a.do("call") | {2: b_.do("call")[2]}
            for c in (a, b_): c.one = c.do("lists", lambda j: dict(macs=c.toward(e, j)))
            got.append((tr(a.third(1), 62), tr(b_.third(2), 62)))
        return (got[0][0] - got[1][1]) % 2 ** 62 == int(x["number"][0] - y["number"][0]) % 2 ** 62
    u.masked(ks[how == "index"]); v.masked(ks[dict(index=4, blinds=1).get(how, 0)])      # kits 1 and 7 lie in one lane of two groups that start at index 0
    if how != "blinds": return diff(u, x, v, y)
    om = [read("R", {j: w.h[j].atts[a.al]["om"] for j in (1, 2)}, 1, False) for a in (u, v)]; u.listed(); v.listed()
    return bool((cutto(u.third() - v.third(), 62) == cutto(om[0] - om[1], 62)).all())
def odd_kit(net, how):
    w = World(net); v, x = started(w)
    if how == "fill": k = pool(w, count=2)[0]; v.stage(0).reply().stage(1, (*k[:2], 2)); return v.D == int(x["number"][0])
    if how == "kind": v.masked(w.nonce()); return True
    if how == "pad":
        v.stage(0).reply().stage(1, pool(w)[0]); t, c = w.h[1].atts[v.al], v.copy[4]; own = U(w.h[4].pad(c, (1, 4), None, 1, "mask", bits=62 if on(net, "pad of 62 bits") else 8))[0]
        return (v.sent[1]["D"] + int(own) - tr(mul(weight(0, 1, v.S), t["om"]), 62) + 256) % 2 ** 62 < 512
    p = w.profile(k=320); kid = w.new_key(p); w.admit(kid, w.run); return tries(16, lambda: release(*(lambda a, y: (a.masked(pool(w, kid=kid)[0]), y))(*started(w))))
def split(net, how):
    """Two honest signers list their points on two views, under one blind."""
    w = World(net); n, n2 = w.nonce(), w.nonce()
    if how == "nonce":
        req = w.ask("att", plan=[(n, [None] * 6)]); al = w.end_(req, w.join(req, {2: dict(plan=[(n2, [None] * 6)])}))[0]; msg, x = w.pick(al); w.approve(msg); k = pool(w)[0]
        a = View(w, al).top(msg).stage(0).reply(); z = View(w, al, [2]); z.copy = {4: dict(a.copy[4], nonce=n2)}
        w.h[4].atts[al] = z.copy[4]; w.h[4].stage(al=al, kit=k); om = z.copy[4]["om"]; a.stage(1, k).reply().listed(); b1 = w.h[4].items[k]["b1"]
        one, two = a.third(1), read("R", {2: a.one[2][0][2], 4: cutto(om + b1, 62)}, 1, False); u = [net.eng.items[i]["u"] for i in (n, n2)]
        return (tr(one, 62) - tr(two, 62)) % 2 ** 62 == (int(x["c"] @ (u[0] - u[1])) << 45) % 2 ** 62 != 0
    al = w.attempts([n])[0]; W, k, got = np.zeros(1536, np.int64), pool(w)[0], []      # any top serves as a reply, since lists leave before a test reads it
    while how == "masks" and int(net.eng.items[k]["cell"][0]) not in w.p.cells(0): k = pool(w)[0]      # a kit whose test passes at the D that both signers are told
    if how in ("message", "top", "masks"):      # two messages or two tops, the same later replies, and the true MACs of the other signer
        (m1, x), (m2, y) = w.pick(al, None, W=W), w.pick(al, None, W=W); w.approve(m1); w.approve(m2); W2 = W
        if how == "top": m2, (W2, y) = m1, other_top(w, al, m1, W, False)
        vs = {1: View(w, al, [1]).top(m1, W=W), 2: View(w, al, [2]).top(m2, W=W2)}
        for v in vs.values(): v.stage(0).do("stage_reply", low=mid(0), D=None); v.stage(1, k).do("stage_reply", low=mid(0), D=0)
        def both(what, got, **m):      # each view gets the message of the other honest signer
            see = lambda j: got[j] | {3 - j: got[3 - j][3 - j]}
            return {j: v.do(what, lambda i: dict(macs=v.toward(see(j), i)) | {f: {l: z[0] for l, z in see(j).items() if l != i} for f in m}) for j, v in vs.items()}
        one = both("lists", {j: v.do("call") for j, v in vs.items()})
        if how != "masks":
            for j, v in vs.items(): v.one = one[j]
            return (tr(vs[1].third(1), 62) - tr(vs[2].third(2), 62)) % 2 ** 62 == int(x["number"][0] - y["number"][0]) % 2 ** 62 != 0
        true = sum(w.h[j].atts[al]["y"] + cmul(c["c"], w.h[j].keys[w.kid]["pts"]["s1"] * wq(0, j, w.S) % q) for j, c in ((1, x), (2, y))) % q
        z = both("respond", both("verdict", one, pts=1), pts=1); own = lambda j: w.h[4].pad(vs[j].copy[4] | ({"d": al} if "masks read d" in net.drop else {}), (j, 4), q, 1280, "release")
        return bool(((z[1][1] + z[2][2] + own(1) + own(2)) % q == true).all())      # one sum of shares under two challenges
    for j in (1, 2):
        msg, x = w.pick(al, None, W=W); w.approve(msg); v = View(w, al, [j]).top(msg, W=W).masked(k, mid); e = v.do("call")
        v.one = v.do("lists", lambda i: dict(macs=({l: m for l, m in e[i].items()} if how == "reflect" else {}) | ({4: e[4][i]} if i != 4 else {}))); got.append(tr(v.third(j), 62) - int(x["number"][0]))
    return (got[0] - got[1]) % 2 ** 62 == 0
def bare(net, first):
    w = World(net)
    if not first: return all((lambda v, x: read("2", {j: y[0] for j, y in v.listed().judged().two.items()}, 1, False) == MUL[TH2[0], IN2[int(w.p.row.verdict(net.eng.items[v.kit]["cell"], np.array([v.D] * 3, u64)) @ (1 << np.arange(3)))]])(*ready(w)) for _ in range(6))
    v, x = ready(w); k = w.kits[v.kit]; rest = v.listed().third() - (k["fac"][:, None] * mul(THETA[0], k["roots"] @ IN)).sum(0); base, got = list(mul(THETA[0], IN)) + [DUAL[0]], 0
    for i in range(45):
        fit = [c for c in range(16) if ((sum(base[l] * u64(c >> l & 1) for l in range(4)) ^ rest >> u64(i)) & u64(1) == 0).all()]
        if len(fit) != 1: return False
        rest = rest - sum(base[l] * u64(fit[0] >> l & 1) * k["fac"][i] * ~(u64(2) * k["roots"][i, l]) for l in range(3)) - base[3] * u64((fit[0] >> 3) << i); got += (fit[0] >> 3) << i
    return got == w.p.row.g * int(x["nu"] @ x["nu"]) % 2 ** 45
def false_u(net):
    w = World(net); n = w.nonce(run=dict(lie="u")); return release(*ready(w, 1, w.attempts([n])[0]))
def off_grid(net): w = World(net); al = w.attempts([w.nonce()], run=dict(lie="J"))[0]; return release(*ready(w, 1, al)) and net.eng.items[al]["false"]
def foreign(net, item, how):
    """An item of a second key. In the case "both" it also comes from another set-up, which the adversary has dealt, so it knows the item."""
    w = World(net, **(dict(g=3) if how == "both" else {})); o = dict(kid=w.new_key()) | (dict(su=w.dealt_setup()) if how == "both" else {})
    if how == "both": [h.named.add((w.p.hash, b"a stranger")) for h in w.h.values()]      # the profile names this dealer
    w.admit(o["kid"], o.get("su", w.su))
    if item == "non":
        n = w.nonce(**o); seen = shows(w.last); v, x = ready(w, 1, w.attempts([n])[0]); y = net.eng.items[n]
        return release(v, x) and (seen if how == "both" else bool((y["u"] != star(y["x"], x["key"].s1)).any()))
    if item == "kit": k = pool(w, **o)[0]; seen = shows(w.last); v, x = started(w); return seen and (v.masked(k).D - int(net.eng.items[k]["rho"][0])) % 2 ** 62 == int(x["number"][0])
    bl = w.batch("blk", ats=[(0, 0)], **o); seen = shows(w.last); v, x = started(w, w.attempts([w.nonce()], [bl + [None] * 5])[0], inside=None); v.stage(0); at = span(v, 0)
    return seen and bool(((v.low[at] - net.eng.items[bl[0]]["xi"] - 16 * v.p.om * w.y[v.al]["J"][at]) % q == -16 * cmul(x["c"], x["key"].s2)[at] % q).all())
def few(net): w = World(net, g=3); w.nonce(prep=w.S); return shows(w.last, True)
def two_prepare(net): w = World(net); w.nonce(S=(1, 4), prep=(1, 4)); return shows(w.last)      # a batch among f + 1 holders
def same_noise(net):      # two releases of one batch, whose difference lies on the grid of the nonces but for (c - c')s1
    w = World(net); s = w.p.row.step
    def one():
        got = [(centred(sum(v.listed().judged().answered().values())), x["c"]) for a in w.attempts([w.nonce(), w.nonce()]) for v, x in [ready(w, 1, a)]]; d = got[0][0] - got[1][0]
        return forges(w.h[1].keys[w.kid], divide(d - np.rint(d / s) * s, got[0][1] - got[1][1]))
    return tries(3, one)
def hidden(net, **par):
    """Under all rules the view fixes the deals of the cheaters, and no sum of the drawn outputs."""
    w = World(net, **par); w.nonce(); runs = [(w.last, w.p.M)] + ([(w.own, w.p.N)] if w.p.way != "dealer" else [])
    return all(out == 0 and fixed * M == dealt * len(w.C) * (dealt > 1) and dealt > 0 for x, M in runs for dealt, fixed, out in [x["view"]()])
def dropped(net):
    """Under all rules the coordinator drops each attempt after Top unless its challenge hash begins with four zero bits. It gives the number of attempts opened up to a signature."""
    w = World(net); w.case_ = None; msg, n = b"approved", 0; w.approve(msg)
    while True:
        for al in w.attempts([w.nonce()] * 3):
            n += 1; v = View(w, al); x = w.case(al, b"\0\0" + msg, v.tops(msg))
            try:
                if x["ct"][0] > 15: raise Stop
                v.do("top_reply", W=v.W); z = centred(sum(v.masked(pool(w)[0]).listed().judged().answered().values()))
                if verifies(w.h[1].keys[w.kid], x["ct"], z, x["w1"], msg): return n
                break
            except Stop: [h.drop(names=[al]) for h in w.h.values()]
            if w.h[1].items[w.y[al]["nonce"]]["state"] == "spent": break
def reflected(net, count):
    """Constant lists with a signer's own MACs, on refusals: how many have the trace 1."""
    w = World(net); n = 0
    for _ in range(count):
        v, x = ready(w, 0); got = v.listed().judged().two; c = v.C[0]
        n += sum(w.h[j].respond(al=v.al, pts={l: got[j][0] for l in v.S if l != j}, macs={l: got[j][1][l] for l in v.who if l != j} | {c: w.h[c].mac(v.copy[c], "verdict", c, j, got[j][0])}) is not None for j in v.who)
    return n

# moves that a rule bars and that gain nothing in this model: a play gives True if the honest holders went along
def along_key(net, how):
    w = World(net, key=False, **dict(terms=dict(g=3), over=dict(way="seeds")).get(how, dict(way="run")))
    if how == "over": k, _, gam = net.eng.keys[w.new_key(lie=lambda a: dict(e2=a["e2"] + 2 * P))]; return bool((gam == k.gam).all())      # the integer is formed modulo P, so the stored Gamma is true
    if how == "over q": k, s17, _ = net.eng.keys[w.new_key(lie=lambda a: dict(D=a["D"] + q))]; return bool((s17 == k.s1).all())      # the fold keeps its first name while 8191 (Q + 1) stays under c0, so on replies of under 30 bits
    if how == "terms":      # holder 2 joins with keys of two, and the others with keys of three
        other = w.profile(g=2); salts = {j: h.setup_salt(prof=(w.p, other)[j == 2].hash) for j, h in w.h.items()}
        return len({must(h.setup_join(kind="groups", run=w.run, salts=salts)) for h in w.h.values()}) == 1
    if how == "more": su = w.pairs(w.p.keys | {9: b"x"}); w.admit(w.p.hash, su); return bool(w.keygen(w.p, su))
    d = Dealer(net, w.p); [h.dealers.add((w.p.hash, d.key)) for h in w.h.values()]; return all(must(w.h[j].take_deal(**m)) for j, m in d.deal().items())
def along_batch(net, how):
    w = World(net, **(dict(g=3, two=how != "g") if how in ("g", "two", "split", "three") else dict(N=5, M=4) if how.startswith("prep") else {})); empty, o = [None] * 6, dict(prep=(1, 2, 4, 5))
    if how == "more": su = w.pairs(w.p.keys | {9: b"x"}); w.admit(w.kid, su); return bool(w.nonce(su=su))
    if how in ("g", "two", "split"): return bool(w.nonce(**(dict(other={2: dict(g=2)}) if how == "split" else dict(g=2))))
    if how == "three": w.admit(w.kid, w.run); return bool(w.nonce(su=w.run, g=3))      # keys of three, which the profile admits, under the name of a run
    if how == "range": return bool(w.batch("blk", ats=[(0, 7)]))
    if how == "places": x = w.batch("blk", ats=[(0, 0)], other={2: dict(ats=[(0, 2)])})[0]; return w.h[1].items[x]["at"] != w.h[2].items[x]["at"]
    if how == "prep blk": return bool(w.attempts([w.nonce()], [w.batch("blk", ats=[(0, 0)], **o) + empty[1:]]))
    if how == "prep kit": v, x = started(w); return release(v.masked(pool(w, x, (1,), **o)[0]), x)
    if how == "pool": v, x = started(w); k = pool(w, x, (1,))[0]; [h.drop(names=[k[0]]) for h in w.h.values()]; return release(v.masked(k), x)
    if how == "D": v, x = started(w); v.stage(0).reply().stage(1, pool(w, x, (1,))[0]); v.do("stage_reply", low=v.low, D=v.D + 2 ** 62); return release(v, x)
    n = w.nonce(**(o if how == "prep non" else {}))
    if how == "top": al = w.attempts([n])[0]; W = net.eng.items[al]["W"].copy(); W[0] += 16; return release(*ready(w, 1, al, W=W))
    if how == "first":      # nobody adds the constant, so the sum of the shares leaves the grid of its nonce by a public amount
        al = w.attempts([n], first=3)[0]; return bool(abs(centred(w.y[al]["y"] - np.rint(q * (w.p.row.k * net.eng.items[n]["x"] % 2 ** 17) / 2 ** 17).astype(np.int64))).max() > q // 4)
    if how in ("many", "prep non"): return release(*ready(w, 1, w.attempts([n] * (4 if how == "many" else 1))[-1]))
    a = w.ask("att", plan=[(n, empty)]); ra = w.join(a)
    if how == "failed": w.end_(a, ra, strict=False, fail=True); return release(*ready(w, 1, w.attempts([n])[0]))
    if how == "void": w.end_(a, ra, void=(0,)); return release(*ready(w, 1, (w.last["g"], "att", 0)))
    [w.h[j].drop(names=[ra]) for j in w.H]; must(all(ra in w.h[j].pending for j in w.H)); return release(*ready(w, 1, w.end_(a, ra)[0]))
