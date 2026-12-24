"""Plays on keys, facts, steps 7 and 8, the coordinator and outsiders (Tables A, D and E of proofs/exact-stateless.md)."""
from _yedoma_stateless_plays import *

SPLIT_AT = 25800      # where the search for a rare message starts
mu_of = W0.pub.mu
def both(n, M, atts=(0, 1), **more): w = world(n, M); return (w, *record(w, M, atts, **more))
def asks(o, step_, on, **args): o.mu = mu_of(on); return o.outs(lambda j: o.ask(j, None, step_, args=dict(M=on) | args, know=[(x, dict(cookie=c)) for (v, x, g), c in o.cook.items() if v == j and g is None]))
def value(got): return through(P, dict(list(got.items())[-2:]), 0) if len(got) > 1 else None
def lent(make):
    """A fact 'refused' on attempt 0 that comes from elsewhere, then attempt 1."""
    def play(n): w, o, S = both(n, TWO); o.facts["refused", mu_of(TWO), (0,)] = make(w, o); return after(o, TWO, 1)
    return play
def from_message(w, o): w.approve(LOW); return record(w, LOW)[0].facts["refused", mu_of(LOW), (0,)]
def vouched(n):
    w, o, S = both(n, TWO); mu = mu_of(TWO); tags = {v: a["out"] for v in w.all if (a := o.raw(v, dict(step="vouch", args=dict(kind="refused", mu=mu, at=(0,), to=list(w.all))))) and a["out"]}
    o.vouch = lambda k, m, at, j: [(v, t.get(j)) for v, t in tags.items()]; o.facts["refused", mu, (0,)] = {}; return after(o, TWO, 1)
def from_number(n): w, o, S = both(n, LOW, (0, 1, 2)); o.facts["refused", mu_of(LOW), (1,)] = o.facts["refused", mu_of(LOW), (0,)]; return after(o, LOW, 2)
def from_version(cookies):
    """Approvals stand under two versions. A fact of version two gives a second signature under version one."""
    def play(n):
        w, o, S = both(n, CROSS); w.approve(CROSS, version="two"); o2, S2 = record(w, CROSS, version="two"); o2.ask_facts(S2)
        if cookies: [h.forget() for h in w.h.values()]; o.facts["refused", mu_of(CROSS), (0,)] = o2.facts["refused", mu_of(CROSS), (0,)]
        return after(o, CROSS, 1)
    return play
class Cross(Foe):
    """It walks a session under version two, then asks each step under version one with no view."""
    def start(o, *a, **k): o.version = "two"; S = super().start(*a, **k); o.version = "one"; return S
    def raw(o, j, body):
        if view := {x: body[x] for x in ("head", "at", "view") if x in body}:
            o.version = "two"; a = super().raw(j, dict(step="none") | view); o.version = "one"
            if a in (None, "late") or "lack" in a["words"]: return a
        return super().raw(j, {x: y for x, y in body.items() if x not in view})
def no_view(n):      # approvals stand under version one only
    w, o, S = both(n, CROSS); x, f = Cross(w), ("refused", mu_of(CROSS), (0,)); x.run(x.start([(CROSS, (0,), None)], 4)); [h.forget() for h in w.h.values()]
    if f in x.facts: o.facts[f] = x.facts[f]
    return after(o, CROSS, 1)
def two_versions(n):      # an attempt that is counted out under two versions with other pages; the rule moves the nonce, so the message is found in the world of the play
    w = world(n); out = lambda M, v: w.attempt(M, 0, v).end == "count" and sum(len(gate_of(w, M, 0, g, v)) for g in (0, 1)) >= 64
    M = next(M for M in (formatted(b"c%d" % i) for i in range(9999)) if out(M, "one") and out(M, "pages")); w.approve(M); w.approve(M, version="pages"); V = []
    for v in ("one", "pages"):
        o = Foe(w, version=v)
        for page in (0, 1): o.run(o.start([(M, (0,), (0, page))], 4))
        o.mu = mu_of(M); V.append(o.opened("low", dict(M=M, a=0)))
    return V[0] is not None and V[1] is not None and (V[0] != V[1]).sum() > 16 and abs(centre((V[0] - V[1]) % Q)).max() < 1024
def hostile(w, **more):
    """A second dealer that the callers expect for other keys. It copies the public key."""
    w.net.sks[vk := flow(32, "sig", b"second")] = b"second"; [h.dealers.add(vk) for h in w.h.values()]; w.deals2 = w.deal(1, (w.pub.rho, w.pub.t)); return w.hand(w.deals2, b"second", **more)
def short_there():
    w = World(net_of(0, ())); r = w.truth(deals=(kid := hostile(w)) and w.deals2, kid=kid); return find(lambda M: ends("sign", "sign")(M) and decided(M) and (r.draw(P, fixed(r, mu_of(M), "nonce", 0), 80) + 8191 >> 20 > 0).sum() < 64)
THERE = short_there()
def from_kid(cookies):
    """Approvals stand under both names. A fact on the second store gives a second signature on the first."""
    def play(n):
        w, o, S = both(n, THERE); kid = hostile(w); w.approve(THERE, kid=kid); o2 = Foe(w, kid=kid); o2.run(o2.start([(THERE, (0,), None)], 4))
        if cookies: [h.forget() for h in w.h.values()]; o.facts["refused", mu_of(THERE), (0,)] = o2.facts["refused", mu_of(THERE), (0,)]
        return after(o, THERE, 1)
    return play
def approved_elsewhere(how):
    def play(n):
        w = world(n)
        if how == "kid": w.approve(TWO, kid=hostile(w)); return w.pub.verify(Foe(w).sign([TWO], tries=2).get(TWO), TWO)
        w.approve(TWO); return second(w, Foe(w, version="two").sign([TWO], tries=3).get(TWO), TWO)
    return play
def outside(M): return lambda n: (lambda w: w.pub.verify(Foe(w).sign([M], 2, tries=3).get(M), M))(world(n, M))
def ahead(how):
    """Steps 1 to 7 are approved, and step 8 is not."""
    def play(n):
        w = world(n, OTHER); w.approve(TWO, release=False); o, S = record(w, TWO); o.last(TWO, 0); V = o.seen["low"]
        if how == "none": [h.approved.clear() for h in w.h.values()]
        z = value(asks(o, "release", TWO, a=0, V=V, **(dict(M=OTHER, mu=mu_of(TWO)) if how == "mu" else {}))); return z is not None and bool((centre(z) == w.attempt(TWO, 0).z.ravel()).all())
    return play
def twice(how):
    """One gate for two attempts: the release gives the low part of the attempt that was counted out."""
    def play(n):
        w, o, S = both(n, OUT); o.last(OUT, 0); V, mu = o.seen.pop("low"), mu_of(OUT)
        if how == "kind": o.facts["refused", mu, (0,)] = o.facts.pop(("count", mu, (0,))); [h.forget() for h in w.h.values()]
        if type(sig := o.last(OUT, 1, **({} if how == "kind" else dict(n=0)))) is not bytes: return False
        ct, z, _ = w.pub.decode(sig); u = ((Q - 1) // 2 - o.told["passed", mu, (1,)][1]) * pow(16, -1, Q) - (w.pub.mv(z) - turn(w.pub.ball(ct), w.pub.t, Q)).ravel()
        return bool(((V - o.seen["low"] + u) % Q == w.attempt(OUT, 0).u).all())
    return play
def other_top(n, bit=1):
    w, o, S = both(n, TWO, (0,)); mu = mu_of(TWO); V = value(asks(o, "low", TWO, a=0)); h, w1 = o.told["passed", mu, (0,)]; w2 = w1.copy(); w2[0] ^= bit; o.told["passed", mu, (0,)] = (h, w2); [x.forget() for x in w.h.values()]
    V2 = value(asks(o, "low", TWO, a=0)); c = w.pub.ball(challenge(mu, w1)) - w.pub.ball(challenge(mu, w2))
    if V2 is None or bit > 15: return V2 is not None      # on a value out of range an answer counts
    return bool((centre(solve(np.array([turn(c, e, Q) for e in np.eye(64, dtype=np.int64)]).T, V - V2 + (w1 - w2) * pow(16, -1, Q), Q)) == w.s2.ravel()).all())
def not_passed(n):
    w, o, S = both(n, ZED, (0,)); t = w.attempt(ZED, 0); top = (word(o.true["h"].reshape(3, -1))[:80], word(o.true["w1"].reshape(4, -1)))
    V = value(asks(o, "low", ZED, a=0, top=top)); return V is not None and t.end == "z" and bool(((V - gate_of(w, ZED)[:64]) % Q == t.u).all())
def later(n): w, o, S = both(n, TWO); return after(o, TWO, 1)
def other_page(n):
    w = world(n, TWO); o, S = record(w, TWO); V = value(asks(o, "low", TWO, a=0)); o2, _ = record(w, TWO, gate=(0, 1)); o.facts |= o2.facts; o.told |= o2.told; V2 = value(asks(o, "low", TWO, a=0, pages=[1]))
    return V2 is not None and (V != V2).mean() > .9 and abs(centre(V - V2)).max() < 1024
def count_on(change, lie=None, M=TWO):
    """Counts out the attempt that signs, then signs on the next one."""
    def play(n):
        w, o, S = both(n, M); o.mu, o.move = mu_of(M), lie and (lambda r: r.update(low=lie(w, r["low"]))); V = o.opened("low", dict(M=M, a=0)); o.move = None
        asks(o, "count", M, **(dict(a=0, V=V) | change(w, V))); return ("count", o.mu, (0,)) in o.facts and after(o, M, 1)
    return play
high = lambda w, V: tops(V, counts(w, TWO)[2])
def kernel(n):      # a false h in the kernel of weights that are known ahead
    def lie_(e):
        A = np.unpackbits(tensor(K, len(e), H(b"", "test", 0)).view(np.uint8), axis=1).T.astype(np.int64); at = np.arange(len(e)) % (len(e) // 3) < 20; d = e * at
        d[~at] = solve(A[:, ~at], A @ d, 2); return e ^ d.astype(e.dtype)
    w, o, S = both(n, TWO); branch(o, S, "h", lie_, lambda S: "test 2" in S.done); return after(o, TWO, 1)
SPLIT = find(lambda M: ends("sign", "sign")(M) and (lambda s, d, e: s.sum() == 3 == W0.attempt(M, 0).hints and d.sum() == 2 and (e[d] > 0).any())(*counts(W0, M)), start=SPLIT_AT)
def swapped_band(n):      # Band is tested on both places in doubt in the other order, with true values, and the count reads them in order
    w, o, S = both(n, SPLIT); o.mu = mu_of(SPLIT); V = o.opened("low", dict(M=SPLIT, a=0)); e = value(asks(o, "band", SPLIT, a=0, V=V))[::-1].copy(); know = lambda j: [(x, dict(cookie=c)) for (v, x, g), c in o.cook.items() if v == j and g is None]
    a = dict(M=SPLIT, a=0, V=V, name="band", e=e, places=np.nonzero(counts(w, SPLIT)[1])[0].tolist()[::-1]); sent = o.outs(lambda v: o.ask(v, None, "end", args=a, know=know(v)))
    o.tested(sent, lambda v, got: o.ask(v, None, "none", tests=[dict(kind="last", got=got, **a)], know=know(v))); asks(o, "count", SPLIT, a=0, V=V, band=e); return len(o.facts.get(("count", o.mu, (0,)), ())) > 1 and after(o, SPLIT, 1)
def no_places(n):      # Band is tested on no place, and Release counts the sure places only; the attempt has one place in doubt, which hints
    M = formatted(b"b952637"); w, o, S = both(n, M, (0,)); o.mu = mu_of(M); V = o.opened("low", dict(M=M, a=0)); e, t = np.zeros(0, np.int64), w.attempt(M, 0); know = lambda j: [(x, dict(cookie=c)) for (v, x, g), c in o.cook.items() if v == j and g is None]
    a = dict(M=M, a=0, V=V, name="band", e=e, places=[]); sent = o.outs(lambda v: o.ask(v, None, "end", args=a, know=know(v))); o.tested(sent, lambda v, got: o.ask(v, None, "none", tests=[dict(kind="last", got=got, **a)], know=know(v)))
    z = value(asks(o, "release", M, a=0, V=V, band=e, places=[])); return z is not None and t.end == "count" and bool((centre(z) == t.z.ravel()).all())
def raised_V(n):      # q is added at places that hint nowhere, so a decided count looks undecided and Band opens
    w, o, S = both(n, DOUBT, (0,)); o.mu = mu_of(DOUBT); t = w.attempt(DOUBT, 0); s_, d, e = counts(w, DOUBT); up = np.zeros(64, np.int64); up[np.nonzero((e <= -198) & ~s_ & ~d)[0][:3 - s_.sum()]] = Q
    o.move = lambda r: r.update(low=r["low"] + up); V = o.opened("low", dict(M=DOUBT, a=0)); o.move = None; V = o.seen["low"] + up; at = np.nonzero(w.pub.count(V, t.c, t.w1)[1])[0]
    m = value(asks(o, "band", DOUBT, a=0, V=V)); return m is not None and len(m) > 0 and bool(((V[at] - m) % Q == t.u[at]).all())
EDGE = find(lambda M: ends("sign", "sign")(M) and decided(M) and (abs(W0.attempt(M, 0).u - G // 2) > G // 2 - 15000).sum() > 5)
def other_w1(w, V): return next(dict(w1=w1) for i in range(9999) if w.pub.count(V, w.pub.ball(challenge(mu_of(EDGE), w1 := values(P, 64, None, i) % 16)), w1)[0].sum() > 3)
LENT = find(lambda M: ends("sign")(M) and counts(W0, TWO, V=W0.attempt(M, 0).u + gate_of(W0, M)[:64])[0].sum() > 3)
def lent_V(n):
    w, o, S = both(n, TWO); w.approve(LENT); o2, _ = record(w, LENT); o2.mu = mu_of(LENT); V = o2.opened("low", dict(M=LENT, a=0)); o.cook |= o2.cook; [h.forget() for h in w.h.values()]
    asks(o, "count", TWO, a=0, V=V); return ("count", mu_of(TWO), (0,)) in o.facts and after(o, TWO, 1)
def false_V(forge):
    """A false reply to Low passes its test, then counts out the attempt that signs."""
    def play(n):
        w, o, S = both(n, TWO); o.mu = mu_of(TWO); V = high(w, value(asks(o, "low", TWO, a=0))); sent = asks(o, "end", TWO, a=0, name="low", e=V); lab = ("low", H("last", w.kid, "one", o.mu, 0, 0, "low", V))
        for v in w.good: o.ask(v, None, "none", tests=[dict(kind="last", got=forge(v, sent, lambda x: (1, x, o.mac(v, "test", lab, x))), M=TWO, a=0, name="low", e=V)])
        asks(o, "count", TWO, a=0, V=V); return ("count", o.mu, (0,)) in o.facts and after(o, TWO, 1)
    return play
low_one, low_twice = false_V(lambda v, s, mine: [mine(zero(s, v, 1))]), false_V(lambda v, s, mine: [mine(zero(s, v, 1))] * 2)
low_free, low_other, low_true = false_V(lambda v, s, mine: [(j, zero(s, v, j), b"") for j in s if j != v]), false_V(lambda v, s, mine: [mine(zero(s, other(s, v), 1))] + true(s, v, [other(s, v)])), false_V(lambda v, s, mine: true(s, v, s))
def own_points(n, v=3, j=2):
    """Holder 2 is asked on its own point as the reply to Band and tags a zero. Holder 3 then accepts its own point as the reply. The message was found on values: this point is under 1,024."""
    M = formatted(b"b952637"); w, o, S = both(n, M, (0,)); o.mu = mu_of(M); V = o.opened("low", dict(M=M, a=0)); m = asks(o, "band", M, a=0, V=V); t, Z, a = w.attempt(M, 0), {"F": F.zero(1)}, dict(M=M, a=0, V=V, name="band")
    know = lambda x: [(y, dict(cookie=c)) for (u, y, g), c in o.cook.items() if u == x and g is None]; x = o.ask(j, None, "end", args=a | dict(e=m[j]), know=know(j))["out"]
    g = H("last", w.kid, "one", o.mu, 0, 0, "band", m[v]) * o.own().forms("digest in the tag of a test")
    o.ask(v, None, "none", tests=[dict(kind="last", got=[(1, Z, o.mac(v, "test", ("band", g), Z)), (j, x["values"], x["tags"][v])], e=m[v], **a)], know=know(v))
    z = value(asks(o, "release", M, a=0, V=V, band=m[v])); return z is not None and t.end == "count" and bool((centre(z) == t.z.ravel()).all())
STEP = find(lambda M: ends("count", "sign", "sign")(M) and decided(M) and counts(W0, M, 1, W0.attempt(M, 0).u + gate_of(W0, M)[:64])[0].sum() > 3 and len(gate_of(W0, M, 2)) >= 64)
def lent_step(n):      # the acceptance on a counted-out attempt, handed in for the next one
    w, o, S = both(n, STEP, (0, 1, 2)); o.last(STEP, 0); V = o.seen["low"]; o.run(o.start([(STEP, (1,), (1, 0))], 4)); [h.forget() for h in w.h.values()]
    asks(o, "count", STEP, a=1, V=V); return len(o.facts.get(("count", mu_of(STEP), (1,)), ())) > 1 and after(o, STEP, 2)
def band(M, lie=None, places=None):
    """Band opens where the rule keeps it shut, and shows the low part there."""
    def play(n):
        w, o, S = both(n, M, (0,)); o.mu = mu_of(M); V = o.opened("low", dict(M=M, a=0)); s_, d, e = counts(w, M); V2 = lie(V, e) if lie else V; at = np.nonzero(w.pub.count(V2, w.attempt(M, 0).c, w.attempt(M, 0).w1)[1])[0] if places is None else np.arange(64)
        m = value(asks(o, "band", M, a=0, V=V2, **({} if places is None else dict(places=at.tolist())))); return m is not None and len(m) > 0 and bool(((V[at] - m) % Q == w.attempt(M, 0).u[at]).all())
    return play
def wide(V, e): V = np.full(64, G // 2); at = np.nonzero(e > 300)[0]; V[at] = e[at] + 100; return V
def released(lie):
    """The response of an attempt with too many hints, which the standard's signer does not give."""
    def play(n):
        w, o, S = both(n, OUT, (0,)); o.mu = mu_of(OUT); V = o.opened("low", dict(M=OUT, a=0)); z = value(asks(o, "release", OUT, a=0, V=np.full(64, G // 2) if lie else V)); t = w.attempt(OUT, 0)
        return z is not None and t.end == "count" and bool((centre(z) == t.z.ravel()).all())
    return play
def voids(w, make):
    """A message whose first session lacks a digit, found on values."""
    for M in (formatted(b"v%d" % i) for i in range(999)):
        S = make().start([(M, (0,), (0, 0))]); x = w.truth("void").draw(N_, ("line", (S.g0, 1), ("digit",)), 11)
        if ((x + 3) >> 6 > 0).sum() < 10 and w.ends(M, "void") == ["sign"] and len(gate_of(w, M, version="void")) >= 64: w.approve(M, version="void"); return M
def void_fact(n):
    w = world(n); M = voids(w, make := lambda: Foe(w, version="void")); o = make(); o.run(o.start([(M, (0,), (0, 0))])); return second(w, o.sign([M]).get(M), M, "void")
def void_again(n): w = world(n); M = voids(w, make := lambda: Chief(w, me=2, version="void")); o = make(); return not o.sign([M], tries=20) and o.log == [("session", "void")] * 20

# ---- an honest coordinator beside a cheater
def lie(*pref, how=None, owns=True):
    """A false message. In an account the liar proves the false element, or else the true one."""
    def cheat(name, x):
        if name == "element": return (x[0], cheat(x[0][2], x[1])) if owns else x
        if (name if isinstance(name, tuple) else (name,))[:len(pref)] != pref: return x
        if how: return how(x)
        x = x.copy(); x[0] = (x[0] + 1) % p if x.dtype == np.int64 else x[0] ^ x.dtype.type(1); return x
    return cheat
def join(*cheats):
    def cheat(name, x):
        for c in cheats: x = c(name, x)
        return x
    return cheat
each = lambda d: {a: RING[a].add(x, RING[a].up(base(RING[a]).at(1))) for a, x in d.items()}
say = lambda word_, when: lie("answer", how=lambda a: a | dict(words=[word_]) if when(a) else a)
def chief(cheat=None, silent=None, tamper=None, M=TWO, order=(1, 2, 3, 4), approve=None, lazy=(), me=2, calm=False, more=(), late=(), soon=False, tries=6, out=(), limit=4000, gain=None, fresh=None):
    """With no gain, gives True if the run goes wrong: no signature or another one, an honest party named, more than f stops, or no name for those in 'out'. fresh makes 'silent' anew for each run.
    Else it tests this gain only, on 20 turns of the coordinator. stall: no signature, no honest party named and one stop at most. owes: the same, and an honest party owes an account.
    stops: ten stops, and no honest party named. named: an honest party is named. free: those in 'out' are not named. false: a string leaves that Verify refuses. play.well gives True if this run does not go wrong."""
    def run(n, gain):
        w = World(n, cheat=cheat); w.approve(M, approve); [w.approve(m, to) for m, to in more]; w.silent, w.tamper, w.limit = (fresh() if fresh else silent) or w.silent, tamper, 10 * limit if gain else limit
        for j in lazy: w.h[j].lazy = True
        if late: quiet = silent or (lambda j, b: j == 1); w.silent = lambda j, b: (w.count > (1 if soon else 6) and w.approve(M, late), quiet(j, b))[1]
        o = Chief(w, me=me, order=order, calm=calm, seed=b"chief"); o.cap = 9 if gain else 1
        try: sig = o.sign([m for m, _ in more] + [M], tries=20 if gain else tries).get(M)
        except TimeoutError: sig = None
        named = bool(o.named & set(w.good)); stall = sig is None and not named and o.stops <= 1
        if gain: return dict(stall=stall, owes=stall and bool(o.owes & set(w.good)), stops=o.stops > 9 and not named, named=named, free=not set(out) <= o.named, false=sig is not None and not w.pub.verify(sig, M))[gain]
        return sig != w.stock(M) or named or o.stops > 1 or not set(out) <= o.named
    play = lambda n: run(n, gain); play.well = lambda n: not run(n, None); return play
def late_release(n):      # step 8 is approved after it was first asked
    w = World(n).approve(TWO, release=False); asked_ = []; w.silent = lambda j, b: b["step"] == "release" and (asked_.append(j), len(asked_) > 4 and w.approve(TWO))[0]
    o = Chief(w, me=2); return o.sign([TWO]).get(TWO) == w.stock(TWO) and len(asked_) > 4 and not o.named
strip = lambda which: lie("answer", how=lambda a: a | dict(cookies={k: c for k, c in a["cookies"].items() if not which(k)}))      # cookies that the cheater keeps back
def wrapped(n): M = formatted(b"g23151"); w = world(n, M); return w.second(Chief(w, me=2).sign([M], tries=6).get(M), M)      # this message and g944 were found on values: a line of the gate lies under 8191
def once_silent(): s_ = []; return lambda j, b: j == 1 and b["step"] == "round" and not s_ and not s_.append(1)
both_ways = lie("answer", how=lambda a: a | dict(words=["report"], out=each(a["out"])) if isinstance(a["out"], dict) and a["out"] and set(a["out"]) <= set(RING) else a)      # a report and a false point in one answer
def late_hold(): s_ = []; return lambda j, b: j == 4 and b["step"] == "hold" and b["args"]["summary"]["j"] == 3 and not s_ and not s_.append(1)
def slow_facts():      # two honest answers on facts come late, and the cheater then keeps silent outside sessions
    deals = []
    return lambda j, b: b["step"] == "deal" and deals.append(j) or b["step"] == "facts" and j in (3, 4) and len(deals) < 2 or j == 1 and "head" not in b and "at" not in b
one_bad_tag = lie("answer", how=lambda a: a | dict(out=a["out"] | dict(tags=a["out"]["tags"] | {3: b"x"})) if isinstance(a["out"], dict) and "parts" in a["out"] else a)
mute = lambda *steps_: lambda j, b: j == 1 and b["step"] in steps_
def swap(j, req, out):      # the network changes a point in an answer of holder 3
    if j == 3 and out and isinstance(x := out["ans"]["out"], dict) and FETCH in x: x[FETCH] = (x[FETCH] + 1) % p
    return out
toward = lambda v: lie("Wv", "K", how=lambda x: x ^ (np.arange(4)[:, None] == v - 1).astype(U))
LIES = [lie("add 23", 5), lie("add 10", 3), lie("h"), lie("D"), lie("round", 9), lie(("sort", "w"), 5), lie("power", 4, 9), lie("w1"), lie("fetch", "y"), lie(("mask", "w"), 4), lie("shift", "w"), lie("mark", "y"), lie("marks", "w"),
        lie("level", "K", 1), lie("A", "P"), lie("W", "K"), toward(2), lie("ends", how=lambda d: {v: each(x) for v, x in d.items()}), lie("all", how=each), lie("test", how=each), lie("low"), lie("z"), lie("number", "y"), lie("number", "mask"),
        lie("list", how=forged), toward(3), lie("shift", "y", owns=False), join(lie("shift", "w"), lie("held", how=each)), join(lie("fetch", "w"), lie("parts", how=lambda d: d | {"P": d["P"][:-1] + [(d["P"][-1] + 1) % p]}))]
def strangers(n): w = world(n, TWO); o = Foe(w); S = o.start([(TWO, (0,), None)], 4); a = w.h[4].ask(kid=w.kid, version="one", sender=9, tag=b"", body=dict(step="deal", head=S.head)); return a is not None and a["ans"]["out"] is not None
def unsigned(n): w = world(n, TWO); o = Foe(w); S = o.start([(TWO, (0,), None)], 4); a = w.h[4].ask(kid=w.kid, version="one", sender=3, tag=b"", body=dict(step="deal", head=S.head)); return a is not None and a["ans"]["out"] is not None

# ---- deals, reports and the seed
def stranger_deal(n): w = World(n, take=False); w.net.sks[flow(32, "sig", b"x")] = b"x"; return w.hand(w.deal(2), b"x") is not None
def other_form(n): return World(n, form="with state").kid is not None
def other_terms(n): w = World(n, take=False); return w.hand(w.deal(2, pr=profile(N=3)), to=(2, 3)) is not None
def barred(**field):
    def play(n):
        w = World(n, take=False); d = w.deals[1]; more = dict(kid=name_of(w.dealer, w.p, d["rho"], d["t"], d["salt"])) if "kid" in field else dict(dealer=w.dealer, salt=d["salt"]); hostile(w, to=(2,), **more)
        return w.hand(w.deals, **({"kid": more["kid"]} if "kid" in more else {})) is None
    return play
def replaced(n):
    w = World(n, take=False); d = w.deals[1]; kid = name_of(w.dealer, w.p, d["rho"], d["t"], d["salt"]); w.kid = w.hand(w.deals, kid=kid); hostile(w, to=(3,), kid=kid); w.approve(TWO); w.silent = lambda j, b: j == 1
    return not Chief(w, me=2).sign([TWO], tries=20) and w.h[3].origin[kid] != w.dealer
class Both(Chief):
    """It sends tags beside each cookie on a fact."""
    def raw(o, j, body): return super().raw(j, body if body["step"] == "vouch" else body | dict(facts=[x | dict(proof=x["proof"] | dict(tags=o.vouch(x["kind"], x["mu"], x["at"], j))) for x in body.get("facts", ())]))
def dealt_again(n):      # a retry of the true deal reaches holders 3 and 4 at step 7, they lose their memory, and the cheater falls silent
    w = World(n).approve(TWO); late = []
    def silent(j, b):
        if b["step"] == "low" and not late: late.append(w.hand(w.deals, to=(3, 4), tag=b"again")); w.h[3].forget(); w.h[4].forget()
        return bool(late) and j == 1
    w.silent = silent; return not Both(w, me=2).sign([TWO], tries=20)
def one_store(n):
    w = World(n); k = w.h[1].stores[w.kid].point; return bool((centre(solve(w.pub.A.T + np.eye(64, dtype=np.int64), (w.pub.t + k.q1 - k.q2).ravel(), Q)) == w.s1.ravel()).all())
def taken(make):
    """Gives True if the taker takes the key on these reports."""
    def play(n): w = World(n); t = Taker(w); pk, reports = make(w, t); return bool(t.take(pk=pk, reports=reports))
    return play
rep = lambda w, kid, q, who=None: [r for j in who or w.all if (r := w.h[j].report(kid=kid, question=q))]
def foe_key(w): d = w.deal(3)[1]; return Public("small", d["rho"], d["t"])
def signed(w, r): return dict(report=r, sig=w.net.sign(w.h[1].sk, "report", flat(r)))
def false_report(w, t, j=1): return dict(kid=b"k", tr=foe_key(w).tr, profile=w.p, dealer=w.dealer, question=t.question, number=j)
def by_second(w, t): w.net.sks[vk := flow(32, "sig", b"second")] = b"second"; [h.dealers.add(vk) for h in w.h.values()]; return foe_key(w).pk, rep(w, w.hand(w.deal(3), b"second"), t.question)
def smaller(w, t):
    pr = w.p | dict(contexts=(b"",)); [setattr(h, "profile", pr) for h in w.h.values()]; d = w.deal(4, pr=pr); return Public("small", d[1]["rho"], d[1]["t"]).pk, rep(w, w.hand(d), t.question)
def mixed(w, t): kid = hostile(w); return w.pub.pk, rep(w, w.kid, t.question, (1, 2)) + rep(w, kid, t.question, (3, 4))
def dropped(w, t): old = rep(w, w.kid, b"old"); w.h[3].stores.clear(); return w.pub.pk, old
def seeds(how):
    def play(n):
        w = World(n); t = Taker(w); r = next(x for x in (b"%d" % i for i in range(99)) if w.attempt(formatted(x, b"seed"), 0).end == "sign" and w.attempt(formatted(x, b"seed"), 0).hints > 1); sig = w.stock(formatted(r, b"seed")); true_ = t.seed(w.pub, r, sig)
        if how == "bytes": x = bytearray(sig); x[-4], x[-3] = x[-3], x[-4]; got = t.seed(w.pub, r, bytes(x))
        else: M = formatted(r) if how == "context" else b"\1" + formatted(r, b"seed")[1:]; got = t.seed(w.pub, r, Foe(w.approve(M)).sign([M], 2, tries=6).get(M), M)
        return true_ is not None and got not in (None, true_)
    return play
