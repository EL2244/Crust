"""The coordinator for serac_ring_inputs.py. It carries messages, and plays use its parts. Where a play would wait for a rare case, such as a refusal or a low part inside the window, it looks at the true values to pick the case."""
from _serac_ring_parties import *


class Stop(Exception): pass
def must(x):
    if x is None or x is False: raise Stop
    return x
def play(f, *a, **k):
    def run(net):
        try: return f(net, *a, **k)
        except Stop: return False
    return run


class World:
    def __init__(w, net, N=4, bad=1, key=True, **prof):
        net.eng, net.bad, w.net = Engine(net), set(), net
        w.h = {j: Holder(net, j, j > N - bad) for j in range(1, N + 1)}; w.C, w.H = [j for j in w.h if j > N - bad], [j for j in w.h if j <= N - bad]
        w.p = w.profile(**prof); w.run = w.pairs(); w.S, w.y, w.kits, w.n, w.case_ = tuple(w.H[:w.p.T - bad] + w.C), {}, {}, 0, "in"
        if key: w.kid = w.new_key(); w.su = w.run if w.p.g == 2 else w.setup("groups"); w.admit(w.kid, w.su)
    def profile(w, **d): p = Prof([h.key for h in w.h.values()], **d); [must(h.take_profile(p)) for h in w.h.values()]; return p
    def pairs(w, holders=None, who=None, dealer=None):
        run = w.net.eng.make_run(holders or w.p.keys, bool(dealer)); [w.h[j].take_run(run, dealer or "own") for j in who or w.h]; return run
    def admit(w, what, su, **told):
        """Callers name the true origins and the true run, unless a play tells them others."""
        for h in w.h.values():
            if su in h.setups: x = h.setups[su]; h.admit(what, su, **dict(origin=x["origin"], run=x["run"], run_origin=h.runs[x["run"]]["origin"]) | told)
    def setup(w, kind, p=None, who=None, run=None, **x):
        salts = {j: w.h[j].setup_salt(prof=(p or w.p).hash) for j in who or w.h}
        return [must(w.h[j].setup_join(kind=kind, run=run or w.run, salts=salts, **x)) for j in salts][0]
    def dealt_setup(w, p=None, terms=None, known=True):
        terms, link, salt = terms or w.p.terms("groups"), b"a stranger" if known else b"dealer of set-ups", w.net.rng.bytes(32)
        if not known: [h.named.add((w.p.hash, link)) for h in w.h.values()]      # the profile names an honest dealer
        return w.net.eng.make_setup([must(h.take_setup(link=link, prof=(p or w.p).hash, salt=salt, terms=terms, run=w.run)) for h in w.h.values()][0], terms, w.run, known, True)
    def new_key(w, p=None, su=None, **x):
        p = p or w.p
        if p.way == "dealer":
            d = Dealer(w.net, p); [h.dealers.add((p.hash, d.key)) for h in w.h.values()]; w.deal = d.deal()
            return [must(w.h[j].take_deal(**m, **x)) for j, m in w.deal.items()][0]
        if not su: su = w.run if p.way == "run" else w.setup(p.way, p); w.admit(p.hash, su)
        return w.keygen(p, su, **x)
    def keygen(w, p, su, key=None, full=False, lie=None, fail=False, last=None, stranger=None, **x):
        who, e = [j for j in w.h if j != stranger], w.net.eng
        salts = {j: must(w.h[j].key_salt(prof=p.hash, setup=su)) for j in who}; name = [must(w.h[j].key_join(salts=salts, **x)) for j in who][0]
        if stranger: e.join(stranger, name, su, **e.jobs[name]["who"][1])
        w.pub, w.own = must(e.key_first(name, key, full)); bent = lambda a: a | {f: v for f, v in (lie(w.pub) if lie else {}).items() if f in a}; told = bent(w.pub)
        if "D" in told:
            [must(w.h[j].key_sums(name=name, **told)) for j in who]
            if stranger: e.jobs[name]["sums"][stranger] = told["D"]
            told = must(e.key_kept(name))[0]; w.pub |= told; told = bent(told)
        [must(w.h[j].key_replies(name=name, told=told)) for j in who]
        if stranger: e.jobs[name]["told"][stranger] = told
        w.end = must(e.key_last(name, fail)); t = last(w.end) if last else w.end["t"]
        return [must(w.h[j].key_end(name=name, rho=w.end["rho"], t=t)) for j in who][0]
    def ask(w, kind, S=None, kid=None, su=None, prep=None, count=0, plan=(), ats=(), g=None, skip=(), **x):
        kid, su, S = kid or w.kid, su or w.su, S or w.S; p = w.h[1].keys[kid]["p"]; prep = prep or tuple(sorted([*S, *[j for j in p.all if j not in S][:p.M - len(S)]]))
        return dict(kid=kid, setup=su, prep=prep, S=S, kind=kind, count=count, plan=list(plan), ats=list(ats), g=g or w.h[1].setups[su]["g"], salts={j: must(w.h[j].salt(kid=kid, setup=su)) for j in prep if j not in skip}) | x
    def join(w, req, other=None): return [must(w.h[j].request(req=req | (other or {}).get(j, {}))) for j in req["salts"]][0]
    def end(w, req, rid, strict=True, **x):
        pub = must(w.net.eng.run(rid, **({"want": w.case_} if req["kind"] == "att" else {}) | x)); ys = [w.h[j].pending[rid]["y"] for j in req["S"]]; names = w.h[req["S"][0]].pending[rid]["names"](pub["g"])
        done = [w.h[j].finish(rid=rid) for j in req["salts"]]
        if strict: [must(v) for v in done]
        w.kits |= pub.get("kits", {}); w.last = pub
        if req["kind"] != "att": return names
        for t, (n, _) in enumerate(req["plan"]): w.y[pub["g"], "att", t] = dict(y=sum(y[t] for y in ys), nonce=n, J=pub["J"][t], kid=req["kid"], S=req["S"])
        return [(pub["g"], "att", t) for t in range(len(req["plan"])) if t not in pub["voids"]]
    end_ = end
    def batch(w, kind, other=None, run=None, **x): req = w.ask(kind, **x); return w.end_(req, w.join(req, other), **(run or {}))
    def nonce(w, **x): return w.batch("non", count=1, **x)[0]
    def attempts(w, nonces, blocks=None, **x): return w.batch("att", plan=[(n, list(blocks[i]) if blocks else [None] * len(w.p.pos)) for i, n in enumerate(nonces)], **x)
    def approve(w, msg, ctx=b"", kid=None, S=None): [w.h[j].approved.add((kid or w.kid, S or w.S, ctx, msg)) for j in w.h]
    def case(w, al, mp_, W=None, ct=None):
        """The challenge, low part and number that the formatted message mp_ would give."""
        a, v = w.y[al], w.net.eng.items[al]; k, s17, gam = w.net.eng.keys[a["kid"]]; p = w.h[1].keys[a["kid"]]["p"]; st = w.h[1].keys[a["kid"]]
        w1 = v["w1"] if W is None else (W + (a["J"] >> (r - 4))) % 16; ct = ct or hashlib.shake_256(hashlib.shake_256(tr_of(st["rho"], st["t"]) + mp_).digest(64) + w1_encode(ps, w1)).digest(48)
        c, cc = ball(ct); nu = cmul(c, k.s1); u = w.net.eng.items[a["nonce"]]["u"]
        return dict(c=c, ct=ct, nu=nu, w1=w1, good=(cc[1:128] ** 2).sum() <= GMAX, low=(v["xq"] - 16 * cmul(c, k.s2)) % q, number=p.row.number([c @ u], [nu @ nu]), p=p, key=k)
    def pick(w, al, inside=True, good=True, W=None, margin=None, ctx=b""):
        for _ in range(2000):
            w.n += 1; msg = b"message %d" % w.n; x = w.case(al, bytes([0, len(ctx) % 256]) + ctx + msg, W); p = x["p"]
            if x["good"] == good and (inside is None or p.inside(x["low"], FIT["margin"]) == inside and (margin is None or p.inside(x["low"], margin))): return msg, x
        raise RuntimeError("the case did not come up")


class View:
    """One view of an attempt: some honest signers, and copies of the corrupt ones."""
    def __init__(v, w, al, who=None, **change):
        v.w, v.al, v.S = w, al, w.y[al]["S"]; v.C = [j for j in v.S if j in w.C]; v.who = list(who or [j for j in v.S if j not in w.C]); v.p = w.h[1].keys[w.y[al]["kid"]]["p"]
        v.copy = {j: dict(w.h[j].atts[al], xi={}, low=[]) | change for j in v.C}; v.lows = []
    def do(v, what, each=None, who=None, **m):
        out = {}
        for j in (who or v.who) + v.C:
            if j in v.C: v.w.h[j].atts[v.al] = v.copy[j]
            out[j] = must(getattr(v.w.h[j], what)(al=v.al, **m, **(each(j) if each else {})))
        return out
    def tops(v, msg, ctx=b"", **m):
        got = v.do("top", ctx=ctx, msg=msg, **m)
        v.W = np.concatenate([unwire(xor(x[i] for x in got.values() if i in x), len(v.p.span(*a))) if any(i in x for x in got.values()) else np.zeros(len(v.p.span(*a)), np.int64) for i, a in enumerate(v.p.pos)]); return v.W
    def top(v, msg, ctx=b"", W=None, ct=None, **m):
        v.tops(msg, ctx, **m); v.do("top_reply", W=v.W if W is None else W(v.W) if callable(W) else W, **({"ct": ct} if ct else {})); return v
    def stage(v, i, kit=None, each=None, **m):
        got = v.sent = v.do("stage", each, **({} if each and "kit" in each(v.who[0]) else {"kit": kit}), **m)
        v.low = np.concatenate([sum(x[n] for x in got.values() if n in x) % q + np.zeros(len(v.p.span(*a)), np.int64) for n, a in enumerate(v.p.pos) if a[0] == i]); v.lows.append(v.low)
        if i == ST - 1: v.kit = kit; v.D = (sum(x["D"] for x in got.values()) + (v.w.kits[kit]["const"] if kit else 0)) % 2 ** 62
        return v
    def reply(v, low=None, shift=0): v.do("stage_reply", low=v.low if low is None else low(v.low), D=None if len(v.lows) < ST else (v.D + shift) % 2 ** 62); return v
    def masked(v, kit, low=None, shift=0, **m): return v.stage(0).reply(low).stage(1, kit, **m).reply(low, shift)
    def toward(v, got, j): return {l: (x[1] if isinstance(x, tuple) else x)[j] for l, x in got.items() if l != j}
    def listed(v, **m): got = v.do("call"); v.one = v.do("lists", lambda j: dict(macs=v.toward(got, j)), **m); return v
    def judged(v, who=None, **m): v.two = v.do("verdict", lambda j: dict(pts={l: x[0] for l, x in v.one.items() if l != j}, macs=v.toward(v.one, j)), who, **m); return v
    def true(v, zs, x): return bool((centred(sum(zs.values())) == centred(v.w.y[v.al]["y"] + x["nu"])).all())
    def answered(v): return v.do("respond", lambda j: dict(pts={l: x[0] for l, x in v.two.items() if l != j}, macs=v.toward(v.two, j)))
    def third(v, j=None): return read("R", {v.p.pts[l - 1]: x[0][2] for l, x in v.one.items() if j is None or l == j or l in v.C}, v.p.f, False)


def pool(w, x=None, want=(), count=3, lie=None, **k): return w.batch("kit", count=count, run=dict(want=x and (x["number"], want), lie=lie), **k)
def started(w, al=None, S=None, **k):
    """An attempt after Top, on an approved message."""
    al = al or w.attempts([w.nonce(S=S)], S=S)[0]; msg, x = w.pick(al, **k); w.approve(msg, S=S); return View(w, al).top(msg, W=k.get("W")), x
def ready(w, want=None, al=None, lie=None, low=None, shift=0, mask=None, **k):
    v, x = started(w, al, **k); return v.masked(pool(w, x, (want,), lie=lie, S=k.get("S"))[0], low, shift, **(mask or {})), x
def release(v, x, **m): return v.true(v.listed(**m).judged().answered(), x)
def shows(x, empty=False):
    """The view fixes the whole supply of this run. Where g exceeds M - f a deal holds no sharing, and each source is the empty sum 0. A play says which case it expects, or None for either."""
    dealt, fixed, _ = x["view"](); return fixed == dealt and empty in (None, dealt == 0)
def verifies(st, ct, z, w1, msg, ctx=b""):
    """The coordinator sets the hints, and the stock verifier tests the signature under the stored rho and t."""
    hh = decompose(ps, (mv(st["rho"], z) - cmul(ball(ct)[0], power2round(st["t"])[0] << 13)) % q)[0] != w1
    return bool(abs(z).max() < G1 - BETA and hh.sum() <= 55 and stock_verify(ps, pk_of(st["rho"], st["t"]), ctx, msg, sig_encode(ps, ct, z, hh)))
def forges(st, s1, msg=b"not approved"):
    """The adversary signs alone, as FIPS 204 does, with its s1 and the s2 that t then gives."""
    s2, g = centred(st["t"] - mv(st["rho"], s1)), stream("forge"); mu = message_hash(pk_of(st["rho"], st["t"]), b"", msg)
    for _ in range(100 * (abs(s2).max() <= 4)):
        y = g.integers(1 - G1, G1 + 1, 1280); a = mv(st["rho"], y); w1 = decompose(ps, a)[0]; ct = hashlib.shake_256(mu + w1_encode(ps, w1)).digest(48); c = ball(ct)[0]
        if abs(decompose(ps, (a - cmul(c, s2)) % q)[1]).max() < G2 - BETA and verifies(st, ct, y + cmul(c, s1), w1, msg): return True
    return False
def divide(nu, c):
    """The short s1 whose product with c lies next to the rounded values nu."""
    F, back = (lambda x: np.fft.fft(x.reshape(-1, 256) * TW)), (lambda X: (np.fft.ifft(X) * TW.conj()).real.reshape(-1)); C = F(c)
    s = np.clip(np.rint(back(F(nu) * C.conj() / (abs(C) ** 2 + 0.05))), -4, 4)
    for _ in range(2000):      # the coefficient of each polynomial whose change by 1 shrinks the rest most
        pull = (back(F(nu - cmul(c, s.astype(np.int64))) * C.conj()) / (c @ c)).reshape(-1, 256); at = abs(pull).argmax(1); by = pull[np.arange(len(at)), at]
        if abs(by).max() < 0.5: break
        s[256 * np.arange(len(at)) + at] += np.where(abs(by) < 0.5, 0, np.sign(by))
    return s.astype(np.int64)
def verdict_shows(v, two, D):
    """The points of step 4b, from honest signers and from the cheaters' own memory, have the trace that the cells of the kit give at D."""
    it = v.w.net.eng.items[v.kit]; b_ = read("2", {v.p.pts[l - 1]: y[0] for l, y in two.items()}, v.p.f, False)
    return bool(TR2[b_] == v.p.row.verdict(it["cell"][it["lane"]:][:1], np.array([D % 2 ** 62], u64))[0])
def tries(n, f):
    for _ in range(n):
        try:
            if f(): return True
        except Stop: pass
    return False


def signs(count, restart=False, **par):
    def run(net):
        w = World(net, **par); w.case_ = None; st, S, kits, ready_, p = dict.fromkeys(("ok", "opened", "calls", "out"), 0), w.S, [], [], w.p; first, k = w.h[S[0]], w.h[1].keys[w.kid]
        for i in range(count):
            msg = b"m%d" % i
            if restart and i == count // 2: [h.restart() for h in w.h.values()]; kits, ready_ = [], []
            w.approve(msg)
            while True:
                ready_ = [a for a in ready_ if a in first.atts]
                if not ready_:      # six attempts on two nonces, with blocks from earlier batches and from a batch of blocks alone
                    free = lambda kind, at=None: [n for n, y in first.items.items() if y["kind"] == kind and y["state"] == "free" and y["at"] == at]
                    non = (free("non") + [w.nonce(), w.nonce()])[:2]; lack = [a for a in p.pos for _ in range(3 - len(free("blk", a)))]
                    if lack: w.batch("blk", ats=lack)
                    have = {a: free("blk", a) for a in p.pos}
                    ready_ = w.attempts(non * 3, [[have[a].pop() if have[a] else None for a in p.pos] for _ in range(6)])
                al = ready_.pop(0); st["opened"] += 1
                try:
                    v = View(w, al).top(msg).stage(0).reply(); kits = kits or pool(w); v.stage(1, kits.pop()).reply(); st["calls"] += 1
                    z = centred(sum(v.listed().judged().answered().values()))
                except Stop: [h.drop(names=[al]) for h in w.h.values()]; continue
                x = w.case(al, b"\0\0" + msg); st["out"] += 1; hh = decompose(ps, (mv(k["rho"], z) - cmul(x["c"], power2round(k["t"])[0] << 13)) % q)[0] != x["w1"]
                if abs(z).max() < G1 - 196 and hh.sum() <= 55: st["ok"] += verifies(k, x["ct"], z, x["w1"], msg); break
        why = sorted({x for _, _, x in net.refused})
        print("%d of %d sign, %d prepare, f = %d, %d run with no test, keys of %d, key by %s%s: %d of %d verify, after %d opened attempts, %d calls of 4a and %d releases; refusals: %s"
              % (p.T, p.N, p.M, p.f, len(w.C), p.g, p.way, ", a restart" * restart, st["ok"], count, st["opened"], st["calls"], st["out"], why), flush=True)
        key_, s17, gam = net.eng.keys[w.kid]      # the forms that were stored are those of the key
        return (s17 == key_.s1).all() and (gam == key_.gam).all() and st["ok"] == count and set(why) <= {"admitted challenge", "window", "trace 1"}
    return run
