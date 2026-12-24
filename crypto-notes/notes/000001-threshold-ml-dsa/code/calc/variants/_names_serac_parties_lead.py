"""The coordinator for names_serac_inputs.py: Table F of proofs/serac-robust.md. It holds messages and public values only. Plays use its steps one by one."""
from collections import Counter

from _names_serac_parties_sign import *


class World(Net):
    def __init__(n, seed=0, drop=()): super().__init__(seed, drop); n.eng, n.lies, n.profs = Engine(n), {}, {}
    def bend(n, j, name, m, **x): f = n.lies.get(j, {}).get(name); return f(m, Box(j=j, **x)) if f else m


class Lead(Party):
    def __init__(c, net, N=4, f=1, bad=(), T=None, start=True, outside=True, **par):
        super().__init__(net, "coordinator"); c.H = {j: Holder(net, j, j in bad) for j in range(1, N + 1)}; c.all = tuple(c.H); c.forget(); c.named, c.late, c.log, c.events, c.certs, c.coin = set(), set(), Counter(), [], [], 1
        c.p = c.profile(N=N, f=f, T=T or 2 * f + 1, **par)
        if start: c.given(c.p, outside); c.su = c.setup(c.p); c.keygen()
    def forget(c): c.stock, c.att, c.used, c.ready, c.S, c.form = {}, {}, {}, [], None, None
    def profile(c, **d): p = Prof(**dict(kems=tuple(h.ek for h in c.H.values()), links=tuple(h.lv for h in c.H.values()), claims=tuple(h.vk for h in c.H.values())) | d); c.net.profs[p.hash] = p; return p
    def given(c, p, outside=True, at=None):
        if not all([c.H[j].take_profile(p, outside) for j in at or c.all]): raise Event(at="profile")
    def setup(c, p, profs={}):
        salts = tuple(c.ask(c.all, "setup_salt", lambda j: dict(prof=profs.get(j, p).hash)).values()); got = c.ask(c.all, "setup_join", lambda j: dict(salts=salts)); c.ask(c.all, "setup_end", lambda j: dict(name=got[j]))
        for j, h in c.H.items(): h.admitted.add(got[j])
        return got[1]
    def keygen(c, fail=False, at=None):
        salts = tuple(c.ask(c.all, "key_salt", lambda j: dict(prof=c.p.hash)).values()); name = c.ask(c.all, "key_join", lambda j: dict(setup=c.su, salts=salts))[1]
        x = c.net.eng.keygen(c.p, c.su, name, fail); c.kid = c.ask(at or c.all, "key_end", lambda j: dict(name=name))[2]; c.take_key(x["rho"], x["t"]); return x | dict(name=name)
    def take_key(c, rho, t): c.rho, c.t1 = rho, power2round(t)[0]; c.A, c.tr, c.key = matrix(rho), tr_of(rho, c.t1), c.net.eng.keys[c.kid]      # key serves the judging of plays only
    def dealt(c, d, at=None, **more):
        m = d.deal(setup=c.su); [c.H[j].dealers.add((d.p.hash, d.vk)) for j in c.all]; c.ask(at or c.all, "take_deal", lambda j: m[j] | more); c.kid = d.kid; c.take_key(d.key.rho, d.key.t)

    def call(c, j, to, /, **m): out = getattr(c.H[j], to)(**m); return c.net.bend(j, to, out, msg=m, c=c) if out is not None else None
    def ask(c, S, name, msg, like=None, top=None):
        out = {j: c.call(j, name, **msg(j)) for j in dict.fromkeys(S)}; late = [j for j, v in out.items() if v is None]
        bent = [j for j, v in out.items() if v is not None and like and c.keeps("forms") and not formed(like(j), v, top)]
        if late or bent: raise Event(bent, late, name)
        return out
    def blame(c, rule, bad, at):
        if bad and c.keeps(rule): raise Event(bad, at=at)
    def tally(c, name, g, S, hs, like, give=True):
        got = c.ask(S, "reveal", lambda j: dict(name=name, root=H("root", name, g, tuple(hs[l] for l in S))), lambda j: (like, b""))
        c.blame("reveals open", [j for j in S if seal(name, g, j, *got[j]) != hs[j]], "reveal")
        good = not any(RINGS[x].total(np.stack([got[j][0][x] for j in S])).any() for x in like)
        return good, {j: v[0] for j, v in got.items()}, c.ask(S, "take", lambda j: dict(name=name, entries=got)) if good and give else None
    def echo(c, name, g, S, hs):
        good, m, _ = c.tally(name, g, S, hs, {"B": B.zero(KEY)})
        if not good: c.accounts(S, "word", name, None, lambda j: {"B": add(term(name, g, S, None)["B"][2], const("B", m[j]["B"]))})

    # ---- accounts and keys
    def values(c, name, msg, like):
        out = {l: c.call(l, name, **msg) for l in c.all if l not in c.named}; return {l: v if formed(like, v[0]) else None for l, v in out.items() if v is not None}
    def fits(c, ring, pts):
        x = decode(ring, pts, c.p.f)
        if x is None: raise Event(at="no values fit")
        return x
    def accounts(c, S, kind, name, what, rws, quiet=False):
        named, late = set(), set()
        for j in S:
            sm, got = summary(c.net, c.kid, j, (kind, name, what), rws(j)), c.call(j, "account", **dict(kind=kind, name=name) | ({"what": what} if what else {}))
            if not got or not c.net.valid(c.p.claims[j - 1], got, c.kid, "summary" if on(c.net, "tags") else 0, j, digest(c.net, sm)): late.add(j); continue
            vals = c.values("answer", dict(sm=sm, sig=got, seal=True), sm["const"])
            for x in sm["rows"]:
                base, off = c.fits(RINGS[x], {l: v and v[0][x] for l, v in vals.items()}); named |= off
                if through(RINGS[x], base, j).any(): named.add(j); c.certs.append(("on_account", dict(sm=sm, sig=got, entries=[(l, *v) for l, v in vals.items() if v and l not in off]), j))
        if named or late or not quiet: raise Event(named, late, "account")
    def fit(c, S, pts, ring, kind, name, what, e, slot=0, rule="points fit"):
        base = dict(list(pts.items())[:c.p.f + 1])
        if c.keeps(rule) and not all(same(through(ring, base, j), v) for j, v in pts.items()): c.accounts(S, kind, name, (what,), lambda j: {ring.name: ("cat", add(e, neg(("c", ring.name, pts[j]))))})
        return through(ring, base, SLOT[slot])
    def key_dispute(c, a, b, rid, ring, n, label, claims, more):
        sg = c.ask((a, b), "sign_pad", lambda j: dict(rid=rid, other=a + b - j) | more); D = dispute(c.net, rid, (a, b), ring, n, whole_label(label, a, b))
        bad = [j for j in (a, b) if not same(sg[j][0], claims[j]) or not c.net.valid(c.p.claims[j - 1], sg[j][1], c.kid, "claim" if on(c.net, "tags") else 0, j, D, sg[j][0])]
        if bad: raise Event(bad, at="signed pad")
        msg = dict(rid=rid, pair=(a, b), ring=ring, n=n, label=whole_label(label, a, b)); vals = c.values("key", msg | dict(kid=c.kid, signed=[(j, *sg[j]) for j in (a, b)], seal=True), B.zero(KEY)); base, off = c.fits(B, {l: v and v[0] for l, v in vals.items()})
        bad = {j for j in (a, b) if not same(stream(through(B, base, 0), ring, n, label, a, b, (c.kid, c.su)), claims[j])}; c.certs += [("on_key", msg | dict(claim=(j, *sg[j]), entries=[(l, *v) for l, v in vals.items() if v and l not in off]), j) for j in bad]
        raise Event(off | bad, at="key")
    def pads(c, O, ring, n, label, rid, cl, mine, sent, more):
        R = RINGS[ring]; c.blame("pads explain a message", [j for j in O if not same(R.total(np.stack([mine(j)] + [R.sub(R.zero(n), x) if j > l else x for l, x in cl[j].items()])), sent(j))], "message")
        for j, l in combinations(O, 2):
            if not same(cl[j][l], cl[l][j]): c.key_dispute(j, l, rid, ring, n, label, {j: cl[j][l], l: cl[l][j]}, more)
    def terms(c, S, parts, m, claim, kind, name, slot):
        """Steps 1 and 2 for a failed tally. Gives the first ring whose tested wire is not zero."""
        for x, (b, w, wd) in parts.items():
            R = RINGS[x]; like = lambda j: R.zero(R.copies); ws, ts = claim(("word", x), like), claim(("term", x), like)
            c.blame("word and term give the entry", [j for j in S if not same(R.add(ws[j], ts[j]), m[j][x])], "entry")
            if R.total(np.stack(list(ws.values()))).any(): c.accounts(S, kind, name, (("word", x),), lambda j: {x: ("cat", add(wd, neg(("c", x, ws[j]))))})
            if not R.total(np.stack(list(ts.values()))).any(): continue
            pw, pb = claim(("wire", x), like), claim(("blind", x), like); v = c.fit(S, pw, R, kind, name, ("wire", x), w); c.fit(S, pb, R, kind, name, ("blind", x), b)
            c.blame("terms fit", [j for j in S if not same(R.mul(lag(R, 0, j, S), R.mul(pb[j], pw[j])), ts[j])], "term")
            if v.any(): return x

    # ---- batches
    def request(c, kind, M, S=(), plan=(), count=4, salts=None, late=None, **more):
        salts = salts or tuple(map(c.ask(M, "salt", lambda j: dict(kid=more.get("kid", c.kid))).get, M)); late = late or (c.fresh() if c.keeps("fresh bytes after the salts") else b"")
        req = dict(kid=c.kid, setup=c.su, M=M, kind=kind, count=len(plan) or count, S=S, salts=salts, late=late, plan=tuple(plan)) | more; return dict(req=req, rid=H("name", req), M=M)
    def join(c, b, **more): b["h"] = c.ask(b["M"], "join", lambda j: dict(req=b["req"]) | more); c.echo(("join", b["rid"]), b["rid"], b["M"], b["h"]); return b
    def rounds(c, b, change=None):
        req, rid, M = b["req"], b["rid"], b["M"]; S, n = req["S"], len(req["plan"])
        like = lambda j: dict(place=Fq.zero(4), notes=dict(lock=b"") | (dict(root=b"", voids=(True,) * n, tokens=(b"",) * n) if j in S else {}), cells=(Fq.zero(1536),) * n * (j in S))
        got = b["got"] = c.ask(M, "first", lambda j: dict(rid=rid), like); c.blame("forms", [j for j in M if any((x >= 2**r).any() for x in got[j]["cells"])], "cells")
        b.update(e=sum(v["place"] for v in got.values()) % q, notes={j: v["notes"] for j, v in got.items()}, J=tuple((sum(got[j]["cells"][a] for j in S if j in got) + len(S) // 2 + 2 >> 2 << 2) % 2**r for a in range(n)))
        if change: change(b)
        c.ask(M, "second", lambda j: dict(rid=rid, e=b["e"], notes=b["notes"], J=b["J"])); b["g1"] = H("chain", rid, b["e"], b["notes"], b["J"])
        b["xi"] = [("cat",) + tuple(c.stock[x]["xi"] if x else draw("q", ("xi", rid, a, i), 768) for i, x in enumerate(row[1:])) for a, row in enumerate(req["plan"])]
        b["outs"] = tuple(c.net.eng.gates(c.p, req, rid, b["g1"], b["J"], b["xi"], c.coin)); b["g"] = H("chain", b["g1"], b["outs"]); b["h"] = c.ask(M, "check", lambda j: dict(rid=rid, outs=b["outs"])); return b
    def lock(c, b):
        good, m, b["locks"] = c.tally(("last", b["rid"]), b["g"], b["M"], b["h"], {"q": Fq.zero(3)})
        if not good: c.search(b, m)
        c.blame("locks open", [j for j in b["M"] if H("lock", b["rid"], j, b["locks"][j]) != b["notes"][j]["lock"]], "lock"); return b
    def search(c, b, m):
        rid, M = b["rid"], b["M"]; c.ask(M, "open", lambda j: dict(rid=rid)); claim = lambda what, like: c.ask(M, "dead", lambda j: dict(rid=rid, what=what), like); row = add(place(rid), const("q", -b["e"]))
        c.terms(M, term(("last", rid), b["g"], M, {"q": add(("W", 3, b["g"], row), c.net.eng.fold_batch(c.su, rid, b["g1"], b["outs"]))}), m, claim, "dead", rid, 0)
        pts = {k: claim((k,), lambda j: Fq.zero(4)) for k in ("src", "mask")}; [c.fit(M, v, Fq, "dead", rid, (k,), draw("q", (k, rid), 4)) for k, v in pts.items()]
        c.pads(M, "q", 4, ("pad", 1, rid), rid, claim(("pads",), lambda j: {l: Fq.zero(4) for l in M if l != j}), lambda j: lag(Fq, 0, j, M) * (pts["src"][j] - pts["mask"][j]) % q, lambda j: b["got"][j]["place"], {}); raise Event(at="nothing found")
    def book(c, b, at=None):
        req, rid = b["req"], b["rid"]; c.ask(at or b["M"], "ready", lambda j: dict(rid=rid, locks=b["locks"])); b["als"] = []
        if req["kind"] == "kit": c.stock |= {x["name"]: x | dict(by=b["M"]) for x in (new_item(c.p, req, rid, b["g"], b["outs"], i) for i in range(req["count"]))}
        for a, row in enumerate(req["plan"]):
            names = [row[0]] + [n or (b["g"], "stg", 2 * a + i) for i, n in enumerate(row[1:])]; void = any(b["notes"][l]["voids"][a] for l in req["S"])
            for i, n in enumerate(names): c.stock[n] = (c.stock[n] if row[i] else new_item(c.p, req, rid, b["g"], None, a, i - 1)) | dict(by=b["M"], st=("dropped",) if void and i else ("bound", (rid, a)), last=None)
            c.att[rid, a] = dict(al=(rid, a), b=b, kid=req["kid"], S=req["S"], J=b["J"][a], xi=b["xi"][a], W=add(draw("B", ("W", rid, a), 6144), const("B", b["outs"][a])), u=c.stock[row[0]]["u"], items=names, void=void, psi={}, D=None, msgs={}, at={}); b["als"].append((rid, a))
        return b
    def batch(c, kind, M, S=(), plan=(), count=4, **more):
        b = c.request(kind, M, S, plan, count, **more)
        try: return c.book(c.lock(c.rounds(c.join(b))))
        except Event:
            for j in M: c.call(j, "fail", rid=b["rid"])
            for row in plan:
                for n in row[1:]: c.stock.pop(n, None)
            raise
    def start_run(c, b, O, **more):
        name = run_name(c.net, more.get("kid", c.kid), c.su, O, b["g"]); n = b["req"]["count"]; got = c.ask(O, "run", lambda j: dict(rid=b["rid"], O=O) | more, lambda j: (RR.zero(256),) * n)
        return name, tuple(sum(v[i] for v in got.values())[:, 0] % R17 for i in range(n))
    def end_run(c, b, O, name, eu, give=True):
        hs = c.ask(O, "run_check", lambda j: dict(name=name, eu=eu)); good = c.tally(("ucheck", name), H("chain", name, eu), O, hs, {"q": Fq.zero(3)}, give)[0]
        if not good and give: raise Event(at="accounts on the run did not run")
        new = [new_item(c.p, b["req"], b["rid"], b["g"], b["outs"], i) | dict(u=uhat(b["rid"], i, eu[i]), by=O, rid=b["rid"], i=i, eu=eu[i]) for i in range(len(eu))]; c.stock |= {x["name"]: x for x in new}; return [x["name"] for x in new]
    def nonces(c, M, count=4, **more): b = c.batch("non", M, count=count); return c.end_run(b, M, *c.start_run(b, M, **more))
    def free(c, kind, M, stage=None): return [n for n, x in c.stock.items() if n[1] == kind and x["kid"] == c.kid and x["st"][0] == "free" and set(M) <= set(x["by"]) and x.get("stage") == stage and set(x["last"] or ()) <= set(M)]
    def kit(c, S, M=None):
        if not c.free("kit", S): c.batch("kit", M or c.all, count=8)
        return c.free("kit", S)[0]

    # ---- after the message
    def top(c, al, msg, ctx=b"", S=None, **more):
        a = c.att[al]; S = S or a["S"]; mp = more.get("mp") or formatted(ctx, msg); a.update(msg=msg, ctx=ctx, d=[H("d1", a["b"]["g"], al, mp if "mu" not in more else more["mu"][64:])], mp=mp)
        like = lambda j: ({(t, b): B.zero(4 * (hi - lo)) for t in (0, 1) for b, (lo, hi), O in c.p.blocks(a["S"], t) if j in O}, b"")
        for n in a["items"]: c.stock[n].update(st=("free",), last=a["S"] if n[1] == "stg" else None)      # a stage item now goes on only beside all of S
        got = c.ask(S, "top", lambda j: dict(al=al, ctx=ctx, msg=msg) | more, like, 2); a["tokens"] = {j: v[1] for j, v in got.items()}; W = np.zeros((4, 1536), np.uint8)
        c.blame("tokens open", [j for j in S if H("token", *al, j, got[j][1]) != a["b"]["notes"][j]["tokens"][al[1]]], "token")
        for t in (0, 1):
            for b, (lo, hi), O in c.p.blocks(a["S"], t):
                if set(O) <= set(S): W[:, lo:hi] = B.total(np.stack([got[j][0][t, b] for j in O])).reshape(4, -1); a["msgs"] |= {(j, ("top", t, b)): got[j][0][t, b] for j in O}
        return W.ravel()
    def told(c, al, W, S=None, **more):
        a = c.att[al]; a["J"] = more.get("J", a["J"]); a["w1"], a["ct"], a["c"] = challenge(c.tr, a["mp"], W, a["J"]); a["Wt"] = W; a["d"].append(H(a["d"][-1], W))
        if "ct" in more: a["ct"], a["c"] = more["ct"], sample_in_ball(ps, more["ct"])
        return set(c.ask(S or a["S"], "take_top", lambda j: dict(al=al, W=W, tokens=a["tokens"]) | more).values()) == {"stage"}
    def stage(c, al, t, kit=None, S=None, **more):
        a = c.att[al]; S, x = S or a["S"], np.zeros(1536, np.int64); c.stock[a["items"][1 + t]]["st"] = ("spent",)
        like = lambda j: {(t, b): Fq.zero(hi - lo) for b, (lo, hi), O in c.p.blocks(a["S"], t) if j in O} | ({"D": FP.zero(1)} if kit else {})
        if kit: c.stock[kit]["st"] = ("spent",); a["kit"] = c.stock[kit]; a["d"].append(H(a["d"][-1], kit if on(c.net, "kit in the digest") else 0))
        got = c.ask(S, "stage", lambda j: dict(al=al) | ({"kit": kit} if kit else {}) | more, like); a["at"][t] = a["d"][-1]; a["msgs"] |= {(j, ("low", *k) if k != "D" else ("mask",)): v for j in S for k, v in got[j].items()}
        for b, (lo, hi), O in c.p.blocks(a["S"], t):
            if set(O) <= set(S): x[lo:hi] = sum(got[j][t, b] for j in O) % q
        return x[768 * t:768 * t + 768], sum(got[j]["D"] for j in S) % P if kit else None
    def reply(c, al, t, x, D, S=None):
        a = c.att[al]; a["psi"][t], a["D"] = x, D; a["d"].append(H(a["d"][-1], x, D))
        return "held" not in c.ask(S or a["S"], "take_stage", lambda j: dict(al=al, x=x) | ({"D": D} if t else {})).values()
    def upto(c, al, msg, M=None, **more):
        """Steps 1 to 3. True if Release may follow."""
        return c.told(al, c.top(al, msg, **more)) and c.reply(al, 0, *c.stage(al, 0)) and c.reply(al, 1, *c.stage(al, 1, c.kit(c.att[al]["S"], M)))
    def fast(c, al, **more):
        a = c.att[al]; S, vw = a["S"], a["d"][-1]; keep = more.get("keepers") or c.p.keepers(S); c.stock[a["items"][0]]["st"] = ("spent",)
        got = c.ask(S, "fast", lambda j: dict(al=al) | more, lambda j: ({(i, n): RINGS[x].zero(k) for i in keep for n, (x, k) in enumerate(SIZES)}, Fq.zero(1280)))
        keys = {i: [RINGS[SIZES[n][0]].total(np.stack([m[0][i, n] for m in got.values()])) for n in range(3)] for i in keep}
        last = {i: B.total(np.stack([m[0][i, 3] ^ (B.rand(KEY, True, "wrap", vw, j, i, keys[j]) if j in keep else 0) for j, m in got.items()])) for i in keep}
        a["fast"] = got; return (sum(m[1] for m in got.values()) - sum(Fq.rand(1280, True, "lock", vw, i, keys[i] + [last[i]]) for i in keep)) % q
    def finish(c, al, z):
        a = c.att[al]; z = a["z"] = centred(z); h = decompose(ps, (mat_vec(c.A, z % q, ZETAS) - times(a["c"], c.t1 << 13)) % q)[0] != a["w1"]
        out = sig_encode(ps, a["ct"], np.clip(z, 1 - G1, G1), h & (np.cumsum(h) <= 55))      # a triple with no encoding is cut to the form of a signature
        good = stock_verify(ps, pk_of(c.rho, c.t1), a["ctx"], a["msg"], out)
        if not good and not c.keeps("verify") and not c.corrupt: c.log["false output"] += 1; c.log["hints"] = int(h.sum()); return True
        return good
    def check(c, name, atts, hs, give):
        S, g = atts[0]["S"], atts[0]["d"][-1] if name[0] == "slow" else H("refusals", [a["d"][-1] for a in atts]); w = wires(atts, g)
        good, m, _ = c.tally(name, g, S, hs, {x: RINGS[x].zero(RINGS[x].copies) for x in w}, give)
        if good: return
        c.echo(("echo", name), g, S, c.ask(S, "echo", lambda j: dict(name=name))); claim = lambda what, like, O=S: c.ask(O, "claim", lambda j: dict(name=name, what=what), like)
        x = c.terms(S, term(name, g, S, w), m, claim, "claims", name, 0); R = RINGS.get(x)
        for n, a in enumerate(atts if x else ()):
            row = rows(a).get(x); got = [t for t in (0, 1) if t in a["psi"]]
            spots = [(("mask",), (0, 1), S, ("mask", a["at"].get(1)))] if x == "P" else [(("top", t, b), at, O, spot(c.net, "top", a["d"][0], t, b)) for t in (0, 1) for b, at, O in c.p.blocks(S, t)] if x == "B" else \
                [(("low", t, b), (lo - 768 * (t - got.index(t)), hi - 768 * (t - got.index(t))), O, spot(c.net, "low", a["at"][t], t, b)) for t in got for b, (lo, hi), O in c.p.blocks(S, t)]
            for where, (lo, hi), O, label in spots if row else ():
                cut, k = ("col" if x == "B" else "at", lo, hi, row), (hi - lo) * (4 if x == "B" else 1); what = ("part", n, x, lo, hi)
                if not c.fit(S, claim(what, lambda j: R.zero(R.copies)), R, "claims", name, what, ("W", R.copies, (g, what), cut)).any(): continue
                what = ("rows", n, x, lo, hi); pts = claim(what, lambda j: R.zero(k)); c.fit(S, pts, R, "claims", name, what, cut)
                told = a["Wt"].reshape(4, -1)[:, lo:hi].ravel() if x == "B" else a["D"] if x == "P" else np.concatenate([a["psi"][t] for t in got])[lo:hi]
                c.pads(O, x, k, label, a["al"][0], claim(("pads", n, where), lambda j: {l: R.zero(k) for l in O if l != j}, O), lambda j: R.mul(lag(R, 0, j, O), R.add(pts[j], told)) & (1 if x == "B" else -1), lambda j: a["msgs"][j, where], dict(al=a["al"], place=where))
        raise Event(at="nothing found")
    def refusals(c, als): c.check(("refusals", als), [c.att[al] for al in als], c.ask(c.att[als[0]]["S"], "refusals", lambda j: dict(als=als)), False)
    def slow(c, al):
        a = c.att[al]; S, x = a["S"], SLOT[a["kit"]["slot"]]; c.stock[a["items"][0]]["st"] = ("spent",); c.check(("slow", al), [a], c.ask(S, "slow", lambda j: dict(al=al)), True)
        pts = a["pts"] = c.ask(S, "bpoint", lambda j: dict(al=al), lambda j: B.zero(1))
        if c.fit(S, pts, B, "points", al, ("b",), verdict(a), a["kit"]["slot"]).any(): return None
        return c.respond(al, coefficients({j: pts[j] for j in S[:c.p.f]}, x))
    def respond(c, al, coef, **more):
        a = c.att[al]; a["vx"] = answer_view(c.net, a["d"][-1], coef); a["m"] = c.ask(a["S"], "respond", lambda j: dict(al=al, coef=coef) | more, lambda j: Fq.zero(1280)); return sum(a["m"].values()) % q
    def index(c, al): used = c.used.setdefault(al[0], set()); left = [i for i in range(c.p.idx) if i not in used]; i = left[c.net.rng.integers(len(left))]; used.add(i); return i
    def paths(c, al, i, got): c.blame("paths", [j for j, v in got.items() if climb(H("leaf", al[0], j, al[1], i, v["salt"], v["list"]), al[1] * c.p.idx + i, v["path"]) != c.att[al]["b"]["notes"][j]["root"]], "path")
    def like_list(c, al): return dict(list=Fq.zero(1280), salt=b"", path=(b"",) * (len(c.att[al]["b"]["als"]) * c.p.idx - 1).bit_length())
    def dispute(c, al):
        a, i = c.att[al], c.index(al); S, vx = a["S"], a["vx"]; got = a["lists"] = c.ask(S, "show", lambda j: dict(al=al, i=i), lambda j: c.like_list(al)); c.paths(al, i, got)
        dl = H(a["m"], got) if c.keeps("dl after the lists") else b""; sk = c.ask(S, "sketch", lambda j: dict(al=al, dl=dl), lambda j: {l: Fq.zero(3) for l in S if l != j})
        for j, l in combinations(S, 2):
            if same(sk[j][l], sk[l][j]) or not c.keeps("sketches agree"): continue
            sg = c.ask((j, l), "sign_sketch", lambda e: dict(al=al, other=j + l - e)); D = pair_digest(c.net, c.kid, j, l, vx, dl); msg = dict(pair=(j, l), vx=vx, dl=dl)
            bad = [e for e in (j, l) if c.keeps("signed sketch as sent") and not same(sg[e][0], sk[e][j + l - e]) or not c.net.valid(c.p.claims[e - 1], sg[e][1], c.kid, "sketch" if on(c.net, "tags") else 0, e, D, sg[e][0])]
            if bad: raise Event(bad, at="signed sketch")
            vals = c.values("pair", msg | dict(kid=c.kid, signed=[(e, *sg[e]) for e in (j, l)], seal=True), (B.zero(KEY), Fq.zero(3))); (k, o1), (x, o2) = (c.fits(R, {e: v and v[0][n] for e, v in vals.items()}) for n, R in enumerate((B, Fq)))
            bad = {e for e in (j, l) if not same(sketch_of(through(B, k, 0), through(Fq, x, 0), (c.kid, c.su), vx, dl, j, l), sg[e][0])}
            c.certs += [("on_sketch", msg | dict(claim=(e, *sg[e]), entries=[(y, *v) for y, v in vals.items() if v and y not in o1 | o2]), e) for e in bad]; raise Event(bad | o1 | o2, at="sketch")
        c.accounts(S, "response", al, None, lambda j: {"q": response_row(c.net, c.kid, j, S, al[0], i, a["c"], vx, dl, a["m"][j], got[j]["list"], sk[j])}, True)
    def opening(c, al, i):
        a = c.att[al]; S = a["S"]; a["i"] = i
        for n in a["items"]: c.stock[n]["st"] = ("dropped",)
        c.echo(("audit", al, i), a["b"]["g"], S, c.ask(S, "audit", lambda j: dict(al=al, i=i)))
        like = lambda j: dict(kappa=B.zero(KEY), keys={l: B.zero(KEY) for l in S if l != j}, a=Fq.zero(1280), u=B.zero(6144) if j in S[:c.p.f + 1] else None, low=Fq.zero(1536)) | c.like_list(al)
        cl = a["opened"] = c.ask(S, "opening", lambda j: dict(al=al), like); c.blame("forms", [j for j, v in cl.items() if (v["a"] >= R17).any() or v["u"] is not None and (v["u"] > 1).any()], "form"); return cl
    def audit(c, al):
        a, i = c.att[al], c.index(al); S, p, x = a["S"], c.p, c.stock[c.att[al]["items"][0]]; cl = c.opening(al, i); seed = a["seed"] = c.fresh() if c.keeps("bytes after the claims") else b""; h = H("weights", ("audit", al, i), seed); b = a["b"]
        c.paths(al, i, cl); void = lambda j: b["notes"][j]["voids"][al[1]]
        c.blame("part below a cell", [j for j in S if not void(j) and (cl[j]["low"] >= OM).any()], "low"); c.blame("a true void", [j for j in S if void(j) and not (cl[j]["low"] == q - 1).any()], "void")
        forms_ = sums(p, S, *al, i, h, x["x"], a["xi"]); got = c.ask(S, "sums", lambda j: dict(al=al, seed=seed), lambda j: dict(x=RR.zero(40), xi=Fq.zero(3), keys=B.zero(B.copies), lists=Fq.zero(3)))
        v = {k: c.fit(S, {j: got[j][k] for j in S}, RINGS[ring_of(e)], "points", al, (k,), e, x["slot"] * (k == "x")) for k, e in forms_.items()}
        def cert(j, what): c.certs.append(("audit", dict(al=al, what=what), j)); return j
        c.blame("shares meet the sums", [cert(j, ("x",)) for j in S if not same(*expected(p, S, *al, x["slot"], h, ("x",), j, cl, got[j]["x"]))], "share"); bad = []
        for j in S:
            y, yp = noise(p, *al, j, cl[j]["kappa"], cl[j]["a"]); pad = sum((1 if j < l else -1) * stream(k, "q", 1536, ("term", *al), j, l, 0) for l, k in cl[j]["keys"].items())
            d = cl[j]["low"] if void(j) and c.keeps("whole at a void") else b["got"][j]["cells"][al[1]] * OM + cl[j]["low"]
            rest = d - mat_vec(c.A, y, ZETAS) - yp - pad - G2 * (j == S[0]) - (number(cl[j]["u"]) * inv16 if cl[j]["u"] is not None else 0)
            bad += [j] * (not same(dot(Fq, weigh("q", 3, 1536, h), rest % q), -lag(Fq, 0, j, S) * got[j]["xi"] % q * inv16 % q))
        for k, rule in (("keys", "keys meet the sum"), ("lists", "lists meet the sum")):
            if c.keeps(rule) and (not same(*expected(p, S, *al, 0, h, (k,), 0, cl, v[k])) or k == "keys" and any(not same(cl[j]["keys"][l], cl[l]["keys"][j]) for j, l in combinations(S, 2))):
                off = set()
                for what, e in singles(p, S, *al, i, h).items():
                    if (what[0] == "list") == (k == "lists"):
                        R = RINGS[ring_of(e)]; y = c.fit(S, c.ask(S, "single", lambda j: dict(al=al, what=what), lambda j: R.zero(3 if k == "lists" else KEY)), R, "points", al, what, e, rule="single points fit")
                        off |= {cert(j, what) for j in what[1:] if not same(y, claimed(p, *al, h, what, cl, j))}
                raise Event(off, at=k)
        c.blame("terms meet the sum", bad, "term")
    def certificate(c, al, what, j):
        a = c.att[al]; sg = {l: c.call(l, "seal", al=al, what=what) for l in a["S"]}; mine = c.call(j, "seal", al=al, what="opened")
        return dict(req=a["b"]["req"], a=al[1], i=a["i"], slot=c.stock[a["items"][0]]["slot"], seed=a["seed"], what=what, claim=(j, *mine), entries=[(l, *v) for l, v in sg.items()])

    # ---- the service
    def restart(c):
        if c.keeps("drop at a new coordinator"):
            for h in c.H.values(): [h.close(al=al) for al in list(h.att)]; [h.drop(name=n) for n in list(h.items)]      # this stands for the drop of all that lies in memory
            c.forget()
        c.used = {}
    def refill(c, size):
        M = tuple(j for j in c.all if j not in c.named | c.late); c.S, c.M = tuple(sorted(sorted(M, key=lambda j: (j - c.turn) % len(c.all))[:c.p.T])), M
        for x in c.stock.values(): x["st"] = ("free",) if x["st"][0] == "bound" else x["st"]
        while len(c.free("non", M)) < size: c.nonces(M, size)
        pool = [c.free("non", M), c.free("stg", M, 0), c.free("stg", M, 1)]; plan = [tuple(v[a] if a < len(v) else None for v in pool) for a in range(size)]
        c.log["carried"] += sum(bool(n) for row in plan for n in row[1:]); c.ready = sorted(c.batch("att", M, c.S, plan)["als"], key=lambda al: not c.att[al]["void"])
    def serve(c, msgs, form="slow", rho=0.0, size=4, cap=200, turns=False):
        c.form, c.turn, wait = c.form or form, 1, []
        for n, msg in enumerate(msgs):
            if turns and n % 3 == 2: c.turn += 1; c.ready = []
            while cap:
                cap -= 1
                try:
                    if not c.ready:
                        if wait: x, wait = tuple(wait), []; c.refusals(x); c.log["audits of refusals"] += 1
                        c.refill(size)
                    for j in c.S: c.H[j].approve(c.kid, c.S, b"", msg)
                    al = c.ready.pop(0)
                    if len(c.used.get(al[0], ())) == c.p.idx: c.ready = []; continue
                    if c.att[al]["void"] or c.net.rng.random() < rho: c.audit(al); c.log["audits"] += 1; continue
                    c.log["attempts"] += 1
                    if not c.upto(al, msg, c.M): wait.append(al); continue
                    first = c.fast(al) if c.form == "fast" else None
                    if first is not None and c.finish(al, first): c.log["signed"] += 1; break
                    z = c.slow(al)
                    if z is None: c.log["refused"] += 1; continue
                    if first is not None and not same(first, z): c.form = "slow"
                    if c.finish(al, z): c.log["signed"] += 1; break
                    c.dispute(al); c.log["missed"] += 1
                except Event as e:
                    c.certs = [(k, m, j) if k != "audit" else ("on_audit", c.certificate(m["al"], m["what"], j), j) for k, m, j in c.certs]
                    c.events.append(e); c.named |= e.named; c.late |= e.late - e.named; c.ready, wait = [], []
                    for x in c.stock.values(): x["by"] = tuple(j for j in x["by"] if j not in e.late)
                    if len(c.named | c.late) > c.p.f: return c
        return c


def coefficients(pts, x):
    """The coefficients of the polynomial through the points over X - x, of degree under their number."""
    n = len(pts); ys = {j: B.mul(v[0], B.inv(j ^ x)) for j, v in pts.items()}; out = [0] * n
    for j, y in ys.items():
        basis = [int(y)]
        for l in ys:
            if l != j: s = int(B.inv(j ^ l)); basis = [int(B.mul(s, (basis[k - 1] if k else 0) ^ (int(B.mul(l, basis[k])) if k < len(basis) else 0))) for k in range(len(basis) + 1)]
        out = [a ^ b for a, b in zip(out, basis)]
    return tuple(out)
