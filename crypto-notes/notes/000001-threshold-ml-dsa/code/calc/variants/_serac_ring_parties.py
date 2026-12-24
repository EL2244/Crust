"""Parties for serac_ring_inputs.py: holders and a dealer that take messages and make the tests of Tables D and E, and of the rows of Tables B and C that stand in the ring.

A field that ends in ? is a copy that a party drops while it keeps the rule which forms the value. A corrupt party runs the same code with no test, and plays read its state.
It drops such copies while the honest parties do, so that it does not stop a play itself.
"""
from _serac_ring_engine import *


cmul = lambda c, x: times(c, np.ascontiguousarray(x))
def read(kind, pts, f, whole):
    """The value at 0 of points {point: value}, from the last f + 1, or None if whole is asked and they do not fit degree f."""
    xs = tuple(pts); base = xs[-f - 1:]
    at = {"q": lambda x: sum(wq(x, y, base) * pts[y] % q for y in base) % q, "2": lambda x: xor(MUL[w2(x, y, base), pts[y]] for y in base), "R": lambda x: value({y: pts[y] for y in base}, x, 62)}[kind]
    return None if whole and not all(np.array_equal(at(x), pts[x]) for x in xs[:-f - 1]) else at(0)
def chi(d, p): g = stream("weights", d); return g.integers(0, 32, (10, 4 * sum(-(-len(p.span(*a)) // 3) for a in p.pos))), g.integers(0, q, (2, 1536))
def closing(f):      # a refusal closes the attempt that the request picked
    def run(s, al, **m):
        try: return f(s, al, **m)
        except Refused: s.close_(al); raise
    run.__name__ = f.__name__; return run
HASHED = ("kid", "setup", "prep", "S", "kind", "count", "salts")
once = lambda lists: all(len(set(x)) == len(x) for x in lists)      # no party has a role twice in one set, and no item stands twice in a request
enough = lambda roles, p: all(len(x) > p.f for x in roles)      # a line has f + 1 or more dealers, by row A7 on cores and Table C on dealt values


class Holder(Party):
    def __init__(s, net, j, corrupt=False):
        super().__init__(net, j, corrupt); s.j, s.key = j, net.rng.bytes(32)
        if corrupt: net.bad.add(s.key)
        s.profs, s.runs, s.setups, s.admitted, s.dealers, s.named, s.keys, s.taken = {}, {}, {}, set(), set(), set(), {}, set(); s.restart()      # dealers of keys, and dealers of set-ups that a profile names
    def restart(s): s.salt_, s.pending, s.replied, s.items, s.atts, s.approved = None, {}, set(), {}, {}, set()
    def take_profile(s, p):
        fit = lambda x: getattr(p, x) == FIT[x]
        try: s.need(second_kind=p.T >= 2 * p.f + 1, sizes=p.f >= 1 and p.T <= p.M <= p.N <= 31, points=len({0, *(x % 32 for x in p.pts)}) == p.N + 1, group_size=2 <= p.g <= p.N - p.f, roles=fit("dealers"), a_whole_panel=min(p.M, p.N) >= 2 * p.f + 1,
                    window_formed=fit("margin"), level=fit("level"), widths=fit("noise"), seeds_bound=p.way != "seeds" or comb(p.N, p.f) <= 5401440, line_dealers=p.way not in ("groups", "run") or fit("lines"))
        except Refused as e: return s.net.refused.append((s.j, "take profile", e.args[0]))
        assert p.keys[s.j] == s.key; s.profs[p.hash] = p; return True
    def take_run(s, run, origin="own"):
        x = s.net.eng.runs[run]; s.runs[run] = dict(holders=x["holders"], keys={k: v for k, v in x["keys"].items() if s.j in k}, origin=origin); s.setups[run] = dict(kind="run", holders=x["holders"], g=2, run=run, origin=origin)
    def admit(s, what, setup, origin, run, run_origin):
        """A word of the caller, which names a set-up and its run with their origins."""
        k = s.keys.get(what)      # by (S1) a key keeps the origins that its reports name
        try: su = held(s.setups, setup); s.need(admitted_key=k or what in s.profs, admitted_origin=su["origin"] == origin, admitted_run=su["run"] == run and held(s.runs, run)["origin"] == run_origin,
                                                later_dealer=not k or {su["origin"], s.runs[su["run"]]["origin"]} <= {"own"} | k["first"] | {d for h, d in s.named if h == k["p"].hash})
        except Refused as e: return s.net.refused.append((s.j, "admit", e.args[0]))
        s.admitted.add((what, setup))
    @step("prof")
    def setup_salt(s, prof): held(s.profs, prof); s.salt_ = (prof, None, s.fresh(64)); return s.salt_[2]
    @step("kind", "run", "salts", "holders?")
    def setup_join(s, kind, run, salts, holders=None):
        (prof, _, salt), s.salt_ = s.salt_ or (None,) * 3, None; p = held(s.profs, prof); t = p.terms(kind)
        if holders and not on(s.net, "all holders join"): t["holders"] = holders
        if kind not in ("groups", "seeds") or salts.get(s.j) != salt or any(held(s.runs, run)["holders"].get(j) != k for j, k in t["holders"].items()): raise Refused("as the base")
        s.need(setup_kind=kind == "groups" or p.way == "seeds")
        name = HK("setup", t if on(s.net, "terms in the name") else t["holders"], salts); s.net.eng.make_setup(name, t, run); s.setups[name] = t | dict(run=run, origin="own"); return name
    @step("link", "prof", "salt", "terms", "run")
    def take_setup(s, link, prof, salt, terms, run):
        p = held(s.profs, prof); held(s.runs, run); s.need(dealt_kind=terms["kind"] == "groups" or terms["kind"] == p.way == "seeds", dealt_terms=terms == p.terms(terms["kind"]))
        name = HK("dealt setup", link, salt, terms); s.setups[name] = terms | dict(run=run, origin=link); return name
    def fits(s, p, su, at):
        t = p.terms(su["kind"])
        s.need(**{at + "_holders": all(su["holders"].get(j) == k for j, k in p.keys.items()), at + "_run": su["kind"] != "run" or su["holders"].keys() <= p.keys.keys(),
                  at + "_terms": su["kind"] == "run" or all(su[x] == t[x] for x in ("g", "f", "pts"))})
    def store(s, kid, prof, rho, t, pts, origin="own", first=None):
        if kid in s.taken: raise Refused("as the base")
        s.taken.add(kid); s.keys[kid] = dict(kid=kid, p=s.profs[prof], rho=rho, t=t, pts=pts, own=s.fresh(), first=first or {origin}); return kid
    @step("prof", "setup")
    def key_salt(s, prof, setup):
        p, su = held(s.profs, prof), held(s.setups, setup)
        s.need(key_kind=su["kind"] == p.way, key_admitted=(prof, setup) in s.admitted); s.fits(p, su, "key")
        s.salt_ = (prof, setup, s.fresh(64)); return s.salt_[2]
    @step("salts", "g?")
    def key_join(s, salts, g=None):
        (prof, setup, salt), s.salt_ = s.salt_ or (None,) * 3, None; p, su = held(s.profs, prof), held(s.setups, setup)
        if salts.get(s.j) != salt: raise Refused("as the base")
        own = 2 if su["kind"] == "run" else su["g"]; g = g if g and not on(s.net, "g formed") else own
        if g not in (own, su["g"]): raise Refused("not held")      # it holds no key of such a group under this name
        s.need(program_of_the_way=(su["kind"] == "seeds") == (p.way == "seeds"))      # it lacks the keys that the program of its profile reads; with the rule dropped the program follows the set-up
        s.need(enough_preparers=p.N >= 2 * p.f + 1, g_admitted=su["kind"] != "groups" or p.admits(g), g_at_key_generation=su["kind"] != "groups" or g <= p.N - p.f,
               a_role_once=su["kind"] == "seeds" or once(p.makers(p.all, i, p.lines) for i in range(86)), enough_dealers=su["kind"] == "seeds" or enough((p.makers(p.all, i, p.lines) for i in range(86)), p))
        name = HK("keygen", prof if on(s.net, "profile in the name") else 0, setup, salts); s.pending[name] = (prof, {su["origin"], s.runs[su["run"]]["origin"]})
        s.net.eng.join(s.j, name, setup, p=p, prep=p.all, g=g); return name
    @step("name", "D")
    def key_sums(s, name, D):      # the reply to the sums of step 2, on which it sends its terms of steps 3 to 6
        held(s.pending, name)
        try: s.need(replies_once=(name, "D") not in s.replied, **{"range of D'": D.min() >= 0 and D.max() < q})
        except Refused: del s.pending[name]; raise
        s.replied.add((name, "D")); s.net.eng.jobs[name]["sums"][s.j] = D; return True
    @step("name", "told")
    def key_replies(s, name, told):
        held(s.pending, name); over = {f for f, v in told.items() if np.min(v) < 0 or np.max(v) >= TOP[f]}
        try:
            if over - {"e2"}: raise Refused("as the base")
            s.need(replies_once=name not in s.replied, **{"range of e'": "e2" not in over}, product=told["product"] == 1)
        except Refused: del s.pending[name]; raise
        s.replied.add(name); s.net.eng.jobs[name]["told"][s.j] = told; return True
    @step("name", "rho", "t")
    def key_end(s, name, rho, t):
        prof, first = held(s.pending, name); del s.pending[name]; ok, g, pts = s.net.eng.key_verdict(s.j, name, rho, t); s.need(key_pass=ok)
        return s.store(HK("keyname", g), prof, rho, t, pts, first=first)
    @step("link", "salt", "prof", "rho", "t", "pts", "setup?")
    def take_deal(s, link, salt, prof, rho, t, pts, setup=None):
        if (prof, link) not in s.dealers: raise Refused("as the base")
        s.need(way_is_a_dealer=s.profs[prof].way == "dealer")
        setup = setup if setup and not on(s.net, "none in kid") else None; su = setup and held(s.setups, setup)      # by (S1) a key keeps the origins of the set-up that its kid hashes
        s.need(key_admitted=not su or (prof, setup) in s.admitted)      # a set-up in place of none is picked as for a key generation
        return s.store(HK("dealt", link, salt, prof, setup, rho, t), prof, rho, t, pts, link, su and {link, su["origin"], s.runs[su["run"]]["origin"]})

    @step("kid", "setup")
    def salt(s, kid, setup):
        p, su = held(s.keys, kid)["p"], held(s.setups, setup)
        s.need(batch_admitted=(kid, setup) in s.admitted, batch_kind=su["kind"] == "groups" or su["kind"] == "run" and (p.g == 2 or p.two)); s.fits(p, su, "batch")
        s.salt_ = (kid, setup, s.fresh(64)); return s.salt_[2]
    def fit(s, x, b, at): s.need(**{at + "_kid": x["kid"] == b["kid"], at + "_setup": x["setup"] == b["setup"], at + "_S": x["S"] == b["S"], at + "_preparers": x["prep"] == b["prep"]})
    @step("req")
    def request(s, req):
        kid, setup, salt = s.salt_ or (None,) * 3; k = held(s.keys, kid); p, su, n = k["p"], s.setups[setup], s.net
        S, prep, plan, kind = req["S"], req["prep"], req["plan"], req["kind"]
        if not {*HASHED, "g", "plan", "ats"} <= req.keys() <= {*HASHED, "g", "plan", "ats", "index", "first"} or (req["kid"], req["setup"]) != (kid, setup) or req["salts"].get(s.j) != salt or kind not in ("non", "kit", "blk", "att"): raise Refused("as the base")
        if len(set(prep)) != len(prep) or list(prep) != sorted(prep) or not set(prep) <= set(p.all) or any(len(x[1]) != len(p.pos) for x in plan) or bool(plan) != (kind == "att"): raise Refused("as the base")
        s.need(enough_preparers=len(prep) >= 2 * p.f + 1, a_whole_panel=len(prep) >= 2 * p.f + 1)      # the engine counts the preparers, and row A7 on cores tests the panels again
        s.need(preparers=len(prep) == p.M, signers=len(set(S)) == len(S) == p.T and set(S) <= set(prep) and list(S) == sorted(S), g_of_the_setup=req["g"] in (2, su["g"]),
               g_admitted=p.admits(req["g"]), g_of_the_request=req["g"] <= len(prep) - p.f, run_at_2=req["g"] != 2 or su["kind"] == "run")
        if req["g"] not in (2, su["g"]): raise Refused("not held")      # it holds no key of such a group under this name
        s.need(program_of_a_batch=su["kind"] != "seeds")      # as in key generation; a set-up of seeds stands here with g = 0
        old, non = [x for _, bl in plan for x in bl if x], [x for x, _ in plan]
        ats = req["ats"] if kind == "blk" else [a for _, bl in plan for x, a in zip(bl, p.pos) if not x]
        count = len(ats) if kind in ("blk", "att") else req["count"]; idx = req["index"] if "index" in req and not on(n, "indexes") else list(range(count))
        s.need(an_item_once=once((idx, old)))      # all tests of the base on an item twice, which (V5) lifts for nonces
        s.need(block_of_the_profile=all(a in p.pos for a in ats), block_once=len(set(old)) == len(old), m0=all(non.count(x) <= p.m0 for x in non), a_role_once=once(p.makers(prep, a[1], p.dealers) for a in ats),
               enough_dealers=enough((p.makers(prep, a[1], p.dealers) for a in ats), p))
        b = dict(kid=kid, setup=setup, S=S, prep=prep, p=p, kind=kind, plan=plan, ats=ats, first=req["first"] if "first" in req and not on(n, "first signer") else S[0])
        for _, bl in plan:
            for x, a in zip(bl, p.pos):
                if x: y = held(s.items, x); s.fit(y, b, "block"); s.need(kind=y["kind"] == "blk", block_places=y["at"] == a, block_openers=y["openers"] == p.openers(S, a[1]))
        named = old + sorted(set(non)) if s.j in S else []
        for x in named:
            y = held(s.items, x)
            if x in non: s.need(kind=y["kind"] == "non"); s.fit(y, b, "nonce")
            s.need(as_signer=y["signer"], free_or_bound=y["state"] in ("free", "bound"))
        rid = HK("name", [req[f] for f in HASHED], req["g"] if on(n, "g in rid") else 0, req["ats"] if on(n, "places in rid") else 0, [(x if on(n, "nonce in rid") else 0, bl) for x, bl in plan], req.get("index"))
        for x in named:
            for al in list(s.items[x]["set"]) if s.keeps("close at join") else (): s.close_(al)
            if s.keeps("lock") and not s.final(x): s.items[x]["state"] = ("locked", rid)
        s.salt_, b["y"], W = None, [], []
        for t, (x, _) in enumerate(plan if s.j in S else ()):
            y = s.items[x]; a = p.row.k * (held(held(y, "part"), S) + y["const"] * (s.j == b["first"])) % 2 ** 17; g = stream(s.fresh(48), k["own"], rid, t if s.keeps("fresh noise") else 0) if s.keeps("fresh noise") else stream(k["own"], rid)
            b["y"].append(np.rint(q * a / 2 ** 17 + g.normal(0, p.V1 ** .5, 1280)).astype(np.int64) % q); W.append(mv(k["rho"], b["y"][-1]) + np.rint(g.normal(0, p.V2 ** .5, 1536)).astype(np.int64))
        names = lambda last: [(last, kind if kind != "att" else "blk", i) for i in idx]
        b["names"], s.pending[rid] = names, b
        n.eng.join(s.j, rid, setup, p=p, kid=kid, S=S, prep=prep, g=req["g"], kind=kind, plan=plan, ats=ats, idx=idx, names=names, W=W); return rid
    def final(s, x): return s.keeps("final at lock and pass") and s.items[x]["state"] in ("spent", "dropped")      # by (I1) no step writes over these states
    @step("rid")
    def finish(s, rid):
        b = held(s.pending, rid); ok, out = s.net.eng.end(s.j, rid); del s.pending[rid]; me, g = s.j in b["S"], out["g"]
        named = {x for n, bl in b["plan"] for x in [n, *bl] if x in s.items}
        ok = ok and (all((J % 4 == 0).all() for J in out.get("J", ())) or not s.keeps("J on its grid"))
        if not ok and s.keeps("own pass"):
            for x in named if s.keeps("fail drops") else (): s.drop_(x)
            for x in named:
                if s.items[x]["state"] == ("locked", rid): s.items[x]["state"] = "free"
            raise Refused("own pass")
        rec, new = {f: b[f] for f in ("kid", "setup", "S", "prep")}, b["names"](g)
        for i, (name, x) in enumerate(list(zip(new, out["new"])) + [(x["name"], x) for x in out.get("fill", ()) if not s.keeps("fill")]):
            if me or name[1] == "blk" or not s.keeps("as signer"): s.items[name] = x | rec | dict(kind=name[1], signer=me, state="free", set=set(), at=None, openers=None)
            if name[1] == "blk": s.items[name].update(at=b["ats"][i], openers=b["p"].openers(b["S"], b["ats"][i][1]))
        still = lambda x: s.items[x]["state"] == ("locked", rid) or s.items[x]["state"] == "free" and not s.keeps("lock")      # with no lock, a pass binds what is free
        fresh_, locked = iter(new), {x for x in named if still(x)}      # a nonce goes to each attempt that names it, and a block to one
        for t, (n, bl) in enumerate(b["plan"]):
            al, bl = (g, "att", t), [x or next(fresh_) for x in bl]
            if not me: continue
            mine = [x for x in [n, *bl] if x in s.items and not s.final(x) and (x in new or still(x) or x == n and x in locked or not s.keeps("still locked"))]
            for x in mine: s.items[x]["state"] = "bound"; s.items[x]["set"].add(al)
            s.atts[al] = rec | dict(p=b["p"], nonce=n, blocks=bl, y=b["y"][t], J=out["J"][t], W=out["W"][t], step="ready", xi={}, low=[])
            if t in out["voids"] and s.keeps("void closes"): [s.drop_(x) for x in bl]
            if len(mine) <= len(bl): s.close_(al)
        return True
    def close_(s, al):
        t = s.atts.pop(al, None)
        for x in [t["nonce"], *t["blocks"]] if t else ():
            y = s.items.get(x)
            if y and al in y["set"]:
                y["set"].discard(al)
                if not y["set"] and (y["state"] == "bound" or y["state"] == "spent" and not s.keeps("final at a close")): y["state"] = "free"
    def drop_(s, x):
        for al in list(s.items[x]["set"]) if x in s.items else (): s.close_(al)
        if x in s.items and s.items[x]["state"] != "spent": s.items[x]["state"] = "dropped"
    @step("names")
    def drop(s, names):
        for x in names:
            s.close_(x); s.drop_(x)
            for y in [y for y in s.items if y[0] == x] if s.keeps("drop of a pool") else (): s.drop_(y)
            if x in s.pending and s.keeps("drop of a batch"):
                b = s.pending.pop(x); [s.drop_(y) for n, bl in (b["plan"] if isinstance(b, dict) else ()) for y in [n, *bl]]
        return True

    def layer(s, t, l): run = s.setups[t["setup"]]["run"]; return HK("layer", held(s.runs[run]["keys"], (min(s.j, l), max(s.j, l))), t["kid"], run, t["setup"])
    def pad(s, t, O, mod, n, *lab, bits=62):
        out = np.zeros(n, u64)
        for l in set(O) - {s.j}:
            x = np.frombuffer(H(s.layer(t, l), "pad", t["d"], lab, size=8 * n), u64); x = x % u64(mod) if mod else cutto(x, bits)
            out = out ^ x if mod == 8 else out + (x if s.j < l else (u64(mod) - x if mod else -x))
        return out.astype(np.int64) if mod else out
    def mac(s, t, what, a, z, pts=None): return HK(s.layer(t, a + z - s.j), what, t["d"], (a, z) if on(s.net, "ends in order") else sorted((a, z)), pts if on(s.net, "points under the MAC") else 0)
    def macs(s, t, what, pts=None): return {l: s.mac(t, what, s.j, l, pts) for l in t["S"] if l != s.j}
    def holds(s, t, what, macs, pts=None): return all(macs.get(l) == s.mac(t, what, l, s.j, pts and pts.get(l)) for l in t["S"] if l != s.j)
    def at(s, al, now, then):
        t = held(s.atts, al)
        if now == "ready": s.need(ready=t["step"] == now)
        else: s.need(order=t["step"] == now)
        t["step"] = then; return t, t["p"], s.keys[t["kid"]]
    def opens(s, t, told=None): return {i: O for i, a in enumerate(t["p"].pos) for O in [told[i] if told and not on(s.net, "openers") else t["p"].openers(t["S"], a[1])] if s.j in O}
    @step("al", "ctx", "msg", "mu?", "raw?")
    @closing
    def top(s, al, ctx, msg, mu=None, raw=None):
        t, p, k = s.at(al, "ready", "top"); ap = s.approved
        s.need(approval=any(x[2:] == (ctx, msg) for x in ap), approval_kid=any(x[0] == t["kid"] for x in ap if x[2:] == (ctx, msg)) or not ap, approval_S=any(x[1] == t["S"] and (x[0] == t["kid"] or not s.keeps("approval kid")) for x in ap if x[2:] == (ctx, msg)) or not ap, context=len(ctx) < 256)
        mp_ = raw if raw and not on(s.net, "M' formed") else bytes([0, len(ctx) % 256]) + ctx + msg
        t.update(mu=mu if mu and not on(s.net, "mu formed") else hashlib.shake_256(tr_of(k["rho"], k["t"]) + mp_).digest(64), d=HK("view", al, mp_ if on(s.net, "message in d") else 0), low=[])
        return {i: OUT2[MUL[w2(0, p.pts[s.j - 1], p.at(O)), t["W"][i]]] ^ s.pad(t, O, 8, t["W"][i].size, "top", i).reshape(4, -1) for i, O in s.opens(t).items()}
    @step("al", "W", "ct?")
    @closing
    def top_reply(s, al, W, ct=None):
        t, p, k = s.at(al, "top", 0); s.need(reply_form=W.shape == (1536,) and W.min() >= 0 and W.max() < 16)
        t.update(told=W, d=HK("reply", t["d"], W if on(s.net, "W in d") else 0), w1=(W + (t["J"] >> (r - 4))) % 16); t["ct"] = ct if ct and not on(s.net, "c formed") else hashlib.shake_256(t["mu"] + w1_encode(ps, t["w1"])).digest(48)
        t["c"], t["cc"] = ball(t["ct"]); s.need(admitted_challenge=(t["cc"][1:128] ** 2).sum() <= GMAX); t["cs2"] = cmul(t["c"], k["pts"]["s2"]) % q; return True
    @step("al", "kit", "openers?", "const?", "lane?")
    @closing
    def stage(s, al, kit, openers=None, const=None, lane=None):
        t = held(s.atts, al); i = len(t["low"]); t, p, k = s.at(al, i, ("sent", i)); mine = [x for x, a in enumerate(p.pos) if a[0] == i]
        if (kit is None) != (i < ST - 1): raise Refused("fields")
        for x in mine: y = held(s.items, t["blocks"][x]); s.need(block_bound=y["state"] == "bound" and al in y["set"])
        if kit:
            y = held(s.items, kit); s.need(kind=y["kind"] == "kit", as_signer=y["signer"], kit_free=y["state"] == "free"); s.fit(y, t, "kit")
            held(y, "b1"); t["kit"] = dict(y, const=const if const is not None and not on(s.net, "constant from memory") else y["const"], lane=lane if lane is not None and not on(s.net, "lane from memory") else y["lane"])
            if s.keeps("kit mark"): y["state"] = "spent"
            if on(s.net, "kit in d"): t["d"] = HK("kit", t["d"], kit)
        for x in mine:
            y = s.items[t["blocks"][x]]; sp = p.span(*p.pos[x]); t["xi"][x] = (held(y, "xi") + 16 * p.om * t["J"][sp] - 16 * t["cs2"][sp]) % q
            if s.keeps("block mark"): y["state"] = "spent"
        out = {x: (wq(0, p.pts[s.j - 1], p.at(O)) * t["xi"][x] + s.pad(t, O, q, len(t["xi"][x]), "stage", x)) % q for x, O in s.opens(t, openers).items() if x in mine}
        if kit:
            y = t["kit"]; t["om"] = np.concatenate([held(s.items, t["nonce"])["u"], k["pts"]["gam"], y["rho"]]).reshape(-1) @ p.factors(t["c"], t["cc"], y["fac"], y["lane"])
            out["D"] = int(cutto(mul(weight(0, p.pts[s.j - 1], p.at(t["S"])), t["om"]) @ TR + U(s.pad(t, t["S"], None, 1, "mask", bits=62 if on(s.net, "pad of 62 bits") else 8))[0], 62))
        return out
    @step("al", "low", "D")
    @closing
    def stage_reply(s, al, low, D):
        t = held(s.atts, al); i = len(t["low"]); t, p, k = s.at(al, ("sent", i), i + 1 if i < ST - 1 else "call")
        s.need(reply_form=low.shape == (768,) and (D is None or 0 <= D < 2 ** 62), window=p.inside(low)); t["low"].append(low); t.update(d=HK("reply", t["d"], low if on(s.net, "low in d") else 0, D if on(s.net, "D in d") else 0), D=D); return True
    def spend(s, al, t):
        y = held(s.items, t["nonce"]); s.need(nonce_bound=y["state"] == "bound" and al in y["set"])
        if s.keeps("nonce mark"): y["state"] = "spent"
        for a in y["set"] - {al} if s.keeps("close the set") else (): s.close_(a)
    @step("al")
    @closing
    def call(s, al):
        t, p, k = s.at(al, "call", "echo")
        if s.keeps("mark at the call"): s.spend(al, t)
        return s.macs(t, "echo")
    @step("al", "macs", "seed?", "J?")
    @closing
    def lists(s, al, macs, seed=None, J=None):
        t, p, k = s.at(al, "echo", "list"); s.need(echo=lambda: s.holds(t, "echo", macs)); held(dict(enumerate(t["low"])), ST - 1); a, z = chi(t["d"], p) if seed is None or on(s.net, "weights from d") else seed
        x = np.concatenate([t["xi"][i] for i in range(len(p.pos))]) + (0 if J is None or on(s.net, "J from memory") else 16 * p.om * (J - t["J"]))
        dw = np.concatenate([(t["W"][i] ^ wires(t["told"][p.span(*at)])).reshape(-1) for i, at in enumerate(p.pos)])
        t["p1"] = (xor(MUL[a, dw].T), (z * ((x - np.concatenate(t["low"])) % q) % q).sum(1) % q, cutto(t["om"] + t["kit"]["b1"] * u64(on(s.net, "blind b1")), 62))
        return t["p1"], s.macs(t, "list", t["p1"])
    def gather(s, t, pts, own):
        s.need(all_lists=set(pts) | {s.j} == set(t["S"]) and len(set(t["S"])) == t["p"].T); pts = pts | ({s.j: own} if s.keeps("own point") or s.j not in pts else {})
        return {t["p"].pts[l - 1]: pts[l] for l in sorted(pts)}
    @step("al", "pts", "macs", "D?")
    @closing
    def verdict(s, al, pts, macs, D=None):
        t, p, k = s.at(al, "list", "4b"); got, fit = s.gather(t, pts, t["p1"]), s.keeps("degree")
        v = [read(kd, {x: y[i] for x, y in got.items()}, p.f, fit) for i, kd in enumerate("2qR")]
        if s.keeps("4b on true"):
            s.need(list_MACs=lambda: s.holds(t, "list", macs, pts), degree=all(x is not None for x in v))
            s.need(top_list=not v[0].any(), low_list=not v[1].any(), number_list=(tr(v[2], 62) + t["kit"]["const"]) % 2 ** 62 == t["D"] % 2 ** 62)
        if not s.keeps("mark at the call") and not s.corrupt: s.spend(al, t)
        y = t["kit"]; t["p2"] = int(MUL[TH2[y["lane"]], xor(y["cells"][p.cells(D if D is not None and not on(s.net, "j0 from d") else t["D"])])] ^ y["b2"] * on(s.net, "blind b2"))
        return t["p2"], s.macs(t, "verdict", t["p2"])
    @step("al", "pts", "macs")
    @closing
    def respond(s, al, pts, macs):
        t, p, k = s.at(al, "4b", "done"); v = read("2", s.gather(t, pts, t["p2"]), p.f, s.keeps("degree in 4c"))
        s.need(verdict_MACs=lambda: s.holds(t, "verdict", macs, pts), degree_in_4c=v is not None); s.need(trace_1=TR2[v] == 1)
        z = (t["y"] + cmul(t["c"], k["pts"]["s1"] * wq(0, p.pts[s.j - 1], p.at(t["S"])) % q) + s.pad(t if on(s.net, "masks read d") else t | dict(d=al), t["S"], q, 1280, "release")) % q
        if not s.corrupt: s.close_(al)
        return z


class Dealer(Party):
    def __init__(s, net, p): super().__init__(net, "dealer"); s.p, s.key = p, net.rng.bytes(32)
    @step()
    def deal(s):
        e = s.net.eng; k = KEYS[e.next % 3]; e.next += 1; salt = s.fresh(64); pt = key_points(stream(s.fresh()), s.p, k, whole=s.keeps("whole ring"))
        e.keys[HK("dealt", s.key, salt, s.p.hash, None, k.rho, k.t)] = (k, k.s1, k.gam)
        return {j: dict(link=s.key, salt=salt, prof=s.p.hash, rho=k.rho, t=k.t, pts=pt[j]) for j in s.p.all}
