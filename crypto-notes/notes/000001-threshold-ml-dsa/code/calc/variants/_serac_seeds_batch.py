"""Table B for serac_variants_inputs.py: salts, requests, states of items, passes and deposits."""
from _serac_seeds_keys import *

FIELDS, MORE = {"kid", "setup", "prep", "S", "kind", "count", "salts"}, {"plan", "places", "pool", "index", "dealers"}
PLACES = dict(pool=(("Gam", "P"), ("one", "P"), ("one2", "2")), kit=(("r", "P"), ("fa", "P"), ("cell", "2"), ("fa2", "2")), non=(("u", "P"),))
REST = dict(Gam="coefficient", u="coefficient", cell="cell", fa="owner", fa2="owner")      # the other fields of a place, which are empty for the other products
def rid_of(net, req): return H("name", {k: v for k, v in req.items() if k in ("kid", "setup", "salts", "kind") or on(net, "all fields in rid")})
def hand(net, pool, batch, h, l, kind, index, what):
    return ("hand", pool if on(net, "pool in the label") else 0, batch if on(net, "batch in the label") else 0, h, l, kind, index if on(net, "index in the label") else 0, what if on(net, "product in the label") else REST.get(what))


class Batches(Keys):
    def restart(s):      # the store keeps profiles, runs, set-ups, keys and admissions
        keep = {n: dict(x, st=("free",)) for n, x in s.snap.items()} if not s.keeps("drop at restart") else {}
        s.salt_, s.work, s.pending, s.mem, s.att, s.old = None, None, {}, keep, {}, getattr(s, "old", {})
        if s.keeps("approvals end at a restart"): s.approved = set()
        if s.keeps("a word serves one run"): s.admitted = {a for a in s.admitted if a[2] not in s.profs}
    def layer(s, kid, setup, v, run=None):
        su = held(s.setups, setup); s.need(keys_inside_the_setup=v in su["hs"] or type(s.profs[held(s.keys, kid)["prof"]]) is not Prof); run = run or su["run"]      # skipped under a subclass of Prof: the toy on slots makes this test itself, and the toy on kits lacks it
        return s.net.F(held(held(s.runs, run)["keys"], v), "layer", kid, *((setup, run) if on(s.net, "run in the layer label") else ()), sorted((s.j, v)))
    def pad(s, x, group, kind, shape, *lab):
        return plus(kind, [np.zeros(shape, np.int64)] + [(lambda y: y if s.j < v else neg(kind, y))(F(s.layer(x["kid"], x["setup"], v, x.get("run")), kind, shape, "pad", x["kid"], *lab, min(s.j, v), max(s.j, v))) for v in group if v != s.j])
    def fits(s, what, y, b): s.need(**{what + "_kid": y["kid"] == b["kid"], what + "_setup": y["setup"] == b["setup"], what + "_S": y["S"] == b["S"], what + "_preparers": y["prep"] == b["prep"]})
    def put(s, y, state):      # by (I1) spent and dropped are final, also at a join and at a pass
        if y["st"][0] not in ("spent", "dropped") or not s.keeps("final at join and pass"): y["st"] = state
    def close(s, al):
        x = None if s.corrupt else s.att.pop(al, None)
        for n in [x["nonce"], *x["blocks"]] if x else ():
            y = s.mem.get(n)
            if not y: continue
            y.get("set", set()).discard(al); st = y["st"]
            if st == ("bound", al) or not y.get("set") and (st == ("bound",) or y["kind"] == "non" and (st[0] == "spent" and not s.keeps("spent is final") or st[0] == "locked" and not s.keeps("locked stays"))): y["st"] = ("free",)
    def drop(s, names):
        for n in names:
            y = s.mem.get(n)
            if y and not s.corrupt:
                on_ = list(y.get("set", ())) + list(y["st"][1:2] if y["st"][0] == "bound" else ()); y["st"] = y["st"] if y["st"][0] == "spent" else ("dropped",)
                for al in on_ if s.keeps("drop closes") else (): s.close(al)
                if "items" in y and s.keeps("items drop with the pool"): s.drop([(n[0], i["index"]) for i in y["items"]])
    @step("names")
    def end(s, names):
        for n in names:
            if isinstance(s.pending.get(n), dict) and s.keeps("a named batch fails"): s.drop(s.pending.pop(n)["named"])
        [s.close(n) for n in names]; s.drop([n for n in names if n in s.mem]); return True
    @step("kid", "setup")
    def salt(s, kid, setup):
        r = held(s.keys, kid); p = s.profs[r["prof"]]; su = held(s.setups, setup)
        if "1" in p.V: s.need(salt_holders=su["hs"] in p.sets, salt_terms=su["terms"] == p.terms, salt_admitted=s.admits(setup, kid))
        else: s.need(one_setup=setup == r["setup"])
        s.salt_ = (kid, setup, s.fresh(64)); return s.salt_[2]
    @step("req")
    def join(s, req):
        kid, setup, salt = s.salt_ or (None, None, None); r = held(s.keys, req.get("kid")); p = s.profs[r["prof"]]; su = held(s.setups, req.get("setup"))
        if not FIELDS <= req.keys() <= FIELDS | MORE or req["kind"] not in ("non", "kit", "att", "blk"): raise Refused("fields")
        prep, S, kind, plan = req["prep"], req["S"], req["kind"], req.get("plan", []); b = dict(kid=req["kid"], setup=req["setup"], S=S, prep=prep, kind=kind); me = s.j in S
        once, told = lambda *lists: all(len(set(x)) == len(x) for x in lists), req["dealers"] if "dealers" in req and not on(s.net, "form roles") else None
        s.need(names_of_the_salt=(req["kid"], req["setup"]) == (kid, setup), own_salt=req["salts"].get(s.j) == salt,
               **(dict(preparers_of_the_setup=prep == su["hs"]) if "1" in p.V else dict(M_preparers=len(prep) == p.M, distinct_preparers=len(set(prep)) == len(prep))), a_party_once=once(prep, S, told or ()), preparers_in_order=list(prep) == sorted(prep),
               preparers_hold=set(prep) <= set(su["hs"]), itself_a_preparer=s.j in prep, enough_preparers=len(set(prep)) >= 2 * p.f + 1,
               admitted_S=len(set(S)) == len(S) == p.T and set(S) <= set(p.A) and list(S) == sorted(S), S_prepares=set(S) <= set(prep), program=kind != "blk" or "4" in p.V, counts=1 <= (len(plan) if kind == "att" else req["count"]) <= 64)
        dealers, panel = p.deal_by(prep) if told is None else told, p.panel(S, prep)      # the tests of the engine and of row A7 on cores on roles
        s.need(a_role_once=once(dealers, panel), roles_inside={*dealers, *panel * (p.kind == 1)} <= set(prep), number_of_dealers=len(dealers) == p.f + 1, panels_at_the_join=len(set(prep)) >= 2 * p.f + 1, holders_of_dithers=kind != "att" or len(set(S)) > p.f)
        if ("pool" in req) != (kind == "non" and p.kind == 1 and "3" not in p.V) or ("places" in req) != (kind == "blk") or any(len(x) != 1 + len(p.blocks) or not x[0] for x in plan): raise Refused("fields")
        if "pool" in req: y = held(s.mem, (req["pool"], "pool")); s.need(pool_not_dropped=y["st"][0] != "dropped"); s.fits("pool", y, b); b["pool"] = req["pool"]
        if kind == "blk": s.need(block_of_the_profile=all(tuple(x) in p.blocks for x in req["places"]))
        old, names = [(n, at) for x in plan for n, at in zip(x[1:], p.blocks) if n], [x[0] for x in plan]
        count = req["count"] if kind != "att" else len(plan) * len(p.blocks) - len(old)
        new = list(req["index"]) if "index" in req and not on(s.net, "form indexes") else list(range(1, count + 1))
        s.need(block_once=once([n for n, _ in old]), at_most_m0=all(names.count(n) <= p.m0 for n in names), an_item_once=once(new, [n for n, _ in old], names * ("5" not in p.V)))      # the last stands for all tests of the base on an item twice, which (V5) lifts for nonces
        for n, at in old + [(n, None) for n in dict.fromkeys(names) if me]:
            y = held(s.mem, n); s.need(kind_of_item=y["kind"] == ("blk" if at else "non")); s.fits("block" if at else "nonce", y, b)
            if at: s.need(block_places=y.get("at") == at, block_openers=y.get("O") == p.openers(S, at[1]))
            if me: s.need(held_as_signer=y["signer"], free_or_bound=y["st"][0] in ("free", "bound"))
            elif y["st"][0] == "dropped": raise Refused("not held")
        rid = rid_of(s.net, req); locked = [n for n, _ in old] + list(dict.fromkeys(names))
        for n in locked if me else ():
            y = s.mem[n]
            for al in list(y.get("set", ())) + list(y["st"][1:2] if y["st"][0] == "bound" else ()) if s.keeps("close at the join") else (): s.close(al)
            s.put(y, ("locked", rid) if s.keeps("lock") or s.corrupt else ("free",)); y.get("set", set()).clear()
        b |= dict(new=new, locked=locked if me else [], named=locked, atts=[dict(nonce=x[0], old=x[1:]) for x in plan], places=req.get("places"), y={}); W = {}
        for t, A in enumerate(b["atts"] if me else ()):
            g = stream(s.fresh(48), r["own"], rid, t) if s.keeps("fresh noise") or s.corrupt else stream(r["own"], rid); a = s.mem[A["nonce"]].get("a")
            if a is None and not s.corrupt: raise Refused("not held")
            a = np.zeros(1280) if a is None else a
            b["y"][t] = np.rint(Q * a / 2 ** 17 + g.normal(0, p.V1 ** .5, 1280) * (not (s.corrupt and s.net.quiet))).astype(np.int64) % Q
            W[t] = intt(mat(matrix(r["rho"]), ntt(b["y"][t].reshape(5, 256)))).ravel() + np.rint(g.normal(0, p.V2 ** .5, 1536)).astype(np.int64) + s.corrupt * s.net.bend * (np.arange(1536) == 0)
        s.salt_ = None if s.keeps("forget the salt") else s.salt_; s.pending[rid] = b
        s.net.eng.join(s.j, rid, p=p, **{k: b[k] for k in ("kid", "S", "prep", "kind", "new", "atts", "places")}, W=W, seeds=su["seeds"], dealers=dealers); return rid
    @step("rid")
    def verdict(s, rid):
        b = held(s.pending, rid); ok, out = s.net.eng.end(s.j, rid); del s.pending[rid]; p, g, me = s.profs[s.keys[b["kid"]]["prof"]], out["g"], s.j in b["S"]
        if any((x["J"] % 2 ** (p.r - p.r2)).any() for x in out.get("att", ())) and s.keeps("J on its grid"): s.drop(b["named"]); raise Refused("J on its grid")
        if not ok and s.keeps("own pass"):
            if s.keeps("fail drops"): s.drop(b["named"])
            else: [s.mem[n].update(st=("free",)) for n in b["locked"]]
            raise Refused("own pass")
        rec = dict(kid=b["kid"], setup=b["setup"], S=b["S"], prep=b["prep"], signer=me, st=("free",)); kind = dict(att="blk").get(b["kind"], b["kind"]); made = []
        at = b["places"] or [x for A in b["atts"] for x, o in zip(p.blocks, A["old"]) if not o]
        for i, (n, x) in enumerate(zip(b["new"], out.get("items", ()))):
            made.append(rec | x | dict(kind=kind, index=n, g=g) | ({"at": tuple(at[i]), "O": p.openers(b["S"], at[i][1])} if kind == "blk" else {}) | ({"set": set(), "pool": b.get("pool")} if kind == "non" else {})); s.mem[g, n] = made[-1]
        if kind != "blk": s.mem[g, "pool" if kind == "kit" else "batch"] = rec | out.get("pool", {}) | dict(kind="pool" if kind == "kit" else "batch", items=made, g=g)
        s.snap |= {n: x for n, x in s.mem.items() if n[0] == g}; s.old |= {n: x for n, x in s.mem.items() if n[0] == g}; it, shut = iter(b["new"]), []
        for t, A in enumerate(b["atts"] if me else ()):
            al, lack = (g, "att", t + 1), False; blocks = [o or (g, next(it)) for o in A["old"]]
            for n, o in [(A["nonce"], 1), *zip(blocks, A["old"])]:
                y = s.mem[n]; mine = y["st"] in (("locked", rid) if s.keeps("lock") else ("free",), ("bound", al)) or n == A["nonce"] and y["st"] == ("bound",) and any(x[0] == g for x in y["set"])
                if not o or mine or not s.keeps("still locked"): s.put(y, ("bound",) if n == A["nonce"] else ("bound", al)); y.get("set", set()).add(al)
                else: lack = True
            s.att[al] = rec | out["att"][t] | dict(nonce=A["nonce"], blocks=blocks, y=b["y"][t], g=g, step="ready")
            shut.append((al, blocks, s.keeps("void") and t + 1 in out["voids"], lack))
        for al, blocks, void, lack in shut:      # all attempts are bound first
            if void: s.drop(blocks)
            if void or lack: s.close(al)
        if p.kind == 1 and "3" not in p.V and kind != "blk":
            pool = s.mem[b.get("pool", g), "pool"]; by = pool if s.keeps("panel of the pool") else b; panel = p.panel(by["S"], by["prep"])      # row F7 of proofs/serac.md
            if s.j in by["S"] or s.j not in panel or pool["st"][0] == "dropped" and s.keeps("pool not dropped"): return True
            return s.deposits(p, pool, s.mem[g, "batch"] if kind == "non" else None, panel)
        return True
    def products(s, pool, kind, y):
        lam, l2 = pool["lam"], pool["lam2"]
        if kind == "pool": return dict(Gam=mp(lam, s.keys[pool["kid"]]["pts"]["Gam"][:, None]), one=lam, one2=l2)
        if kind == "non": return dict(u=mp(lam, y["u"][:, None]))
        return dict(r=mp(lam, y["r"]), fa=prod("P", y["fP"], y["aP"]), cell=MUL[l2[None], y["cell"][:, None]], fa2=prod("2", y["f2"], y["a2"]))
    def part(s, pool, batch, kind, y, panel, others, helper):
        """Weighted products with hand pads: a deposit of a helper, or the share of a signer."""
        out = {}
        for (what, X), v in zip(PLACES[kind], s.products(pool, kind, y).values()):
            pads = [F(s.layer(pool["kid"], pool["setup"], l), X, v.shape, *hand(s.net, pool["g"], batch, *((s.j, l) if helper else (l, s.j)), kind, y.get("index"), what)) for l in others if l != s.j]
            out[what] = plus(X, [times(X, wt(X, panel, s.j), v)] + [x if helper else neg(X, x) for x in pads])
        return out
    def deposits(s, p, pool, batch, panel):
        todo = [("non", y) for y in batch["items"]] if batch else [("pool", pool)] + [("kit", y) for y in pool["items"]]
        todo = [(k, y) for k, y in todo if y["st"][0] != "dropped"]; todo = todo if s.keeps("index from the record") else [(k, dict(y, index=i + 1) if k == "non" else y) for i, (k, y) in enumerate(todo)]
        return [(k, y.get("index"), s.part(pool, batch and batch["g"], k, y, panel, pool["S"], True)) for k, y in todo]
    @step("pool", "batch", "panel?", "shift?")
    def deposit(s, pool, batch, panel=None, shift=None):
        """shift stands for replies that the request supplies, from which a party with no memory would form its points again."""
        mem = s.old if shift is not None and not s.keeps("deposit from memory") else s.mem; x = held(mem, (pool, "pool")); p = s.profs[s.keys[x["kid"]]["prof"]]; y = batch and held(mem, (batch, "batch"))
        if "3" not in p.V or p.kind != 1 or "dropped" in x["st"] + (y["st"] if y else ()): raise Refused("not held")
        if mem is s.old and y: y = dict(y, items=[dict(i, u=(i["u"] + shift) % P) for i in y["items"]])
        own = p.panel(x["S"], x["prep"]); s.need(helper_of_the_panel=s.j in own and s.j not in x["S"])
        if y: s.fits("pair", y, x)
        return s.deposits(p, x, y, panel if panel and not s.keeps("panel from the record") else own)
