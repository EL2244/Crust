"""Holders for names_serac_inputs.py, first part: Tables A and B of proofs/serac-robust.md, with the tallies, and a dealer and a publisher."""
from _names_serac_parties import *

FIELDS = {"kid", "setup", "M", "kind", "count", "S", "salts", "late", "plan"}
def place(rid): return add(draw("q", ("src", rid), 4), neg(draw("q", ("mask", rid), 4)))      # one kept place of each batch, sent under pads
def term(name, g, S, wires):
    """The parts of a message in a tally, by ring: blind, tested wire and word."""
    if not wires: return {"B": (None, None, ("w", "B", ("word", name, g, "B"), KEY, S))}
    return {x: (draw(x, ("blind", name, g, x), RINGS[x].copies, True), w, ("w", x, ("word", name, g, x), RINGS[x].copies, S)) for x, w in wires.items()}
def seal(name, g, j, m, salt): return H("commit", name, g, j, m, salt)
def new_item(p, req, rid, g, e, i, s=None):
    base = dict(name=(g, req["kind"] if s is None else "stg", i if s is None else 2 * i + s), kid=req["kid"], st=("free",), last=None, shown=False)
    if req["kind"] == "non": return base | dict(slot=i % (p.f + 1), x=add(draw("R", ("x", rid, i), 1280, slot=i % (p.f + 1)), const("R", e[i])))
    if req["kind"] == "kit": return base | dict(slot=i % (p.f + 1), r=draw("P", ("kit", rid, i), 1), cell=add(draw("B", ("cell", rid, i), 64, slot=i % (p.f + 1)), const("B", e[i])))
    return base | dict(stage=s, line=p.line(len(req["M"])), xi=draw("q", ("xi", rid, i, s), 768))
def uhat(rid, i, eu): return add(draw("P", ("umask", rid, i), 256, rule="near"), const("P", near(eu) % P))
def run_name(net, kid, su, O, g): return H("run", kid, su, O if on(net, "O in the name of the run") else 0, g)
def whole_label(label, a, b): return label + ((min(a, b), max(a, b)),)      # each label names the pair of its key
def dispute(net, rid, Bset, ring, n, label): return H("D", rid, Bset if on(net, "set in D") else 0, ring, n, label if on(net, "label in D") else label[0])


class Preparer(Party):
    def __init__(s, net, j, corrupt=False, kem=None):
        super().__init__(net, j, corrupt); s.j = j; (s.dk, s.ek), (s.lk, s.lv), (s.sk, s.vk) = kem or net.pair("kem"), net.pair("sig"), net.pair("sig")
        s.profs, s.outside, s.setups, s.admitted, s.dealers, s.keys, s.approved, s.snap = {}, set(), {}, set(), set(), {}, set(), {}; s.restart()
    def restart(s):
        keep = {} if s.keeps("drop at restart") else {n: dict(x, st=("free",), shown=False) for n, x in s.snap.items()}
        s.salt_, s.open_, s.bat, s.runs, s.tal, s.items, s.att, s.used = None, {}, {}, {}, {}, keep, {}, {}
    def at(s, kid, j=None): return At(s.net, s.setups[s.keys[kid]["setup"]]["seeds"], s.j, j or s.j, s.keys)
    def lay(s, kid): return kid, s.keys[kid]["setup"]
    def sign(s, kid, tag, *x): return s.net.sign(s.sk, kid, tag if on(s.net, "tags") else 0, s.j, *x)

    # ---- Table A. take_profile is a word of the caller. So are the sets admitted and dealers, which Lead.setup, Lead.dealt and plays fill for it
    def take_profile(s, p, outside=False):
        try: s.need(distinct_keys=len(set(p.kems)) == p.N, distinct_links=len(set(p.links)) == p.N, distinct_claims=len(set(p.claims)) == p.N, own_claim_key=p.claims[s.j - 1] == s.vk,
                    fit_N=p.N == 3 * p.f + 1, fit_T=p.T == 2 * p.f + 1, fit_noise=p.noise == 1, fit_window=p.margin == FIT["margin"], fit_keepers=p.spare == 1)
        except Refused as e: return s.net.refused.append((s.j, "take profile", e.args[0]))
        if (p.kems[s.j - 1], p.links[s.j - 1]) != (s.ek, s.lv): return s.net.refused.append((s.j, "take profile", "base"))      # its own keys stand at its place
        s.profs[p.hash] = p; s.outside |= {p.hash} if outside else set(); return True
    @step("prof")
    def setup_salt(s, prof): held(s.profs, prof); s.salt_ = (prof, s.fresh()); return s.salt_[1]
    @step("salts")
    def setup_join(s, salts):
        prof, salt = s.salt_ or (None, None); s.salt_ = None; p = held(s.profs, prof)
        if salts[s.j - 1] != salt: raise Refused("base")
        name = H("setup", p.terms, p.claims if on(s.net, "claims in the name of the setup") else 0, salts); s.open_[name] = p; s.net.eng.call(s.j, "setup", name); return name
    @step("name")
    def setup_end(s, name):
        p = held(s.open_, name); seeds = s.net.eng.setup(p, name)
        s.setups[name] = dict(seeds={U: k for U, k in seeds.items() if s.j not in U}, terms=p.terms, claims=p.claims, origin="joint"); return name
    @step("link", "salt", "prof", "seeds")
    def take_setup(s, link, salt, prof, seeds):
        p = held(s.profs, prof); s.need(claims_from_outside=prof in s.outside); name = H("dealt setup", link, salt, p.terms, p.claims)
        s.setups.setdefault(name, dict(seeds=seeds, terms=p.terms, claims=p.claims, origin=link)); return name
    def fitting(s, p, su): x = held(s.setups, su); s.need(admitted=su in s.admitted, claims_of_the_setup=x["claims"] == p.claims)
    def store(s, kid, p, su, rho, t, pts, origin):
        s.need(stored_kid=kid not in s.keys); s.keys[kid] = dict(p=p, setup=su, rho=rho, t=t, pts=pts, own=s.fresh(), origin=origin, tr=tr_of(rho, power2round(t)[0])); return kid
    @step("prof")
    def key_salt(s, prof): held(s.profs, prof); s.salt_ = (prof, s.fresh()); return s.salt_[1]
    @step("setup", "salts")
    def key_join(s, setup, salts):
        prof, salt = s.salt_ or (None, None); s.salt_ = None; p = held(s.profs, prof); s.fitting(p, setup)
        if salts[s.j - 1] != salt: raise Refused("base")
        name = H("keygen", prof, setup, salts); s.open_[name] = (p, setup); s.net.eng.call(s.j, "key", name); return name
    @step("name")
    def key_end(s, name):
        p, su = held(s.open_, name); x = held(s.net.eng.true, name); del s.open_[name]; s.need(key_pass=x["ok"]); at = At(s.net, s.setups[su]["seeds"], s.j)
        pts = {k: at(add(draw(SIZE[k[0]][0], ("key", name) + k, SIZE[k[0]][1], True, slot=k[1]), ("c", SIZE[k[0]][0], e))) for k, e in x["e"].items()}
        return s.store(H("keyname", name), p, su, x["rho"], x["t"], pts, "generated")
    @step("name")
    def open_key(s, name):
        p, su = held(s.open_, name); s.need(no_Open_of_a_key=False); k = ("s1", 0); return At(s.net, s.setups[su]["seeds"], s.j)(add(draw("q", ("key", name) + k, 1280, True), ("c", "q", held(s.net.eng.true, name)["e"][k])))
    @step("link", "salt", "rho", "t", "prof", "setup", "pts", "kid?", "dealer?")
    def take_deal(s, link, salt, rho, t, prof, setup, pts, kid=None, dealer=None):
        """link is the authentic key at the other end of the private link, which no sender can choose."""
        p = held(s.profs, prof); s.fitting(p, setup); link = dealer if dealer and not s.keeps("dealer from the link") else link
        s.need(claims_from_outside=prof in s.outside, named_dealer=(prof, link) in s.dealers)
        return s.store(kid if kid and not s.keeps("form kid") else H("dealt", link, salt, prof, setup, rho, t), p, setup, rho, t, pts, link)
    @step("kid")
    def report(s, kid): k = held(s.keys, kid); x = (kid, k["tr"], k["p"].hash, (k["origin"], s.setups[k["setup"]]["origin"]), k["setup"]); return x, s.net.sign(s.lk, "report", *x)

    # ---- tallies
    def commit(s, name, kind, kid, g, S, wires, **more):
        parts, at = term(name, g, S, wires), s.at(kid); terms = {x: RINGS[x].mul(lag(RINGS[x], 0, s.j, S), RINGS[x].mul(at(b), at(w))) if w else None for x, (b, w, _) in parts.items()}
        m = {x: RINGS[x].add(terms[x], at(wd)) if w else at(wd) for x, (_, w, wd) in parts.items()}; m = s.net.bend(s.j, kind + " value", m)
        s.tal[name] = dict(name=name, kind=kind, kid=kid, g=g, S=S, wires=wires, parts=parts, terms=terms, m=m, salt=H(s.keys[kid]["own"], name, s.fresh()), root=None, st="committed", shut=False, echoed=False) | more
        return seal(name, g, s.j, m, s.tal[name]["salt"])
    @step("name", "root")
    def reveal(s, name, root):
        t = held(s.tal, name); s.need(given_up=not t["shut"], no_list_after_Open="dead" not in t, root_first=root is not None, one_root=t["root"] is None)
        t.update(root=root, st="revealed"); return t["m"], t["salt"]
    @step("name", "entries", "root?")
    def take(s, name, entries, root=None):
        t = held(s.tal, name); s.need(given_up=not t["shut"], no_list_after_Open="dead" not in t, no_list=t["kind"] != "refusals", one_list=t["st"] == "revealed"); t["st"] = "failed"
        if root and not s.keeps("root first"): t["root"] = root
        mine = entries | {s.j: (t["m"], t["salt"])} if s.keeps("own entry") or s.j not in entries else entries
        if set(mine) != set(t["S"]) or not all(formed(t["m"], x[0]) for x in mine.values()): raise Refused("form")
        s.need(root_test=H("root", name, t["g"], tuple(seal(name, t["g"], l, *mine[l]) for l in t["S"])) == t["root"], sum_zero=not any(RINGS[x].total(np.stack([e[0][x] for e in mine.values()])).any() for x in t["m"]))
        t["st"] = "passed"; return getattr(s, "on_" + t["kind"])(t)
    def passed(s, name): return held(s.tal, name)["st"] == "passed"

    # ---- Table B
    @step("kid")
    def salt(s, kid): held(s.keys, kid); s.salt_ = (kid, s.fresh()); return s.salt_[1]
    def item(s, name, desc):
        s.need(item_held=name in s.items)
        if name not in s.items: s.items[name] = dict(held(desc or {}, name), st=("free",), last=None, shown=False)      # rebuilt from the message
        return s.items[name]
    @step("req", "desc?")
    def join(s, req, desc=None):
        kid, salt = s.salt_ or (None, None)
        if req.keys() != FIELDS or req["kind"] not in ("non", "kit", "att") or len(req["salts"]) != len(req["M"]) or len(req["plan"]) != req["count"] * (req["kind"] == "att"): raise Refused("fields")
        k = held(s.keys, req["kid"]); p, M, S = k["p"], req["M"], req["S"]; held(s.setups, req["setup"]); att = req["kind"] == "att"
        s.need(request_kid=req["kid"] == kid, batch_setup=req["setup"] == k["setup"], preparers=ordered(M, p.all) and s.j in M, count_of_preparers=len(M) > 2 * p.f, own_salt=s.j in M and req["salts"][M.index(s.j)] == salt,
               size_of_S=len(S) == p.T * att, distinct_S=ordered(S, S), S_prepares=set(S) <= set(M))
        names = [(n, at) for row in req["plan"] for at, n in enumerate(row) if n or not at]; s.need(item_once=len({n for n, _ in names}) == len(names))
        for n, at in names:
            x = s.item(n, desc)
            if ("u" in x) != (at == 0): raise Refused("kind")
            s.need(item_kid=x["kid"] == req["kid"], item_places=x.get("stage", -1) == at - 1, item_free=x["st"][0] in ("free", "bound"), rule_on_S=not x["shown"] or set(x["last"]) <= set(M))
        rid = H("name", req); s.salt_ = None if s.keeps("forget salt") else s.salt_
        for n, _ in names:
            x = s.items[n]
            if x["st"][0] == "bound" and s.keeps("close at Join"): s.att.pop(x["st"][1], None)
            if s.keeps("lock"): x["st"] = ("locked", rid)
        s.bat[rid] = dict(req=req, rid=rid, p=p, kid=req["kid"], names=[n for n, _ in names], st="joined", old={n: dict(s.items[n]) for n, _ in names}, claimed={}, run=None)
        s.keys[req["kid"]] = k = dict(k, setup=req["setup"]); return s.commit(("join", rid), "join", req["kid"], rid, M, None, rid=rid)
    def going(s, rid):
        b = held(s.bat, rid)
        if b["st"] == "failed": raise Refused("order")      # a batch that has failed has stopped
        return b
    def on_join(s, t): b = s.going(t["rid"]); b.update(passed=True, st="round 1" if b["st"] == "joined" else b["st"]); return True
    def xi(s, b, a): return ("cat",) + tuple(b["old"][n]["xi"] if n else draw("q", ("xi", b["rid"], a, i), 768) for i, n in enumerate(b["req"]["plan"][a][1:]))
    def pads(s, kid, O, ring, n, label, key=None):
        out, R = RINGS[ring].zero(n), RINGS[ring]
        for l in set(O) - {s.j}: x = stream(key(l) if key else s.at(kid)(pairkey(kid, s.j, l)), ring, n, label, s.j, l, s.lay(kid)); out = R.add(out, x) if s.j < l else R.sub(out, x)
        return out
    @step("rid")
    def first(s, rid):
        b = held(s.bat, rid); s.need(after_Join=b["st"] != "joined")
        if b["st"] not in ("joined", "round 1"): raise Refused("order")
        req, p, kid, at = b["req"], b["p"], b["kid"], s.at(b["kid"]); b.update(st="sent 1", lock=H(s.keys[kid]["own"], "lock", rid, s.fresh()), enter={}); S, A = req["S"], matrix(s.keys[kid]["rho"])
        b["notes"], cells, leaf = dict(lock=H("lock", rid, s.j, b["lock"])), [], []
        for a, row in enumerate(req["plan"] if s.j in S else ()):
            x = b["old"][row[0]]; e = dict(a=RR.mul(lag(RR, SLOT[x["slot"]], s.j, S), K * at(x["x"]) % R17)[:, 0], kappa=at(kappa(rid, a, s.j)), keys={l: at(termkey(rid, a, s.j, l)) for l in S if l != s.j})
            e["u"] = number(at(dither(rid, a, s.j))) if s.j in S[:p.f + 1] else np.zeros(1536, np.int64); y, yp = s.net.bend(s.j, "noise", noise(p, rid, a, s.j, e["kappa"], e["a"]), e=e, p=p, rid=rid, a=a)
            d = (mat_vec(A, y % q, ZETAS) + yp + e["u"] * inv16 + s.pads(kid, S, "q", 1536, ("term", rid, a), e["keys"].get) + G2 * (s.j == S[0]) - lag(Fq, 0, s.j, S) * at(s.xi(b, a)) % q * inv16) % q
            d = s.net.bend(s.j, "term", d); e.update(y=y, dj=d, void=s.net.bend(s.j, "void", bool((d == q - 1).any()), a=a), token=H(s.keys[kid]["own"], "token", rid, a, s.fresh()), salts=[s.fresh() for _ in range(p.idx)])
            e["lists"] = s.net.bend(s.j, "lists", [(y - at(cover(rid, s.j, i))) % q for i in range(p.idx)]); leaf += [H("leaf", rid, s.j, a, i, e["salts"][i], e["lists"][i]) for i in range(p.idx)]
            cells.append(d // OM * (not e["void"])); b["enter"][a] = e
        if leaf: b["tree"] = tree(leaf); b["notes"] |= dict(root=b["tree"][-1][0], voids=tuple(e["void"] for e in b["enter"].values()), tokens=tuple(H("token", rid, a, s.j, e["token"]) for a, e in b["enter"].items()))
        b["sent"] = (lag(Fq, 0, s.j, req["M"]) * at(place(rid)) + s.pads(kid, req["M"], "q", 4, ("pad", 1, rid))) % q
        return dict(place=b["sent"], notes=b["notes"], cells=tuple(cells))
    @step("rid", "e", "notes", "J")
    def second(s, rid, e, notes, J):
        b = held(s.bat, rid); req = b["req"]; n = len(req["plan"])
        if b["st"] != "sent 1": raise Refused("order")
        b["st"] = "stopped"
        if not (formed(Fq.zero(4), e) and formed((Fq.zero(1536),) * n, J, 2**r) and set(notes) == set(req["M"]) | set(req["S"]) and all(len(notes[l].get("tokens", ())) == len(notes[l].get("voids", ())) == n for l in req["S"])): raise Refused("form")
        s.need(own_notes=same(notes[s.j], b["notes"])); b.update(st="sent 2", e=e, view=notes, J=J, g1=H("chain", rid, e, notes, J)); s.net.eng.call(s.j, "round", rid, b["g1"]); return True
    @step("rid", "outs")
    def check(s, rid, outs):
        b = held(s.bat, rid); req = b["req"]
        if b["st"] != "sent 2" or len(outs) != req["count"]: raise Refused("order")
        b.update(st="checking", outs=outs, g=H("chain", b["g1"], outs)); b["row"] = add(place(rid), const("q", -b["e"]))
        return s.commit(("last", rid), "last", b["kid"], b["g"], req["M"], {"q": add(("W", 3, b["g"], b["row"]), s.net.eng.fold_batch(req["setup"], rid, b["g1"], outs))}, rid=rid)
    def on_last(s, t): b = s.going(t["rid"]); lock = held(b, "lock"); b.update(locked=True, st="locked"); return lock
    @step("rid", "locks")
    def ready(s, rid, locks):
        b = held(s.bat, rid); req, p, g = b["req"], b["p"], b.get("g"); s.need(failed_batch=b["st"] != "failed")
        if b["st"] not in ("locked", "failed") or "locked" not in b: raise Refused("order")
        s.need(preimages=all(H("lock", rid, l, b["lock"] if l == s.j else locks.get(l)) == b["view"][l]["lock"] for l in req["M"])); b["st"] = "ready"
        if req["kind"] == "kit": s.items |= {x["name"]: x for x in (new_item(p, req, rid, g, b["outs"], i) for i in range(req["count"]))}
        for a, row in enumerate(req["plan"]):
            al, void = (rid, a), any(b["view"][l]["voids"][a] for l in req["S"]); mine = [row[0]]
            for i, n in enumerate(row[1:]):
                if not n: x = new_item(p, req, rid, g, None, a, i); n = x["name"]; s.items[n] = x | dict(st=("locked", rid))
                mine.append(n)
            whole = all(s.items[n]["st"] in (("locked", rid), ("bound", al)) or not s.keeps("lock") or s.items[n]["st"][:1] == ("bound",) and s.items[n]["st"][1][0] == rid for n in mine)
            for i, n in enumerate(mine):
                x = s.items[n]
                if x["st"] == ("locked", rid) or not s.keeps("lock") or x["st"][:1] == ("bound",) and x["st"][1][0] == rid: x.update(st=("dropped",) if void and i else ("bound", al) if whole else ("free",), last=req["S"], shown=False)
            if whole and s.j in req["S"]:
                s.att[al] = b["enter"][a] | dict(al=al, kid=b["kid"], p=p, S=req["S"], g=g, J=b["J"][a], items=mine, copy={n: dict(s.items[n]) for n in mine}, st="void" if void else "ready", tree=b["tree"], xi=s.xi(b, a),
                                                 W=add(draw("B", ("W", rid, a), 6144), const("B", b["outs"][a])), notes={l: b["view"][l]["tokens"][a] for l in req["S"]}, done=set())
        s.used.setdefault(rid, set()); s.snap |= {n: dict(x) for n, x in s.items.items()}; return True
    @step("rid")
    def fail(s, rid):
        b = held(s.bat, rid); s.need(fail_once="acted" not in b); s.failing(b); b["st"] = b["st"] if b["st"] in ("ready", "dead") else "failed"; return True
    def failing(s, b):
        if "acted" in b and s.keeps("fail once"): return      # also where Open calls it
        b["acted"] = True
        for n in b["names"]:
            x = s.items[n]
            if x["st"] == ("locked", b["rid"]) or not s.keeps("fail on locked items"): x["st"] = ("free",) if "u" in x else ("dropped",)
    @step("name")
    def drop(s, name):
        x = held(s.items, name)
        for al in [x["st"][1]] if x["st"][0] == "bound" else [] if s.keeps("drop leaves held attempts") else [al for al, a in s.att.items() if name in a["items"]]: s.att.pop(al, None)
        x["st"] = ("dropped",); return True
    @step("rid")
    def open(s, rid):
        b = held(s.bat, rid); s.need(open_after_Join="passed" in b, open_before_lock="locked" not in b); s.failing(b); b["st"] = "dead"
        if s.keeps("Open erases the lock"): b.pop("lock", None)
        if ("last", rid) in s.tal: s.tal["last", rid]["dead"] = True
        return True
    @step("rid", "what", "other?")
    def dead(s, rid, what, other=None):
        """A claim in a dead batch: points of a wire of the program, a word, a term or pads."""
        b = held(s.bat, rid); s.need(claim_after_Open=b["st"] == "dead"); at, req, kind = s.at(b["kid"]), b["req"], what[0]
        if other and not s.keeps("own view"): return at(other)
        s.need(no_claim_on_a_nonce=kind != "x", no_claim_on_streams=kind not in ("noise", "termkey"), no_claim_on_terms=kind != "d", sent_pads=kind != "pads" or "sent" in b)
        if kind == "pads": out = {l: stream(at(pairkey(b["kid"], s.j, l)), "q", 4, ("pad", 1, rid), s.j, l, 0) for l in req["M"] if l != s.j}; b["claimed"] |= out; return out
        if kind in ("word", "term", "blind", "wire"): t = held(s.tal, ("last", rid)); e = dict(word=t["parts"]["q"][2], blind=t["parts"]["q"][0], wire=t["parts"]["q"][1]).get(kind)
        if kind == "term": return t["terms"]["q"]
        if kind == "d": return b["enter"][what[1]]["dj"]
        if kind in ("src", "mask"): e = draw("q", (kind, rid), 4)
        if kind in ("xi", "x"): e = s.xi(b, what[1]) if kind == "xi" else b["old"][req["plan"][what[1]][0]]["x"]
        if kind in ("noise", "termkey", "dither"): e = value(dict(noise=kappa, termkey=termkey, dither=dither)[kind](rid, *what[1:]))
        if kind == "made": e = new_item(b["p"], req, rid, b["g"], b["outs"], what[1])["x"]      # a nonce that this batch makes
        b["claimed"][what] = (e, at(e)); return b["claimed"][what][1]

    # ---- the run for u
    @step("rid", "O", "kid?")
    def run(s, rid, O, kid=None):
        b = held(s.bat, rid); req, p = b["req"], b["p"]; kid = kid if kid and not s.keeps("key of the run") else b["kid"]
        if req["kind"] != "non" or "g" not in b: raise Refused("kind")
        s.need(run_when_ready=b["st"] == "ready", run_once=b["run"] is None, set_of_the_run=ordered(O, req["M"]) and s.j in O, size_of_the_run=len(O) > 2 * p.f)
        name = b["run"] = run_name(s.net, kid, req["setup"], O, b["g"]); at = s.at(b["kid"]); x = [new_item(p, req, rid, b["g"], b["outs"], i) for i in range(req["count"])]
        form = [RR.sub(star17(at(v["x"]), held(s.keys, kid)["pts"]["s1r", v["slot"]]), at(draw("R", ("umask", rid, i), 256, slot=v["slot"]))) for i, v in enumerate(x)]
        s.runs[name] = dict(b=b, O=O, kid=kid, x=x, form=form, st="sent")
        return tuple(RR.add(RR.mul(lag(RR, SLOT[v["slot"]], s.j, O), y), at(("w", "R", ("word", name, i), 256, O))) for i, (v, y) in enumerate(zip(x, form)))
    @step("name", "eu")
    def run_check(s, name, eu):
        u = held(s.runs, name); b = u["b"]
        if u["st"] != "sent" or not formed((Fq.zero(256),) * len(u["x"]), eu, R17): raise Refused("form")
        u.update(st="checking", eu=eu)
        if not s.keeps("nonce from the pass"): s.on_run(dict(name=("ucheck", name)))
        return s.commit(("ucheck", name), "run", b["kid"], H("chain", name, eu), u["O"], {"q": s.net.eng.fold_run(b["req"]["setup"], name, b["rid"], u["kid"], eu)})
    def on_run(s, t):
        u = s.runs[t["name"][1]]
        for i, x in enumerate(u["x"]): s.items.setdefault(x["name"], x | dict(u=uhat(u["b"]["rid"], i, u["eu"][i])))
        s.snap |= {n: dict(x) for n, x in s.items.items()}; return True


class Dealer(Party):
    """It takes the profile from its caller and the set-up with each deal. It keeps its last key and kid, which the coordinator and plays read, and it may deal again."""
    def __init__(s, net, p, corrupt=False): super().__init__(net, "dealer", corrupt); s.p, (s.sk, s.vk) = p, net.pair("sig")
    def seeds(s):
        salt = s.fresh(); name = H("dealt setup", s.vk, salt, s.p.terms, s.p.claims); x = s.net.eng.setups[name] = {U: s.fresh() for U in s.p.sets}
        return name, {j: dict(link=s.vk, salt=salt, prof=s.p.hash, seeds={U: k for U, k in x.items() if j not in U}) for j in s.p.all}
    @step("setup", "places?")
    def deal(s, setup, places=None):
        e = s.net.eng; key = s.key = KEYS[e.next % 3]; e.next += 1; salt = s.fresh(); at = places if places and not s.keeps("list of a dealer") else s.p.all
        pts = {x: share(RINGS[SIZE[x[0]][0]], s.net.rng, part_of(key, x[0]), s.p.f, at, x[1]) for x in forms(s.p.f)}
        s.kid = H("dealt", s.vk, salt, s.p.hash, setup, key.rho, key.t); e.keys[s.kid] = key
        return {j: dict(link=s.vk, salt=salt, rho=key.rho, t=key.t, prof=s.p.hash, setup=setup, pts={x: v[j] for x, v in pts.items()}) for j in at}


class Publisher(Party):
    def __init__(s, net, p, origin): super().__init__(net, "publisher"); s.p, s.origin = p, origin
    @step("kid", "setup", "rho", "t1", "reports", "prof?")
    def publish(s, kid, setup, rho, t1, reports, prof=None):
        p = s.net.profs[prof] if prof and not s.keeps("own record") else s.p
        good = {j for j, (x, sig) in reports.items() if j in p.all and s.net.valid(p.links[j - 1], sig, "report", *x)}
        if any(reports[j][0][0] != kid for j in good): raise Refused("base")
        s.need(distinct_links=len(set(p.links)) == p.N, all_reports=good == set(p.all), report_names=all(reports[j][0][1] == tr_of(rho, t1) for j in good),
               report_profile=all(reports[j][0][2] == p.hash for j in good), report_origin=all(reports[j][0][3] == s.origin for j in good), report_setup=all(reports[j][0][4] == setup for j in good)); return True
