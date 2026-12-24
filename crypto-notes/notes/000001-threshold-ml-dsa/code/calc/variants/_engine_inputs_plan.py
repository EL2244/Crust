"""Programs as plain data for large_engine_inputs.py, with the supply of link and check, and the tests of Table C."""
from _engine_inputs_program import *


class Prog:
    """A term is (factor, x, y or None, U). U is None by elements, and else it holds one map on the slots for each value.
    A factor is None, a vector, ("view", key, a, b) for a + b times a value of the view, or ("lift", name, k) for the factor of a lifted value under public replies."""

    def __init__(s, pf): s.pf, s.w, s.places, s.claims, s.ties, s.outs, s.narrow, s.pools, s.opt, s.forms, s.more = pf, {}, [], [], [], {}, set(), {}, {}, set(), []

    def wire(s, name, ring, how, rnd=1, dom="lanes", single=False, owner=None, n=1, **more):
        s.w[name] = dict(ring=ring, how=how, rnd=rnd, dom="whole" if ring == "F" and dom in ("lanes", "plain") else "equal" if ring == "F" and dom == "same" else dom, single=single, owner=owner, n=n, turn=(0, 1), **more)
        if how in ("drawn", "kept") and "at" not in more and "mask" not in more:      # a kept wire may name another wire, whose draft is its mask
            s.w[name]["at"] = s.take(ring, ("src", s.w[name]["dom"], single), n)
        return name

    def take(s, ring, kind, n=1):
        s.pools[ring, kind] = s.pools.get((ring, kind), 0) + n
        return ring, kind, s.pools[ring, kind] - n

    def place(s, kind, name, ring, rnd, **more): s.places.append(dict(dict(terms=[], const=0, panel=None, to="all", reads=()), kind=kind, name=name, ring=ring, rnd=rnd, **more)); return name
    def drawn(s, name, ring, **a): return s.wire(name, ring, "drawn", **a)
    def owned(s, name, ring, p, **a): return s.wire(name, ring, "owned", owner=p, **a)
    def chosen(s, name, ring, p, fn, reads=(), **a): return s.wire(name, ring, "chosen", owner=p, fn=fn, reads=reads, **a)
    def add(s, name, parts, ring=None): a = s.w[parts[0][1]]; return s.wire(name, ring or a["ring"], "sum", max(s.w[x]["rnd"] for _, x in parts), a["dom"], a["single"], parts=parts)
    def U(s, ring, *at, dom="lanes"): return s.pf.dual(ring, "whole" if ring == "F" else dom, False)[list(at)] if at else s.pf.dual(ring, "whole" if ring == "F" else dom, False)
    def size(s, x): w = s.w[x]; return len(s.pf.base(w["ring"], w["dom"], w["single"]))

    def mixed(s, name, ring, E, owners, fn=None, n=1, **a):
        """Rows of E on columns of these owners, n columns each. fn gives chosen columns."""
        cols = [s.wire((name, p, t), ring, "col", owner=p, fn=fn, reads=(), **a) for p in owners for t in range(n)]
        return [s.wire((name, i), ring, "mixed", row=list(zip(e, cols)), **a) for i, e in enumerate(E)], cols

    def held(s, name, ctx, narrow=False):
        rec = ctx.rec(name); s.wire(name, rec["ring"], "carried" if name in ctx.body["wires"] else "lasting", 0, ctx.shape(name)[0], ctx.shape(name)[1], rec.get("owner"))
        if narrow: s.narrow.add(name); s.forms.add("a")
        return name

    def keep(s, name, ring, rnd, terms, const=0, panel=None, aim="gate", public=False, mask=None, pos=None, at=None, kind="keep", into=None, **a):
        """By elements (panel None) on a bundle with this aim, or by values under a drawn mask. public: the reply is public, and the mask takes its slice in Deal."""
        if panel is None:
            at = at or s.take(ring, ("bundle", aim)); new = [(name if aim != "cut" else (name, i), dict(dom=d, single=g, at=at, part=i)) for i, (_, d, g) in enumerate(aims(ring, aim, s.pf.shape))]
        else:
            new = [(into or name, a)]
        given = mask
        for x, b in new:
            if public or kind == "loose":
                own = given or s.wire(("mask", x), ring, "drawn", **b); m, mask = s.w[own], mask or own
                if kind == "keep" and x not in s.w: s.wire(x, ring, "pub", rnd, m["dom"], m["single"], mask=own)
            elif x not in s.w:
                s.wire(x, ring, "kept", rnd, **b)
        return s.place(kind, name, ring, rnd, terms=terms, const=const, panel=panel, at=at, aim=aim, new=[x for x, _ in new], public=public, mask=mask, pos=list(range(s.size(mask or new[0][0]))) if pos is None else pos)

    def loose(s, name, ring, rnd, terms, panel, to, mask=None, pos=None, **a): s.keep(name, ring, rnd, terms, panel=panel, mask=mask, pos=pos, kind="loose", **a); s.places[-1]["to"] = to; return s.places[-1]["mask"]

    def open(s, name, ring, rnd, terms, const=0, panel=None, to="all", at=None, whole=False):
        s.forms |= set() if to == "all" else {"c"}
        return s.place("open", name, ring, rnd, terms=terms, const=const, panel=panel, to=to, at=None if panel else at or s.take(ring, ("zero", whole)))

    def listed(s, name, ring, rnd, p, fn, reads=(), mask=None, pos=None, late=False, into=None, **a):
        mask = mask or s.wire(("mask", name), ring, "draft" if late else "owned", owner=p, **a); s.forms |= {"b"} if late else set()
        if not into: s.wire(name, ring, "late" if late else "pub", rnd, owner=p, mask=mask, **a)
        return s.place("late" if late else "list", name, ring, rnd, owner=p, fn=fn, reads=reads, mask=mask, new=[into or name], pos=list(range(s.size(name))) if pos is None else pos)

    def note(s, name, rnd, p, fn, reads=()): return s.place("note", name, None, rnd, owner=p, fn=fn, reads=reads)
    def sum(s, name, rnd, senders, fn, reads=(), wire=None, slot=0): return s.place("sum", name, "F", rnd, panel=senders, fn=fn, reads=reads, terms=[(None, wire, None, s.U("F", slot))] if wire else [])

    def lift(s, name, rnd, m, terms=(), public=False, whole=False):
        """Gives the wire of parities. lifted() gives the terms of the lifted value."""
        rho = s.wire(("rho", name), "R", "drawn", **(dict(at=s.take("R", ("lift",))) if terms else {}))
        for x in () if public else ("root", "iota"): s.wire((x, name), "R", "back", rnd)
        s.wire(name, "E", "parity", rnd, lift=name)
        if not public: s.add(("gap", name), [(1, rho), (-1, ("root", name))])
        return s.place("lift", name, "R", rnd, terms=list(terms), m=m, public=public, at=s.take("R", ("zero", whole)))

    def lifted(s, name, k, U=None):
        pl = s.find(name); V = s.pf.G("R").V
        return ((("lift", name, k), ("rho", name), None, U), ("lift", name, k)) if pl["public"] else ((np.full(V, k), ("iota", name), ("gap", name), U), 0)

    def claim(s, ring, terms, const=0, by=None, more=False): s.claims.append(dict(ring=ring, terms=terms, const=const, by=by, more=more))
    def tie(s, numbers, side, const=0): s.ties.append(dict(ring="F", numbers=numbers, side=side, const=const))
    def out(s, wire, addresses=(), owner=None): s.outs[wire] = dict(addresses=dict(addresses), owner=owner); return wire
    def find(s, name): return next(pl for pl in s.places if pl["name"] == name)
    def parts(s, x): return set().union(*(s.parts(y) for _, y in s.w[x]["parts"])) if s.w[x]["how"] == "sum" else {x}
    def when(s, key): return max([pl["rnd"] for pl in s.places if pl["name"] == key or key in pl.get("new", ())] + [0])
    def sliced(s, rnd): return [x for x, w in s.w.items() if w["how"] in ("drawn", "owned", "chosen", "mixed", "kept", "late", "back") and w["rnd"] == rnd and not w.get("unsliced")]      # unsliced: a mask that is read as a draft
    def degree(s, x): return max(s.pf.K - 1 if s.w[y]["how"] == "one" else s.pf.f if s.w[y]["single"] else s.pf.D for y in s.parts(x))

    def sealed(s):
        fixed = lambda pl: all(y is None and not isinstance(c, tuple) and all(s.w[z]["how"] in ("drawn", "owned", "mixed", "carried", "one") for z in s.parts(x)) for c, x, y, _ in pl["terms"]) and not any(x[0] == "view" for x in pl["reads"])
        return all(fixed(pl) for pl in s.places if pl["kind"] in ("open", "sum"))

    def terms(s):
        for x in s.places + s.claims:
            for t in x["terms"]: yield x, t
        for t in s.ties:
            for b, side in t["side"].items():
                for c, x in side: yield dict(kind="tie"), (c, x, None, s.U("F"))

    def finish(s, on):
        """The link and the supply of the check. on(rule) is false for a rule that all leave out."""
        pf, V, (m, wd, t, _) = s.pf, s.pf.G("E").V, SUMS; K, kb = pf.K, pf["kb"]
        reads = [2] + [s.w[x]["rnd"] for ti in s.ties for _, bits, _, _ in ti["numbers"] for x in bits] + [s.w[y]["rnd"] for ti in s.ties for side in ti["side"].values() for _, x in side for y in s.parts(x)]
        reads += [s.when(c[1]) for ti in s.ties for c in [ti["const"]] + [c for side in ti["side"].values() for c, _ in side] if isinstance(c, tuple)]
        s.r1, s.dealers = max(reads) if on("r1 formed") else s.opt.get("r1", max(reads)), {}
        for ti in s.ties:
            for p, bits, _, _ in ti["numbers"]: s.dealers[p] = s.dealers.get(p, t * (wd + kb)) + V * len(bits)
        for p in sorted(s.dealers):
            if s.opt.get("chosen nu"): s.chosen(("nu", p), "F", p, lambda env: np.zeros((1, K), np.int64), n=-(-t // K), link=True)
            else: s.owned(("nu", p), "F", p, n=-(-t // K), link=True)
            fn = lambda env, p=p: np.resize(np.r_[(env["nu", p].ravel()[:t, None] >> np.arange(wd) & 1).ravel(), np.zeros(-t * wd % V, np.int64)], (-(-t * wd // V), V))
            if s.opt.get("late N"): s.listed(("N", p), "E", s.r1 + 1, p, fn, [("nu", p)], late=True, n=-(-t * wd // V), link=True)
            else: s.chosen(("N", p), "E", p, fn, [("nu", p)], n=-(-t * wd // V), link=True)
            s.wire(("k", p), "E", "pub", s.r1 + 2, owner=p, n=-(-t * kb // V), mask=s.owned(("mask", "k", p), "E", p, n=-(-t * kb // V), link=True), link=True)
            s.dealers[p] = d = (s.dealers[p] - 1).bit_length()
            s.owned(("tree", p), "E", p, dom="whole", n=18 * -(-(d * (d + 1) // 2) // K), link=True)
        for i in range(2 * bool(s.ties)):
            if i == 0 or not s.opt.get("one coin"): s.drawn(("coin", i), "E", dom="whole", single=not s.opt.get("one coin"), n=9, link=True)
        if s.opt.get("one coin"): s.opt["coin cover"] = s.take("E", ("zero", True), 18)
        s.r0 = max([2] + [pl["rnd"] for pl in s.places] + [s.r1 + 4] * bool(s.ties))
        s.rings, s.levels, lists = [r for r in "ERF" if any(w["ring"] == r for w in s.w.values())], {}, pf["end"] == "lists"
        for r in s.rings:
            R = RINGS[r]
            n = 3 + sum(y is not None for x, (_, _, y, _) in s.terms() if x.get("to", "all") == "all" and x["kind" if "kind" in x else "ring"] != "loose" and ("E" if x.get("kind") == "lift" else x.get("ring")) == r)
            n += (r == "E") * sum(s.dealers.values()) + (r == "R") * sum(2 + (not pl["public"]) for pl in s.places if pl["kind"] == "lift")
            s.levels[r] = b = blocks(n)
            for name, dom, single, n in (("x0", "whole", False, R.e * R.w), ("y0", "whole", False, R.e * R.w), ("masks", "whole", lists, R.e * sum(2 * x - 2 if lists else -(-(2 * x - 2) // K) for x in b)),
                                         ("beta", "equal", False, R.e * R.w), ("mu", "whole", True, R.e * (R.w if lists else 1)), ("by", "whole", False, R.e)):
                s.drawn((name, r), r, dom=dom, single=single, n=n, link=True)
            s.opt["cover", r] = s.take(r, ("zero", True), R.e * R.w)
        rows = len(pf["xs"])
        s.deals = [(("pool", r, kind, i), r, kind, p, RINGS[r].w * -(-n // (rows * RINGS[r].w))) for (r, kind), n in s.pools.items() for i, p in enumerate(pf["dealers"])]
        s.deals += [(x, w["ring"], ("src", "whole" if "fn" in w and w["fn"] else w["dom"], w["single"]), w["owner"], w["n"]) for x, w in s.w.items() if w["how"] in ("owned", "chosen", "draft", "col")]
        s.phases = ["deal"] + list(range(2, s.r0 + 1)) + ["notes"] + [("level", i) for i in range(max(len(b) for b in s.levels.values()))] + ["echo", "form"] + ["blind"] * (not lists) + ["last"]
        return s


def table_c(s, pr, ctx):
    pf, W, kind = pr.pf, pr.w, lambda *k: [pl for pl in pr.places if pl["kind"] in k]
    holds = lambda t, ws: any(pr.parts(x) & ws for x in t[1:3] if x is not None)
    of_link = lambda pl: pr.opt.get("late N") and pl["name"] == ("N", pl.get("owner"))      # the one place that the link may add
    added = {(x, p) for x in ("N", "nu") for p in pr.dealers}      # the chosen wires that the link adds, by their names
    inputs = [pl for pl in kind("late", "list") if not of_link(pl)] + [dict(w, name=x) for x, w in W.items() if w.get("fn") and x not in added]
    readers = inputs + kind("note", "sum")
    views = [c[1] for c in [t[0] for _, t in pr.terms()] + [x["const"] for x in pr.places + pr.claims + pr.ties] + [x for pl in readers for x in pl["reads"]] if isinstance(c, tuple) and c[0] == "view"]
    read = lambda ws: any(holds(t, ws) for _, t in pr.terms()) or any(x in ws for pl in readers for x in pl["reads"]) or any(x in ws for t in pr.ties for _, bits, _, _ in t["numbers"] for x in bits)
    shown = lambda ws: any(pr.parts(x) & ws for x in pr.outs)
    lies = lambda w: None if w["how"] == "kept" and "mask" in w and W[w["mask"]] is not w else w.get("at")      # a kept wire that names another wire as its mask has the draft of this mask, whatever word it names
    fits = lambda w, pl, i, d, g: (lies(w), w.get("part", 0), w["how"], w["rnd"], w["single"]) == (pl["at"], i, *(("drawn", 1) if pl["public"] else ("kept", pl["rnd"])), g) and w["dom"] == ("whole" if (w["ring"], d) == ("F", "lanes") else d)
    mus = [(pl, x, y) for pl in kind("keep") if pl["panel"] is None for i, (x, (_, d, g)) in enumerate(zip(pl["new"], aims(pl["ring"], pl["aim"], pf.shape))) for y in (W if pl["public"] else [x]) if fits(W[y], pl, i, d, g)]
    home = {y: pl["name"] for pl, x, y in mus}      # the wires on the bundle of a place: its masks under a public reply, whatever the program calls them, and else its new wires
    under = lambda pl: W[pl["new"][0]].get("mask", pl["mask"] or pl["new"][0]) if pl["kind"] in ("list", "late") else pl["mask"] or W[pl["new"][0]].get("mask", pl["new"][0])      # the wire whose points, draft or values the senders take off
    masked, sealed = [dict(pl, mask=under(pl) if i == 0 else W[x].get("mask", x), new=[x]) for pl in pr.places if pl.get("mask") or pl["kind"] in ("list", "late") or pl["kind"] == "keep" and pl["panel"] for i, x in enumerate(pl["new"])], pr.sealed()
    masked += [dict(pl, mask=y, new=[x]) for pl, x, y in mus if pl["public"]]
    gives = lambda pl, x: W[x]["how"] == ("late" if pl["kind"] == "late" else "kept" if pl["kind"] == "keep" and not pl["public"] else "pub") and W[x].get("mask", x) == pl["mask"]      # x is the new wire of this mask
    drafts = {pl["mask"] for pl in masked if pl["kind"] == "keep" and pl["mask"] == pl["new"][0] and W[pl["mask"]]["how"] == "kept"}      # the mask is the draft of the new wire, which bears the same name here
    masks, loose = {pl["mask"] for pl in masked if pl["kind"] != "loose"}, {pl["mask"] for pl in kind("loose")}
    covered, under_c = [pl for pl in kind("keep") if pl["public"] and (pl["name"] in views or pl["name"] in pr.opt.get("later", ()) and s.keeps("later readers"))], {pl["name"]: pl for pl in kind("open") if pl["to"] != "all"}
    covers = [pl["at"] for pl in kind("keep", "open", "lift") if pl["panel"] is None] + [at[:2] + (at[2] + i,) for r in pr.rings for at in [pr.opt["cover", r]] for i in range(RINGS[r].e * RINGS[r].w)]
    pieces = [(under(pl), v) for pl in kind("keep", "loose", "list", "late") if pl["panel"] or pl["kind"] != "keep" for v in pl["pos"]]
    bundles = [pl["at"] for pl in kind("keep") if pl["panel"] is None]; pieces += [(at, v) for at in bundles for v in range(pf.G(at[0]).V)]
    pieces += [(("rho", pl["name"]), v) for pl in kind("lift") if pl["terms"] for v in range(pf.G("R").V)]      # the bits of a lift take the parities of rho
    def apart(x):      # loose places take coordinates of the slots off their values, and these must be independent on the domain of the mask
        w, pos = W[x], [v for pl in kind("loose") if pl["mask"] == x for v in pl["pos"]]; B = pf.base(w["ring"], w["dom"], w["single"])
        A = pf.dual(w["ring"], "whole", w["single"])[pos].reshape(len(pos), -1)[:, :B.shape[1]] @ B.T
        return len(echelon(A, RINGS[w["ring"]].mod, range(len(B)))[1]) == len(pos)
    word = lambda x: lies(W[x]) or (0, ("",))      # a place by values under the wire of a bundle takes this bundle again
    again = [word(x) for pl in kind("keep", "loose") if pl["panel"] for x in [under(pl)] if word(x)[1][0] == "bundle"]; covers += again; pieces += [(at, 0) for at in again]
    lift, deg = {x for x in W if isinstance(x, tuple) and x[0] in ("rho", "root", "iota")}, lambda t: sum(pr.degree(x) for x in t[1:3] if x is not None)
    value = lambda t: isinstance(t[0], tuple) and t[0][0] == "lift" or isinstance(t[1], tuple) and t[1][0] == "iota" and t[2] == ("gap", t[1][1])
    lanes, new = lambda x: W[x]["ring"] == "F" or all(W[y]["dom"] in ("lanes", "plain", "equal") for y in pr.parts(x)), lambda pl: any(W[y]["rnd"] > 0 and W[y]["how"] != "one" for t in pl["terms"] for x in t[1:3] if x is not None for y in pr.parts(x))
    elements, rhos, from_c = [pl for pl in kind("keep", "open", "lift") if pl["panel"] is None], {("rho", pl["name"]): pl for pl in kind("lift") if pl["terms"]}, set()
    uses = {(w["at"][:2] + (w["at"][2] + i,), ("place", home[x]) if x in home else ("wire", x)) for x, w in W.items() if lies(w) for i in range(w["n"])} | {(pl["at"], ("place", pl["name"])) for pl in elements}
    uses |= {(("E", ("aimed",), W[x]["at"][2]), ("place", pl["name"])) for x, pl in rhos.items()} | {(at[:2] + (at[2] + i,), "check") for r in pr.rings for at in [pr.opt["cover", r]] for i in range(RINGS[r].e * RINGS[r].w)}
    uses |= {(at[:2] + (at[2] + i,), "coins") for at in [pr.opt.get("coin cover")] if at for i in range(18)}      # each word of the mix with what it serves
    uses |= {(W[x]["at"], "mask") for x in masks | loose if "at" in W[x] and (W[x].get("link") or x in lift)}      # a draw of the link, the check or a lift that masks a place has a second use
    slots = lambda c, r: None if isinstance(c, tuple) else (np.ones(pf.G(r).V, np.int64) * (1 if c is None else np.asarray(c)) % RINGS[r].mod).reshape(pf.K, -1)      # a public factor by elements, or None if it reads the view
    of = lambda pl: "E" if pl["kind"] == "lift" else pl["ring"]      # the ring of the form
    slice_ = [pl for pl in masked if pl["kind"] == "late" or pl["kind"] == "keep" and not pl["public"]]      # the reply comes as a slice
    keys = lambda pl: [y for t in pl["terms"] for x in t[1:3] if x is not None for y in pr.parts(x) if W[y]["how"] == "lasting"]
    for pl in sorted(inputs, key=lambda pl: pl["rnd"]): from_c |= {pl["name"]} if any(x[0] == "priv" or x in from_c for x in pl["reads"]) else set()
    lasting = {y for y in W if W[y]["how"] == "lasting"}
    sent = lambda t: max([len(t[3])] + [np.size(k) for k in (t[0][2:] if isinstance(t[0], tuple) else [t[0]])])      # the number of values that a term by values gives
    def owner(y):      # the dealer of the wire, the sender of its lists or the owner in the record
        by, how = {pl.get("owner") for pl in pr.places if y in pl.get("new", ())} | {p for p in pr.dealers if y == ("k", p)}, W[y]["how"]
        return W[y]["owner"] if how in ("owned", "chosen", "draft", "col") else ctx.rec(y)["owner"] if how == "carried" else min(by) if how in ("pub", "late") and len(by) == 1 else None
    late, further = [w for w in W.values() if w["how"] == "late"], [cl for cl in pr.claims if cl["more"] or cl["by"] is None]      # a claim that names no party is a further row
    def placed(x):      # a place or a lift of its round gives this wire
        w = W[x]; here = [pl for pl in pr.places if pl["rnd"] == w["rnd"]]
        if w["how"] in ("kept", "late"): return any(x in pl["new"] for pl in here if pl["kind"] == dict(kept="keep", late="late")[w["how"]])
        return any(pl["name"] == w["lift"] if w["how"] == "parity" else x in lift and x[1] == pl["name"] and not pl["public"] for pl in here if pl["kind"] == "lift")
    def repeats(cl, pl):      # the row of the form that this place sends at one slot and lane, with its new wire, at one other slot and lane
        same, (c, x, y, U) = lambda a, b: a == b if isinstance(a, tuple) or isinstance(b, tuple) else np.array_equal(a, b), cl["terms"][-1]
        return (len(cl["terms"]) == len(pl["terms"]) + 1 and all(np.size(k) == 1 for t in cl["terms"] for k in (t[0][2:] if isinstance(t[0], tuple) else [t[0]])) and all(a[1:3] == b[1:3] and same(a[0], b[0]) and len(b[3]) == 1 and np.array_equal(a[3], U) and np.array_equal(b[3], pl["terms"][0][3]) for a, b in zip(cl["terms"], pl["terms"]))
                and same(cl["const"], pl["const"]) and ([x], y) == (pl["new"], None) and not isinstance(c, tuple) and not ((1 + np.asarray(1 if c is None else c)) % RINGS[cl["ring"]].mod).any()
                and all(any(np.array_equal(A, B[None]) for B in pr.U(cl["ring"])) for A in (U, pl["terms"][0][3])))
    def inside(a, b):      # the wire a has the ring and shape of b, and a domain inside that of b
        B, U = pf.base(a["ring"], a["dom"], a["single"]), pf.off(b["ring"], b["dom"], b["single"])
        return (a["ring"], a["single"]) == (b["ring"], b["single"]) and not (B @ U.reshape(len(U), U.shape[1] * U.shape[2])[:, :B.shape[1]].T % RINGS[b["ring"]].mod).any()
    def names(x, t, y):      # the values of the carried wire y that a term of x reads, on some public factor and some value of the other wire in its domain
        r = "E" if x.get("kind") == "lift" else x.get("ring", "F"); R, g, (c, U) = RINGS[r], pf.G(r), t[::3]; n = g.V if U is None else len(U)
        span = lambda z: (lambda B: np.tile(B, pf.K if W[z]["single"] else 1).reshape(len(B), pf.K, R.w) % R.mod)(pf.base(W[z]["ring"], *("equal", False) if W[z]["how"] == "one" else (W[z]["dom"], W[z]["single"])))
        got = np.concatenate([span(y)[:, None] if b is None else R.mul(span(y)[:, None], np.concatenate([span(z) for z in pr.parts(b)])[None]) for a, b in (t[1:3], t[2:0:-1]) if a is not None and y in pr.parts(a)], 1)
        cs = [np.full(n, c[2])] + [c[3] * e for e in I(n)] * (c[0] == "view") if isinstance(c, tuple) else [np.ones(n, np.int64) * (1 if c is None else np.asarray(c))]
        if U is None: maps = [(R.mul(got, (k % R.mod @ g.inn % R.mod).reshape(pf.K, R.w)), pr.U(r, dom="whole" if x.get("kind") == "open" and x["at"][1] == ("zero", True) else "lanes")) for k in cs]
        else: maps = [(got, U * (k % R.mod)[:, None, None] % R.mod) for k in cs]
        return {int(v) for z, A in maps for v in np.flatnonzero((np.einsum("vusw,isw->vui", z, A) % R.mod).any((1, 2)))}
    whole = lambda xs: all(ctx.rec(y)["all"] <= ctx.named(y) for x in xs if x in W for y in pr.parts(x) if W[y]["how"] == "carried")      # each address on these carried wires is named
    own_reads = [x for pl in readers for x in pl["reads"]] + [x for t in pr.ties for _, bits, _, _ in t["numbers"] for x in bits]
    s.need(forms_named=pr.forms | {x for x, taken in (("a", pr.narrow), ("b", kind("late") + late), ("c", under_c)) if taken} <= set(pf["forms"]),
           shape_from_the_record=all(w[k] == ctx.rec(x)[k] for x, w in W.items() if w["how"] in ("carried", "lasting") for k in ("ring", "dom", "single")),
           one_use=len(uses) == len({at for at, _ in uses}) and all(len({y for ql, z, y in mus if ql is pl and z == x}) == 1 for pl, x, _ in mus)
               and all(W[y]["how"] == "col" for w in W.values() for _, y in w.get("row", ())),      # the word of a column serves no wire
           sources_in_Deal=all(w["rnd"] == 1 for x, w in W.items() if w["how"] in ("drawn", "owned", "chosen", "mixed", "col", "draft") or x in lift and x[0] == "rho")
               and all(x in {pl["mask"] for pl in slice_} for x, w in W.items() if w["how"] == "draft" or w.get("unsliced")),      # only a mask whose reply comes as a slice takes none in Deal
           a_place_for_a_later_wire=all(placed(x) for x, w in W.items() if w["how"] in ("kept", "late", "back", "parity")),
           no_slice_before_a_reply=not any(pl["mask"] != pl["new"][0] and pl["mask"] in pr.sliced(1) for pl in slice_),
           masks_of_this_batch=all(W[x]["rnd"] > 0 for x in masks | loose),
           aims_into_domains=all(not (np.einsum("is,vs->iv", A, pf.off(pl["ring"], d, g).reshape(-1, A.shape[0])[:, :A.shape[1]]) % RINGS[pl["ring"]].mod).any() for pl in kind("keep") if pl["panel"] is None for A, d, g in aims(pl["ring"], pl["aim"], pf.shape)),
           code_of_a_wire=all(x in home or (w["at"][:2], w.get("part", 0)) == (("R", ("lift",)) if x in rhos else (w["ring"], ("src", w["dom"], w["single"])), 0) for x, w in W.items() if lies(w)),
           domain_of_a_lift=all((W[x]["ring"], W[x]["dom"], W[x]["single"]) == ("R" if x in lift else "E", "lanes", False) for x in W if x in lift or W[x]["how"] == "parity"),
           factors_in_lanes=all(lanes(t[1]) and lanes(t[2]) for x, t in pr.terms() if t[2] is not None and x.get("kind") != "loose")
               and all(lanes(t[1]) for pl in elements for t in pl["terms"] for c in [slots(t[0], of(pl))] if c is None or (c != c[0, 0]).any()),      # a public wire is a factor too
           two_factors=all(c is not None and (c == c[0, 0]).all() for pl in elements for t in pl["terms"] if t[2] is not None for c in [slots(t[0], of(pl))]),      # a form is a sum of terms x y and w, so a product takes a constant and no public wire
           degree_of_a_form=all(deg(t) + (pf.K - 1) * (c is None or not (c == c[:1]).all()) < pf.M for pl in elements for t in pl["terms"] for c in [slots(t[0], of(pl))])
               and all(2 * pr.degree(("rho", pl["name"])) < pf.M for pl in kind("lift")),      # the square of a lift counts
           domain_of_an_output=all(inside(W[y], W[x]) for x in pr.outs for y in pr.parts(x)),
           slot_of_a_single_wire=all(t[3] is not None and not t[3][:, 1:].any() for _, t in pr.terms() for x in t[1:3] if x is not None and any(W[y]["single"] for y in pr.parts(x))),
           power_of_two=all(not (np.asarray(t[0][2] if isinstance(t[0], tuple) else t[0]) % (1 << N4 - pr.find(t[1][1])["m"])).any() for _, t in pr.terms() if value(t)),
           panels=all(len(set(pl["panel"])) > max([deg(t) for t in pl["terms"]] + [pr.degree(pl.get("mask") or pl["new"][0]) for _ in range(pl["kind"] != "open")]) for pl in kind("keep", "open", "loose") if pl["panel"]),
           senders_of_a_sum=all(len(set(pl["panel"])) > deg(t) for pl in kind("sum") for t in pl["terms"]),
           covered_from_all=all(len(set(pl["panel"] or range(pf.M))) == pf.M for pl in covered),
           loose_from_all=all(len(set(pl["panel"])) == pf.M for pl in kind("loose")),
           one_cover=len(covers) == len(set(covers)),
           kind_of_a_cover=all(pl["at"][0] == pl["ring"] and (pl["at"][1] == ("bundle", pl["aim"]) if pl["kind"] == "keep" else pl["at"][1][0] == "zero") for pl in elements),
           kernel_of_a_cover=not any(pl["at"][1] == ("zero", True) for pl in kind("open", "lift") if pl["panel"] is None and pl["ring"] != "F"),
           drawn_mask=all(W[pl["mask"]]["how"] == "drawn" or pl["mask"] == pl["new"][0] in drafts for pl in masked if pl["kind"] in ("keep", "loose")),
           random_mask=all(W[pl["mask"]]["how"] in ("owned", "draft") and not W[pl["mask"]].get("fn") and W[pl["mask"]]["owner"] == pl["owner"] for pl in masked if pl["kind"] in ("list", "late")) and all("mask" in w for w in late),
           domain_of_the_mask=all(W[w["mask"]][k] == w[k] for w in W.values() if "mask" in w for k in ("ring", "dom", "single"))
               and all(W[pl["mask"]]["ring"] == pl["ring"] for pl in masked) and all(W[y]["ring"] == pl["at"][0] for pl, _, y in mus),
           a_piece_for_each_value=len(pieces) == len(set(pieces)) and all(v >= 0 for _, v in pieces) and all(sent(t) <= len(pl["pos"]) for pl in kind("keep", "loose") if pl["panel"] for t in pl["terms"])
               and all(W[pl["new"][0]]["n"] <= W[under(pl)]["n"] for pl in kind("list", "late")) and all(apart(x) for x in loose),      # a list has a row of values for each word of its new wire
           one_round_for_a_mask=all(len({r for pl in masked if pl["mask"] == x for r in [pl["rnd"]] + [W[y]["rnd"] for y in pl["new"] if y in W and W[y]["how"] in ("pub", "kept", "late")]}) == 1 for x in masks | loose),
           one_wire_for_a_mask=all(len({(pl["kind"], pl["new"][0]) for pl in masked if pl["mask"] == x and pl["kind"] != "loose"}) == 1 for x in masks) and len(bundles) == len(set(bundles))
               and all(gives(pl, pl["new"][0]) for pl in masked if pl["kind"] != "loose") and all(any(ql is pl and z == x for ql, z, _ in mus) for pl in kind("keep") if pl["panel"] is None for x in pl["new"])
               and all(len(set(pl["new"])) == len(pl["new"]) for pl in kind("keep")) and all(len(pl["new"]) == 1 for pl in kind("keep", "list", "late") if pl["panel"] or pl["kind"] != "keep")
               and all(W[pl["new"][0]]["n"] <= W[under(pl)]["n"] for pl in kind("list", "late"))      # each word of a new wire counts as a wire
               and all((w["mask"], x) in {(pl["mask"], pl["new"][0]) for pl in masked if pl["kind"] != "loose"} for x, w in W.items() if "mask" in w and w["mask"] not in loose and x not in [("k", p) for p in pr.dealers]),      # a wire on a mask is the new wire of a place under this mask
           no_reader_of_a_mask=not read(masks - drafts) and not shown(masks - drafts),
           wires_for_loose_places=not masks & loose and not read(loose) and not any(w.get("mask") in loose for w in W.values()),
           whole_masks=all(W[x]["dom"] == "whole" for x in loose),
           readers_of_lasting_wires=all(x.get("kind") == "loose" or sealed and (x.get("kind") in ("keep", "lift") or x.get("more")) for x, t in pr.terms() if holds(t, lasting)) and not shown(lasting),
           no_marked_wire=sealed or not any(ctx.rec(x)["mark"] for x, w in W.items() if w["how"] == "carried"),
           covered_if_sealed=sealed or not covered,
           public_values_only=not any(pl["name"] in views for pl in kind("list", "late")),
           readers_of_a_lift=all(value(t) for _, t in pr.terms() if holds(t, lift)) and not lift & (masks | loose) and not any(k[0] in ("e", "sq") for k in views if isinstance(k, tuple))
               and all(W[x]["how"] == "back" for x in lift if x[0] != "rho"),
           a_drawn_rho=all(W[x]["how"] == "drawn" for x in lift if x[0] == "rho"),
           lifts_under_d=sealed or all(pl["public"] and "d" in pr.forms for pl in kind("lift")),
           open_places_wait=all(pl["rnd"] >= 3 for pl in kind("open") if new(pl)),
           sums_wait=all(pl["rnd"] >= 3 for pl in kind("sum") if new(pl)),
           owner_of_a_wire=all(w["owner"] == owner(x) for x, w in W.items()),
           own_claims=all(W[y]["owner"] == cl["by"] for cl in pr.claims if not any(cl is c for c in further) for t in cl["terms"] for x in t[1:3] if x is not None for y in pr.parts(x)),
           own_numbers=all(W[x]["owner"] == p for t in pr.ties for p, bits, _, _ in t["numbers"] for x in bits),
           owner_in_an_address=all(o["owner"] is None or all(W[y]["owner"] == o["owner"] for y in pr.parts(x)) for x, o in pr.outs.items()),
           link_unread=not read({x for x, w in W.items() if w.get("link")}) and not shown({x for x, w in W.items() if w.get("link")})
               and not any(k in [("coin", 0), ("coin", 1)] + [(x, p) for x in ("e", "k", "tree") for p in pr.dealers] for k in views),
           no_mask_from_link_or_check=not any(W[pl["mask"]].get("link") and not of_link(pl) for pl in masked),
           random_nu="chosen nu" not in pr.opt,
           coins_from_all="coin panel" not in pr.opt,
           a_wire_for_each_coin="one coin" not in pr.opt,
           all_addresses=sealed or whole([x for x in W if x not in pr.narrow and W[x]["how"] == "carried"] + own_reads),
           named_values_if_sealed=not sealed or all(names(pl, t, y) <= ctx.named(y) for pl, t in pr.terms() for x in t[1:3] if x is not None for y in pr.parts(x) if W[y]["how"] == "carried")
               and all(set(pl["pos"]) <= ctx.named(x) for pl in kind("keep") for x in pl["new"] if W[x]["how"] == "carried"),      # the row of a kept place reads its new wire
           addresses_of_outputs_if_sealed=not sealed or whole(pr.outs),
           addresses_of_own_reads_if_sealed=not sealed or whole(own_reads),
           linear_under_a=all(t[2] is None for _, t in pr.terms() if holds(t, pr.narrow)),
           factors_from_the_name=not any(isinstance(t[0], tuple) for _, t in pr.terms() if holds(t, pr.narrow)),
           named_values=all(names(pl, t, y) <= ctx.named(y) for pl, t in pr.terms() if t[2] is None and not isinstance(t[0], tuple) for y in pr.parts(t[1]) & pr.narrow),
           no_output_under_a=not shown(pr.narrow),
           all_send_after_b=all(len(set(pl["panel"] or range(pf.M))) == pf.M for pl in kind("open", "sum") for x in kind("late") + late if pl["rnd"] > x["rnd"]),
           N_in_Deal=not pr.opt.get("late N"),
           c_is_private=not any(k in under_c for k in views),
           readers_under_c=all(pl in inputs and pl["owner"] == under_c[x[1]]["to"] for pl in readers for x in pl["reads"] if x[0] == "priv") and not any(x in from_c for pl in kind("note", "sum") for x in pl["reads"]),
           layout_4=all(W[y]["ring"] == cl["ring"] for cl in further for t in cl["terms"] for x in t[1:3] if x is not None for y in pr.parts(x)),
           equal_slots_in_a_further_row=all(W[y]["dom"] == "equal" for cl in further for t in cl["terms"] for x in t[1:3] if x is not None for y in pr.parts(x)),
           a_sent_form_in_a_further_row=all(any(repeats(cl, pl) for pl in kind("keep") if pl["panel"] and pl["ring"] == cl["ring"]) for cl in further),
           end_beside_layout_4=pf["end"] == "blind" or not further,
           rows_of_the_dither=all(len(xs) <= len(xs + ys) - pf.f for xs, ys in pr.more),
           points_of_the_dither=all(len(set(xs + ys)) == len(xs + ys) for xs, ys in pr.more),
           one_value_for_a_key=all(len(set(keys(pl))) == len(keys(pl)) and all(t[3].any((0, 2)).sum() == 1 for t in pl["terms"]) for pl in kind("keep") if pl["name"] == "tag"))
