"""Programs for large_forms_inputs.py: wires, places, claims, ties and outputs as plain data, the supply of the link and the check, and the tests of Table B
in proofs/seed-engine-large-forms.md. Each party and the coordinator form a program from profile, request and their own record.
"""
from functools import lru_cache

import numpy as np

from _large import blocks
from _large_engine import geo, mm, Q
from _large_forms import BIG, KK, ORDER, P, RINGS, gpow

M, f, K = 7, 2, 2
D = f + K - 1
SUMS = {"F": (Q, 23, 2, 30), "P": (P, 10, 3, 24)}      # modulus, bits of N, sums, bits of a quotient
CODE = {("lanes", False): "wire", ("whole", False): "whole", ("equal", False): "equal", ("lanes", True): "single", ("whole", True): "single whole"}
G = lambda r: geo(r, M, f, K)


@lru_cache(None)
def system(r, kind, p):
    """The word of dealer p as a function of the streams on an information set, and the columns that it lists."""
    g = G(r)
    S, piv, who = g.systematic(kind, g.code(kind, [(mm(g.out, g.inn, g.R.mod), False)]), p)
    return S, piv, who, np.array([c for c in range(len(who)) if who[c] != p and c not in piv], int)


def pick(r, scale=1):
    g = G(r)
    U = np.zeros((g.V, K, g.R.w), np.int64)
    for v in range(g.V):
        U[v, v // g.R.l] = g.R.OUT[:, v % g.R.l] * (scale[v] if np.ndim(scale) else scale)
    return U % g.R.mod


@lru_cache(None)
def off(r, dom, single):
    """The rows of a domain."""
    g = G(r)
    n, w = (1 if single else K), g.R.w
    if dom == "equal":
        U = np.zeros((K * w - 1, K, w), np.int64)
        for i in range(1, K * w):
            U[i - 1, i // w, i % w] = 1
            U[i - 1, 0, 0] -= i % w == 0
        return U % g.R.mod
    U = np.zeros((n * (w - g.R.l) * (dom == "lanes"), K, w), np.int64)
    for i in range(n * (dom == "lanes")):
        U[i * (w - g.R.l):(i + 1) * (w - g.R.l), i] = g.R.off.T
    return U


class Prog:
    """A term is (factor, x, y or None). A factor is None, a vector by position, or ("view", key, a, b) for a + b times a value of the view."""

    def __init__(s):
        s.w, s.places, s.claims, s.ties, s.outs, s.narrow, s.pools, s.opt, s.forms = {}, [], [], [], {}, set(), {}, {}, set()

    def wire(s, name, ring, how, rnd=1, dom="lanes", single=False, owner=None, n=1, turn=(0, 1), **more):
        s.w[name] = dict(ring=ring, how=how, rnd=rnd, dom="whole" if ring != "E" and dom == "lanes" else dom, single=single, owner=owner, n=n, turn=turn, **more)
        if how == "drawn":
            s.w[name]["at"] = s.take(ring, CODE[s.w[name]["dom"], single], n)
        return name

    def take(s, ring, kind, n=1):
        s.pools[ring, kind] = s.pools.get((ring, kind), 0) + n
        return ring, kind, s.pools[ring, kind] - n

    def place(s, kind, name, ring, rnd, **more): s.places.append(dict(kind=kind, name=name, ring=ring, rnd=rnd, **more)); return name
    def drawn(s, name, ring, **a): return s.wire(name, ring, "drawn", **a)
    def owned(s, name, ring, p, **a): return s.wire(name, ring, "owned", owner=p, **a)
    def chosen(s, name, ring, p, fn, reads=(), **a): return s.wire(name, ring, "chosen", owner=p, fn=fn, reads=reads, **a)
    def add(s, name, ring, parts): return s.wire(name, ring, "sum", parts=parts, rnd=max(s.w[x]["rnd"] for _, x in parts))

    def carried(s, name, ctx, narrow=True):
        s.wire(name, ctx.ring(name), "carried", rnd=0, dom=ctx.dom(name), owner=ctx.rec(name)["owner"])
        if narrow:
            s.narrow.add(name); s.forms.add("a")
        return name

    def keep(s, name, ring, rnd, terms, const=0, last=False, panel=None, **a):
        s.wire(name, ring, "kept", rnd, last=last, at=s.take(ring, "gate") if panel is None else s.take(ring, "wire" if ring == "E" else "whole"), **a)
        return s.place("keep", name, ring, rnd, terms=terms, const=const, panel=panel)

    def open(s, name, ring, rnd, terms, const=0, panel=None, to="all", at=None):
        """panel None: by elements. to: "all", or a receiver or None for each value (form (c))."""
        s.forms |= set() if to == "all" else {"c"}
        return s.place("open", name, ring, rnd, terms=terms, const=const, panel=panel, to=to, at=None if panel else at or s.take(ring, "cover"))

    def late(s, name, ring, rnd, p, fn, reads=(), mask=None, form="b", **a):
        s.forms.add(form)
        s.wire(name, ring, "late", rnd, owner=p, mask=mask or s.wire(("mask", name), ring, "draft", owner=p, **a), **a)
        return s.place("late", name, ring, rnd, owner=p, fn=fn, reads=reads)

    def listed(s, name, ring, rnd, p, fn, reads=(), **a):
        s.wire(name, ring, "listed", rnd, owner=p, mask=s.wire(("mask", name), ring, "owned", owner=p, masks=True, **a), **a)
        return s.place("list", name, ring, rnd, owner=p, fn=fn, reads=reads)

    def note(s, name, rnd, p, fn, reads=()): return s.place("note", name, None, rnd, owner=p, fn=fn, reads=reads)
    def choice(s, name, rnd, n, fn): s.forms.add("e"); return s.place("choice", name, None, rnd, n=n, fn=fn)

    def returned(s, name, ring, rnd, fn):
        s.forms.add("e")
        s.wire(name, ring, "returned", rnd, turn=())
        return s.place("returned", name, ring, rnd, fn=fn)

    def claim(s, ring, terms, const=0, by=None): s.claims.append(dict(ring=ring, terms=terms, const=const, by=by))
    def tie(s, ring, numbers, side, const=0): s.ties.append(dict(ring=ring, numbers=numbers, side=side, const=const)); s.forms |= {"f"} if ring == "P" else set()
    def out(s, wire, addresses=(), given=None, owner=None): s.outs[wire] = dict(addresses=dict(addresses), given=given, owner=owner)

    def parts(s, x):
        """The wires under a sum."""
        x = x[0] if isinstance(x, tuple) and x not in s.w else x
        return set().union(*(s.parts(y) for _, y in s.w[x]["parts"])) if s.w[x]["how"] == "sum" else {x}

    def sealed(s): return not s.forms & set("abce") and all(pl["kind"] == "keep" for pl in s.places)      # the toy's sealed programs have kept places only

    def when(s, key): return next((pl["rnd"] for pl in s.places if pl["name"] == key), s.opt.get(("round", key), 0))

    def finish(s, on):
        """The link and the supply of the check. on(rule) is false for a rule that all leave out."""
        V, reads = G("E").V, [1 + on("r1 from 2")]
        for t in s.ties:
            reads += [s.w[x]["rnd"] for _, bits in t["numbers"] for x in bits] + [s.w[x]["rnd"] for side in t["side"].values() for _, x in side]
            reads += [s.when(c[1]) for c in [t["const"]] + [c for side in t["side"].values() for c, _ in side] if isinstance(c, tuple)]
        s.r1, s.dealers = max(reads) if on("r1 formed") else s.opt.get("r1", max(reads)), {}
        for t in s.ties:
            for p, bits in t["numbers"]:
                s.dealers.setdefault(p, dict(rings=[], leaves=0))["leaves"] += V * len(bits)
                s.dealers[p]["rings"] = sorted(set(s.dealers[p]["rings"]) | {t["ring"]})
        for p, d in sorted(s.dealers.items()):
            for r in d["rings"]:
                m, w, t, kb = SUMS[r]
                s.owned(("nu", p, r), r, p, n=-(-t // K), link=True)
                fn = lambda env, p=p, r=r, w=w, t=t: np.resize(np.r_[(env[("nu", p, r)].ravel()[:t, None] >> np.arange(w) & 1).ravel(), np.zeros(-t * w % V, np.int64)], (-(-t * w // V), V))
                if s.opt.get("late N"):
                    s.late(("N", p, r), "E", s.r1 + 1, p, fn, [("nu", p, r)], n=-(-t * w // V), link=True)
                else:
                    s.chosen(("N", p, r), "E", p, fn, [("nu", p, r)], n=-(-t * w // V), link=True)
                s.wire(("k", p, r), "E", "listed", s.r1 + 2, owner=p, n=-(-t * kb // V), mask=s.owned(("mask", "k", p, r), "E", p, n=-(-t * kb // V), link=True), link=True)
                d["leaves"] += t * (w + kb)
            d["depth"] = (d["leaves"] - 1).bit_length()
            s.owned(("tree", p), "E", p, dom="whole", n=18 * -(-(d["depth"] * (d["depth"] + 1) // 2) // K), link=True)
        for i in range(2 * bool(s.ties)):
            s.drawn(("coin", i), "E", dom="whole", single=True, n=9, link=True)
        s.r0 = max([2] + [pl["rnd"] for pl in s.places] + [s.r1 + 4] * bool(s.ties))
        s.rings, s.levels = [r for r in "EFP" if any(w["ring"] == r for w in s.w.values())], {}
        for r in s.rings:
            R = RINGS[r]
            n = 3 + sum(y is not None for x in s.places + s.claims if x["ring"] == r and x.get("to", "all") == "all" for _, _, y in x.get("terms", ())) + (r == "E") * sum(d["depth"] for d in s.dealers.values())
            s.levels[r] = b = blocks(n)
            for name, dom, single, n in (("x0", "whole", False, R.e * R.w), ("y0", "whole", False, R.e * R.w), ("masks", "whole", False, R.e * sum(-(-(2 * x - 2) // K) for x in b)),
                                         ("beta", "equal", False, R.e * R.w), ("mu", "whole", True, R.e), ("by", "whole", False, R.e)):
                s.drawn((name, r), r, dom=dom, single=single, n=n, link=True)
            s.opt["cover", r] = s.take(r, "cover whole", R.e * R.w)
        s.deals = [(("pool", r, kind), r, kind, p, RINGS[r].w * -(-n // ((M - f) * RINGS[r].w))) for (r, kind), n in s.pools.items() for p in range(M)]
        s.deals += [(x, w["ring"], "whole" if w["how"] == "chosen" else CODE[w["dom"], w["single"]], w["owner"], w["n"]) for x, w in s.w.items() if w["how"] in ("owned", "chosen", "draft")]
        s.phases = ["deal"] + list(range(2, s.r0 + 1)) + ["notes"] + [("level", i) for i in range(max(len(b) for b in s.levels.values()))] + ["echo", "form", "blind", "last"]
        return s

    def sliced(s, rnd): return [x for x, w in s.w.items() if w["how"] in ("drawn", "owned", "chosen", "kept", "late", "returned") and w["rnd"] == rnd]

    def terms(s):
        """All terms of places, claims and sides of ties, with what holds them."""
        for x in s.places + s.claims:
            for t in x.get("terms", ()):
                yield x, t
        for t in s.ties:
            for b, side in t["side"].items():
                for c, x in side:
                    yield dict(tie=b), (c, x, None)


def table_b(s, pr, ctx):
    """The tests of Table B, by the party s. ctx gives the record: forms of the profile, and the named and given positions of each carried wire."""
    how, kind = lambda x: {pr.w[y]["how"] for y in pr.parts(x)}, lambda *k: [pl for pl in pr.places if pl["kind"] in k]
    holds = lambda t, ws: any(pr.parts(x) & ws for x in t[1:] if x is not None)
    views = [c[1] for _, (c, _, _) in pr.terms() if isinstance(c, tuple)] + [x["const"][1] for x in pr.places + pr.claims + pr.ties if isinstance(x.get("const"), tuple)]
    inputs = [pl for pl in kind("late", "list") if not pr.w[pl["name"]].get("link")] + [dict(w, name=x, rnd=1) for x, w in pr.w.items() if w["how"] == "chosen" and not w.get("link")]
    views += [x[1] for pl in inputs for x in pl["reads"] if x[0] == "view"]
    under_c = {pl["name"]: pl for pl in kind("open") if pl["to"] != "all"}
    back = {x for x, w in pr.w.items() if w["how"] == "returned"}
    last = {x for x, w in pr.w.items() if w.get("last")}
    met = lambda c, ring, by: set(range(G(ring).V)) if c is None or isinstance(c, tuple) else set(np.flatnonzero(np.asarray(c) % RINGS[ring].mod).tolist())
    shown = lambda cl: [t for t in cl["terms"] if not all(z is None or pr.parts(z) <= back for z in t[1:])]

    def multiple(ts, pl):
        """The terms ts are the form of the place pl times one public factor for each value."""
        m, V = RINGS[pl["ring"]].mod, G(pl["ring"]).V
        if [t[1:] for t in ts] != [t[1:] for t in pl["terms"]] or any(isinstance(t[0], tuple) for t in pl["terms"]) or len({t[0][1] for t in ts if isinstance(t[0], tuple)}) > 1:
            return False
        vec = lambda c, i: np.zeros(V, object) + (c[2 + i] if isinstance(c, tuple) else 0 if i else 1 if c is None else np.asarray(c, object))
        a = [vec(t[0], 0) for t in pl["terms"]]
        return all(not ((vec(u[0], i) * y - vec(v[0], i) * x) % m).any() and not (vec(u[0], i) * (x % m == 0) % m).any() for i in (0, 1) for u, x in zip(ts, a) for v, y in zip(ts, a))
    masks = [w["mask"] for w in pr.w.values() if "mask" in w]
    link, covers = {x for x, w in pr.w.items() if w.get("link")}, [pl.get("at") or pr.w[pl["name"]]["at"] for pl in kind("keep", "open") if pl["panel"] is None]
    s.need(forms_named=pr.forms <= ctx.forms,
           no_note=not kind("note"),
           open_from_3=all(pl["rnd"] >= 3 for pl in kind("open")),
           open_from_all=all(pl["panel"] is None or len(set(pl["panel"])) == M for pl in kind("open")),
           no_marked_wire=pr.sealed() or not any(ctx.rec(x)["mark"] for x, w in pr.w.items() if w["how"] == "carried"),
           no_lasting=pr.sealed() or not any("lasting" in how(x) for _, t in pr.terms() for x in t[1:] if x is not None),
           panels=all(len(set(pl["panel"])) > D for pl in kind("keep", "open") if pl["panel"]),
           panels_of_products=all(len(set(pl["panel"])) > 2 * D for pl in kind("keep", "open") if pl["panel"] and any(y is not None for _, _, y in pl["terms"])),
           notes_unread=not any(isinstance(k, tuple) and k[0] == "late note" for k in views),
           link_unread=not any(holds(t, link) for _, t in pr.terms()) and not any(pr.parts(x) & link for x in pr.outs) and not any(x in link for pl in inputs for x in pl["reads"]),
           public_values_only=not any(pl["name"] in views for pl in kind("list", "late", "keep", "returned")),
           own_claims=all(cl["by"] == "e" or all(pr.w[y]["owner"] == cl["by"] for t in cl["terms"] for x in t[1:] if x is not None for y in pr.parts(x)) for cl in pr.claims)
           and all(pr.w[x]["owner"] == p for t in pr.ties for p, bits in t["numbers"] for x in bits),
           owner_in_an_address=all(o["owner"] is None or all(pr.w[y]["owner"] == o["owner"] for y in pr.parts(x)) for x, o in pr.outs.items()),
           one_cover=len(covers) == len(set(covers)),
           random_mask=all(pr.w[x]["how"] in ("owned", "draft") for x in masks),
           linear=all(t[2] is None for _, t in pr.terms() if holds(t, pr.narrow)),
           shape_by_elements=all(pr.w[y]["ring"] != "E" or pr.w[y]["dom"] == "lanes" for x, t in pr.terms() if x.get("panel", 0) is None for y in pr.parts(t[1]) & pr.narrow),
           factors_from_the_name=not any(isinstance(t[0], tuple) for _, t in pr.terms() if holds(t, pr.narrow)),
           named_values=all(met(t[0], pr.w[y]["ring"], x) <= ctx.named(y) for x, t in pr.terms() if t[2] is None and not isinstance(t[0], tuple) for y in pr.parts(t[1]) & pr.narrow),
           no_input_reads=not any(x in pr.narrow for pl in inputs for x in pl["reads"]) and not any(x in pr.narrow for t in pr.ties for _, bits in t["numbers"] for x in bits),
           no_output_holds=not any(pr.parts(x) & pr.narrow for x in pr.outs),
           all_addresses=all(ctx.rec(x)["all"] <= ctx.named(x) for x, w in pr.w.items() if w["how"] == "carried" and x not in pr.narrow),
           one_mask=len(masks) == len(set(masks)) and all(pr.w[w["mask"]]["owner"] == w["owner"] for w in pr.w.values() if "mask" in w),
           domain_of_a_mask=all(pr.w[w["mask"]][k] == w[k] for w in pr.w.values() if "mask" in w for k in ("ring", "dom", "single", "n")),
           no_mask_read=not any(x in masks for pl in inputs for x in pl["reads"]) and not any(holds(t, set(masks)) for _, t in pr.terms()) and not any(pr.parts(x) & set(masks) for x in pr.outs) and not any(x in masks for t in pr.ties for _, bits in t["numbers"] for x in bits),
           sources_of_a_late_input=all(x[0] in ("view", "priv") or pr.w[x]["how"] in ("owned", "draft") and pr.w[x]["owner"] == pl["owner"] for pl in inputs if pl.get("kind") == "late" for x in pl["reads"]),
           choice_from_3=all(pl["rnd"] >= 3 for pl in kind("choice")),
           c_is_private=not any(k in under_c for k in views),
           late_inputs_read_c=all(pl.get("kind") == "late" and pl["owner"] in under_c[x[1]]["to"] and pl["rnd"] > under_c[x[1]]["rnd"] for pl in inputs for x in pl["reads"] if x[0] == "priv"),
           returned_from_3=all(pr.w[x]["rnd"] >= 3 for x in back),
           readers_of_returned=all(x.get("by") == "e" or x.get("name") in last for x, t in pr.terms() if holds(t, back)) and not any(pr.parts(x) & back for x in pr.outs),
           shape_of_a_claim=all(not shown(cl) or any(multiple(shown(cl), pl) for pl in under_c.values()) for cl in pr.claims if cl["by"] == "e"),
           last_unread=not any(holds(t, last) for _, t in pr.terms()),
           link_in_Deal=not pr.opt.get("late N"),
           coins_from_all="coin panel" not in pr.opt)
