"""Tables B and C of proofs/seed-engine-dealt.md on residues: one target of a batch, and one signer after the message."""
from functools import reduce
from itertools import combinations
from math import isqrt

from _dealt_inputs_keys import Holder, forms, lists, name_of, the_set
from _dealt_inputs_plan import Plan
from _dealt_inputs_values import P, V, coins, weight
from _inputs_kit import Refused, step, xor

ZERO = bytes(32)


def pairs(n, *label):
    k = isqrt(n) + 1
    a, b = coins(k, label, 0), coins(k, label, 1)
    return [x * y % P for x in a for y in b][:n]


def spread(X, b, m): return [sum(X[i * (len(X) // b) + k] * weight(m, i, tuple(range(b))) for i in range(b)) for k in range(len(X) // b)]


class Target(Holder):
    def restart(s):
        super().restart()
        s.live = {}
        s.batch, s.items, s.atts = (None, {}, {}) if s.keeps("restart drops") else (None, getattr(s, "items", {}), getattr(s, "atts", {}))
        for i, u in s.atts.values():
            i["state"], u["stage"] = "bound", 0

    def rules(s, kid): return s.keys[kid]["pr"] if kid in s.keys else next((p for p in s.profiles if name_of(p) == kid), None)

    @step("kid", "setup")
    def salt(s, kid, setup):
        pr, got = s.rules(kid), s.setups.get(setup) or s.runs.get(setup)
        if not pr or not got:
            raise Refused("not held")
        s.need(admitted=(kid, setup) in s.admitted, setup_of_key=lists(got, pr) and got.get("f", pr["f"]) == pr["f"],
               g_at_salt=got.get("g", 2) == pr["g"] or got.get("g", 2) == 2 and pr["two"])
        return s.draw("batch", kid, setup)

    @step("kid", "setup", "g", "preps", "outs", "prog", "carried", "salts")
    def request(s, kid, setup, g, preps, outs, prog, carried, salts):
        req, pr, got = dict(g=g, preps=preps, outs=outs, prog=prog, carried=carried), s.rules(kid), s.setups.get(setup) or s.runs.get(setup)
        if not pr or not got:
            raise Refused("not held")
        members = got.get("holders") or got["members"]
        me, N, f, M, all_ = members.index(s.pk), len(pr["holders"]), pr["f"], len(preps), sorted(preps + outs)
        pair = got["pair"] if "g" in got else got["keys"]
        groups = got["keys"] if "g" in got and g > 2 else {tuple(sorted((me, l))): k for l, k in pair.items()} if g == 2 else {}
        held = lambda c: s.items.get(tuple(c[:2]))
        s.need(distinct=len(set(all_)) == len(all_), enough=M >= 2 * f + 1, holders_only=all(0 <= p < N for p in all_),
               no_outsider=not outs or pr["outsiders"], g_admitted=g == pr["g"] or g == 2 and pr["two"], g_bound=g <= M - f,
               group_keys=g == 2 or all(G in groups for G in combinations(range(N), g) if me in G), run_at_two=g > 2 or "g" not in got or got["g"] == 2,
               program=prog["kind"] == ("item" if kid in s.keys else "key") and prog.get("n", 0) <= 2, all_prepare=kid in s.keys or M == N,
               carried_twice=len({tuple(c[:2]) for c in carried}) == len(carried), carried_held=all(held(c) for c in carried),
               carried_here=all((i["kid"], i["setup"], i["preps"]) == (kid, setup, tuple(preps)) for i in map(held, carried) if i),
               last_digest=all(i["g"] == c[2] for c, i in zip(carried, map(held, carried)) if i),
               address=all(c[1][1] == "x" for c in carried), unspent=all(i["state"] != "spent" for i in map(held, carried) if i), unlocked=all(i["state"] != "locked" for i in map(held, carried) if i))
        if me not in all_:
            raise Refused("no role")
        s.spend(salts, all_.index(me), ("batch", kid, setup), "own salt", "salt spent")
        rid = name_of("batch", kid, setup, g if forms(s.net, "g in rid") else 0, preps, outs, prog, carried, salts)
        pl = Plan(s.net, pr, req)
        b = s.batch = s.live[rid] = dict(rid=rid, kid=kid, setup=setup, pl=pl, me=me, pair=pair, groups=groups, r=1, g=[rid], view={}, W={}, mine={}, priv={}, own=s.fresh(), seeds={}, said={}, took=None)
        b["carried"] = [held(c) or dict(point=V()) for c in carried]
        if s.keeps("join closes"):
            s.atts = {k: u for k, u in s.atts.items() if not any(u[0] is i for i in b["carried"])}
        for k, i in enumerate(b["carried"]):
            s.put(i, state="locked", lock=rid)
            b["W"]["car.%d" % k] = i["point"]
        b["W"].update(s.keys[kid]["points"] if kid in s.keys else {})
        lists, seeds = {}, {}
        for ring in pl.rings if me in pl.preps else ():
            for t, drawn in pl.deals(me, ring):
                lists[ring, t] = pl.wedge(me, t, drawn).listed(s.stream(b, me, ring, t))
        for name, ring, p, parts in pl.sources():
            if p == me:
                w = pl.wedge(me, 0, False)
                b["mine"][name] = sum((w.own(0, w.polys[c], s.stream(b, me, ring, t)) for _, t, c, _ in parts), V())
                for v in pl.targets:
                    if pl.reads(v, (name, ring, p, parts)):
                        b["said"].setdefault(v, {})[name] = w.cut(v, w.polys[parts[0][2]], [x.n for x in lists[ring, parts[0][1]]])
        if pl.uses_set and pl.maker == me:
            b["seeds"]["set"] = s.fresh() if s.keeps("fresh seed") else s.__dict__.setdefault("old_seed", s.fresh())
            for v in pl.targets:
                if v != me and v not in the_set(pr):
                    seeds[v] = s.net.cover(s.seed_pad(b, me, v), b["seeds"]["set"])
                    b["said"].setdefault(v, {})["seed"] = seeds[v]
        return s.net.out(dict(s.message(b), lists=lists, seeds=seeds, mac=s.macs(b, "join", rid)))

    def put(s, i, **new):
        """A new state of an item. Spent and dropped are final, by (I1) of proofs/cores.md."""
        if i.get("state") not in ("spent", "dropped") or not s.keeps("final"):
            i.update(new)

    def stream(s, b, p, ring, t):
        use = lambda rule, x: x if forms(s.net, rule) else 0
        label = "deal", b["setup"], use("rid in deal", b["rid"]), use("dealer in deal", p), use("ring in deal", ring), use("number in deal", t)
        return lambda B: s.net.value(k, *label) if (k := b["groups"].get(tuple(sorted(B + (p,))))) else V()

    def seed_pad(s, b, p, v): return s.net.F(b["pair"][p + v - b["me"]], "seed", b["setup"], b["rid"] if forms(s.net, "rid in seed pad") else 0, the_set(b["pl"].pr), p, v)
    def mac(s, b, j, v, *label): return s.net.F(b["pair"].get(j + v - b["me"], ZERO), b["setup"], (j, v) if forms(s.net, "ends in macs") else 0, label)
    def macs(s, b, *label, words=lambda v: ()): return {v: s.mac(b, b["me"], v, *label, words(v)) for v in b["pl"].targets if v != b["me"]}
    def holds(s, b, got, who, *label, words=lambda j: ()): return got == reduce(xor, (s.mac(b, j, b["me"], *label, words(j)) for j in who if j != b["me"]), ZERO)
    def label(s, use, i, g): return use, i if forms(s.net, "i in labels") else 0, g if forms(s.net, "digest in " + use) else 0

    def words(s, b, j, v, took):
        said = {k: x for k, x in took.items() if (forms(s.net, "words on slices") if k != "seed" else forms(s.net, "words on padded seeds"))}
        both = b["pl"].uses_set and not {j, v} & set(the_set(b["pl"].pr)) and forms(s.net, "words on seeds")
        return said, b["seeds"].get("set") if both else None

    def wire(s, b, name):
        pl = b["pl"]
        if name in b["W"]:
            return b["W"][name]
        if name in pl.lin:
            terms, const = pl.lin[name](b["view"])
            return sum((s.wire(b, x) * a for a, x in terms), V(const))
        kind, *i = name.split(".")
        if kind == "b":
            return b["W"].get(pl.number(int(i[0]), int(i[1]), b["view"]["skip." + i[0]]), V())
        U = the_set(pl.pr)
        return V() if b["me"] in U else s.of_set(b, i[0]) * weight(b["me"] + 1, 0, (0,) + tuple(u + 1 for u in U))

    def of_set(s, b, i): return s.net.value(b["seeds"]["set"], "set", b["rid"] if forms(s.net, "rid in set") else 0, int(i))
    def known(s, b, name): return b["mine"].get(b["pl"].number(b["me"], int(name.split(".")[2]), b["skip"]) if name[0] == "b" else name, V())

    def message(s, b):
        """The lists and padded terms of the places of round r."""
        pl, me, r, pub, sums = b["pl"], b["me"], b["r"], {}, {}
        for x in pl.places.get(r, ()) if r <= pl.last else ():
            name, who = x["name"], x["who"]
            if x["kind"] == "input" and who == me:
                pub[name] = (b["mine"]["u.%d" % me] if name[0] == "i" else s.net.value(b["own"], "piece")) - b["mine"][x["mask"]]
            elif x["kind"] == "note" and who == me and x["form"]:
                pub[name] = s.known(b, x["form"][1]) - b["mine"][x["form"][2]]
            elif x["kind"] == "note" and who == me:
                pub[name] = b["skip"] = tuple(k for k, u in enumerate(pl.units[me]) if b["mine"][u].n % 8 == 7)
                if len(b["skip"]) > pl.pr["spares"]:
                    raise Refused("no spare")
            elif x["kind"] not in ("input", "note") and me in who:
                L = weight(0, me + 1, tuple(j + 1 for j in who))
                if x["kind"] == "sum":
                    how, i, sign = x["form"]
                    t = (s.known(b, "b.%d.%d" % (me, i)) if me in pl.dealers else s.of_set(b, i) if pl.uses_set and me == pl.maker else V()) * sign
                    t = t + s.net.value(b["own"], "entry", i) if how == "entry" else t - s.wire(b, x["mask"]) * L
                else:
                    t = (s.form(b, x["form"]) - (s.wire(b, x["mask"]) if x["mask"] else 0)) * L
                sums[name] = t + s.pads(b["pair"], me, who, "pad", b["setup"], r, b["g"][-1] if forms(s.net, "digest in pads") else b["rid"], name)
        if r == 2 and forms(s.net, "fresh note"):
            pub["fresh.%d" % me] = b.get("early") or s.fresh()
        if r == 1 and not s.keeps("note shown late"):
            pub["early.%d" % me] = b["early"] = s.fresh()
        b.setdefault("sent", {})[r] = {k: x.n if isinstance(x, V) else x for k, x in pub.items() if k[0:5] != "early"}
        return dict(pub=pub, sums=sums)

    def form(s, b, form):
        prods, terms = form(b["view"])
        return sum((s.wire(b, x) * s.wire(b, y) * a for a, x, y in prods), V()) + sum((s.wire(b, x) * a for a, x in terms), V())

    def pads(s, pair, me, who, *label): return sum((s.net.value(pair.get(l, ZERO), *label) * (1 if me < l else -1) for l in who if l != me), V())

    def slices(s, b, slices, seed):
        pl, me = b["pl"], b["me"]
        b["took"] = {}
        for src in pl.sources():
            name, ring, p, parts = src
            x = V(-slices.get(name, 0))
            for d, t, c, a in parts:
                w = pl.wedge(d, t, p is None)
                x = x + (w.own(me + 1, w.polys[c], s.stream(b, d, ring, t)) if d == me else w.draft(me, w.polys[c], s.stream(b, d, ring, t))) * a
            b["W"][name] = x
            if p is not None and name in slices:
                b["took"].setdefault(p, {})[name] = slices[name]
        if seed is not None:
            b["seeds"]["set"] = xor(seed, s.seed_pad(b, pl.maker, me))
            b["took"].setdefault(pl.maker, {})["seed"] = seed

    def close(s):
        """A stop: the batch has failed, and its carried items are dropped."""
        if s.batch and s.keeps("a stop drops items"):
            s.items = {k: i for k, i in s.items.items() if not any(i is c for c in s.batch["carried"])}
            for c in s.batch["carried"]:
                s.put(c, state="dropped")
        elif s.batch:
            for c in s.batch["carried"]:
                s.put(c, state="free")
        s.end()

    def end(s):
        s.live.pop(s.batch and s.batch["rid"], None)
        s.batch = None

    def at(s, rid):
        """Batches run side by side, and a message names its batch."""
        s.batch = s.live.get(rid)
        if not s.batch:
            raise Refused("no batch")
        return s.batch

    def must(s, **tests):
        try:
            s.need(**tests)
        except Refused:
            s.close()
            raise

    @step("rid", "slices", "seed")
    def more_slices(s, rid, slices, seed):
        s.at(rid)
        s.must(slices_once=False)
        took = s.batch["took"]
        s.slices(s.batch, slices, seed)
        s.batch["took"] = took
        return True

    @step("rid")
    def timeout(s, rid):
        s.at(rid)
        s.close()

    @step("rid", "name", "value")
    def private(s, rid, name, value):
        b = s.at(rid)
        s.must(private_once=name not in b["priv"])
        b["priv"][name] = value
        return True
