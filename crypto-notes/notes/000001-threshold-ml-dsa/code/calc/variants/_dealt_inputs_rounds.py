"""The replies of a batch from round 1 to the last lists, and the steps after the message."""
import functools
from math import prod

from _dealt_inputs_batch import Target, pairs, spread
from _dealt_inputs_keys import forms, name_of, the_set
from _dealt_inputs_values import P, V, at, coins, fits, weight
from _inputs_kit import H, Refused, rising, step


def public(pl, r):
    """The names in the public reply to round r."""
    names = {x["name"] for x in pl.places.get(r, ()) if x["kind"] != "loose"}
    names |= {"fresh.%d" % j for j in pl.targets} if r == 2 and forms(pl.net, "fresh note") else set()
    names |= {"y"} if r == 4 and forms(pl.net, "test of form") else set()
    names |= {"lv.%d" % m for m in range(1, 2 * pl.counts[r - pl.r0 - 1] - 1)} if pl.r0 < r <= pl.last else set()
    return names


def challenge(g, a, m): return coins(1, "challenge", g, a, m)[0] or 1


def turn(stage, rule):
    """A step of an attempt, once and in order. A refusal closes the attempt."""
    def mark(f):
        @functools.wraps(f)
        def run(s, rid, a, **msg):
            if (rid, a) not in s.atts:
                raise Refused("no attempt")
            i, u = s.atts[rid, a]
            try:
                s.need(**{rule: u["stage"] == stage})
                u["stage"] = stage + 1
                return f(s, i, u, **msg)
            except Refused:
                del s.atts[rid, a]
                raise
        return run
    return mark


class Signer(Target):
    @step("rid", "r", "pub", "mac", "slices?", "seed?", "points?")
    def reply(s, rid, r, pub, mac, slices=None, seed=None, points=None):
        b = s.at(rid)
        pl, me = b["pl"], b["me"]
        s.must(one_reply=r == b["r"])
        del b["g"][r:]
        if r > pl.last:
            return s.echo(b, mac) if r == pl.last + 1 else s.last(b, mac, points)
        want = public(pl, r)
        s.must(reply_names={k for k in pub if k[:5] != "fresh"} == {k for k in want if k[:5] != "fresh"}, fresh_count={k for k in pub if k[:5] == "fresh"} == {k for k in want if k[:5] == "fresh"},
               reply_range=all(0 <= x < P for x in pub.values() if isinstance(x, int)), own_lists=all(pub.get(k) == x for k, x in b["sent"][r].items()))
        if r == 1:
            sets = pl.uses_set and me != pl.maker and me not in the_set(pl.pr)
            s.must(join=s.holds(b, mac, pl.targets, "join", rid, ), slice_count=set(slices) == {x[0] for x in pl.sources() if pl.reads(me, x)} and (seed is not None) == sets,
                   skip_note=all(rising(x) and len(x) <= pl.pr["spares"] and all(0 <= u < len(pl.units[int(k[5:])]) for u in x) for k, x in pub.items() if k[:4] == "skip"),
                   slices_once=b["took"] is None)
            s.slices(b, slices, seed)
        if r == 3:
            s.must(first_echo=s.holds(b, mac, pl.targets, *s.label("echo", 1, b["g"][2]), words=lambda j: s.words(b, j, me, b["took"].get(j, {}))))
        if r == 4 and "y" in want:
            s.shown(b, 1, pub["y"], mac, pl.tested, b["g"][3], "form", b.get("y"))
        b["view"].update({k: pub.get(k, 0) for k in want})
        for x in pl.places.get(r, ()):
            if x["kind"] in ("input", "kept"):
                b["W"][x["name"]] = s.wire(b, x["mask"]) + b["view"][x["name"]]
        s.must(public_test=pl.test(b["view"]))
        b["g"].append(H("chain", r, b["g"][-1], pub))
        if r >= pl.r0:
            s.fold(b, r)
        b["r"] = r = r + 1
        m = dict(s.message(b), mac={})
        if r == 3:
            m["mac"] = s.macs(b, *s.label("echo", 1, b["g"][2]), words=lambda v: s.words(b, me, v, b["said"].get(v, {})))
        if r == 4 and forms(s.net, "test of form") and me in pl.tested:
            b["y"] = m["points"] = s.form_points(b)
            m["mac"] = s.macs(b, *s.label("list", 1, b["g"][3]), words=lambda v: [x.n for x in b["y"]])
        if pl.r0 < r <= pl.last and me in (who := pl.panel(r, 2 * pl.f + 1 if forms(s.net, "panel of a level") else 2 * pl.f)):
            L, n = weight(0, me + 1, tuple(j + 1 for j in who)), pl.counts[r - pl.r0 - 1]
            for k in range(1, 2 * n - 1):
                G = sum((x * y for x, y in zip(spread(b["X"], n, k), spread(b["Y"], n, k))), V())
                m["sums"]["lv.%d" % k] = (G - b["W"]["lm.%d.%d" % (r - pl.r0 - 1, k)]) * L + s.pads(b["pair"], me, who, "pad", b["setup"], r, b["g"][-1], k)
        if r == pl.last + 1 and me in pl.preps:
            m["mac"] = s.macs(b, *s.label("echo", 2, b["g"][-1]))
        return s.net.out(m)

    def form_points(s, b):
        pl, out = b["pl"], []
        for ring in pl.rings:
            kind = lambda n, p: "owned" if p is not None else "last masks" if n in ("x0", "y0") else "drawn"
            xs = [n for n, q, p, _ in pl.sources() if q == ring and n[:2] != "by" and forms(s.net, "%s in the form" % kind(n, p)) and (ring == "q" or forms(s.net, "second ring in the form"))]
            om = pairs(len(xs), "form", b["g"][2 if forms(s.net, "coins of round two") else 1], ring)
            out.append(sum((b["W"][n] * o for n, o in zip(xs, om)), b["W"]["by." + ring] * int(forms(s.net, "blind of the form"))))
        return out

    def shown(s, b, i, shown, mac, who, g, use, own):
        me, f = b["me"], b["pl"].f
        by = list(who) if s.keeps(use + " senders") else list(shown)      # the sum of MACs is that of all other parties of the step
        n = len(b["pl"].rings) if i == 1 else 3 if b["pl"].counts else 1
        s.must(**{use + "_count": list(shown) == list(who), "list_length": all(len(x) == n for x in shown.values()), use + "_own": own is None or shown.get(me) == [x.n for x in own],
                  use + "_macs": lambda: s.holds(b, mac, by, *s.label("list", i, g), words=shown.get),
                  use + "_degree": lambda: all(fits({j: x[k] for j, x in shown.items() if len(x) > k}, f * (1 if b["pl"].counts or i == 1 else 2)) for k in range(n))})

    def fold(s, b, r):
        pl, v = b["pl"], b["view"]
        if r == pl.r0:
            join, Z = {}, V()
            for (_, form, mask, name), o in zip(pl.rows, pairs(len(pl.rows), "rows", b["g"][-1])):
                prods, terms = form(v)
                for a, x, y in prods:
                    join[y] = join.get(y, V()) + s.wire(b, x) * (a * o)
                Z = Z - (sum((s.wire(b, x) * a for a, x in terms), V()) - (s.wire(b, mask) if mask else 0) - v[name]) * o
            X = list(join.values()) + [b["W"]["x0"] * int(forms(s.net, "x0")), V()]
            Y = [s.wire(b, y) for y in join] + [V(), b["W"]["y0"] * int(forms(s.net, "y0"))]
            fill = [V()] * (prod(pl.counts) - len(X))
            b["X"], b["Y"], b["Z"] = X + fill, Y + fill, Z
            return
        lv = r - pl.r0 - 1
        n, z = pl.counts[lv], getattr(s.net, "zeta", {}).get(lv, coins(1, "zeta", b["g"][-1])[0])
        s.must(no_node=z > 14)
        G = [b["W"]["lm.%d.%d" % (lv, k)] + v["lv.%d" % k] for k in range(1, 2 * n - 1)]
        G = [b["Z"] - sum(G[:n - 1], V())] + G
        b["X"], b["Y"], b["Z"] = spread(b["X"], n, z), spread(b["Y"], n, z), sum((x * weight(z, k, tuple(range(2 * n - 1))) for k, x in enumerate(G)), V())

    def echo(s, b, mac):
        pl = b["pl"]
        s.must(second_echo=s.holds(b, mac, pl.preps, *s.label("echo", 2, b["g"][-1])))
        b["r"] = pl.last + 2
        b["g"].append(b["g"][-1])
        if b["me"] not in pl.preps:
            b["last"] = None
            return dict(pub={}, sums={}, mac={})
        b["last"] = [b["X"][0], b["Y"][0], b["Z"]] if pl.counts else [sum((x * y for x, y in zip(b["X"], b["Y"])), V()) - b["Z"]]
        return s.net.out(dict(pub={}, sums={}, points=b["last"], mac=s.macs(b, *s.label("list", 2, b["g"][-1]), words=lambda v: [x.n for x in b["last"]])))

    def last(s, b, mac, points):
        pl, me, g = b["pl"], b["me"], b["g"][-1]
        s.shown(b, 2, points, mac, pl.preps, g, "last", b["last"])
        val = [at(0, {j: x[k] for j, x in list(points.items())[:pl.f * (1 if pl.counts else 2) + 1]}) % P for k in range(min(map(len, points.values())))]
        s.must(private_held=all(x["name"] in b["priv"] for r in pl.places for x in pl.places[r] if x["to"] == me), product=(val[0] * val[1] - val[2]) % P == 0 if pl.counts else val[0] == 0)
        return s.keep(b, g)

    def keep(s, b, g):
        pl, me = b["pl"], b["me"]
        if pl.prog["kind"] == "key":
            kid = name_of("key", g)
            names = ["s1", "s2", "s3"] + ["%s%d" % (k, v) for k in ("K", "sig") for v in pl.preps]
            s.file(s.keys, kid, dict(pr=pl.pr, public=(b["view"]["rho"], b["view"]["t"]), points={k: s.wire(b, k) for k in names}, tag=b["mine"]["K%d" % me], origin="own"))
            s.end()
            return kid
        new = {k: dict(point=s.wire(b, x), kid=b["kid"], setup=b["setup"], preps=pl.preps, g=g) for k, x in pl.out.items()}
        s.items.update({(b["rid"], k): i for k, i in new.items()})
        tries = list(enumerate([new[k, "x"] for k in range(pl.prog["n"])] + b["carried"]))
        for a, i in tries:
            tags = pl.prog.get("tags") and dict(z={v: b["W"][x["mask"]] for x in sum(pl.places.values(), []) for v in pl.preps if x["name"] == "tag.%d.%d" % (v, a)}, tag=b["priv"].get("tag.%d.%d" % (me, a), 0))
            if me in pl.preps:
                s.atts[b["rid"], a] = i, dict(name=(b["rid"], a), g=g, kid=b["kid"], pair=b["pair"], setup=b["setup"], S=pl.preps, me=me, tags=tags, stage=0)
        for i in list(new.values()) + [i for i in b["carried"] if (i["state"], i.get("lock")) == ("locked", b["rid"]) or not s.keeps("still locked")]:
            s.put(i, state="bound", to=(b["rid"], max((a for a, x in tries if x is i), default=None)))
        s.end()
        return g

    def layer(s, u): return {l: s.net.F(k, "layer", u["kid"], u["setup"]) for l, k in u["pair"].items()}
    def tag(s, u, j, v, *label): return s.net.F(s.layer(u)[j + v - u["me"]], label, u["d"], j, v)

    @step("rid", "a", "message")
    @turn(0, "open once")
    def open(s, i, u, message):
        """The weighted point of x - c s2 under pads, and the parts for the tags of the others. The two tests say that the item is bound to this attempt."""
        s.need(mark=i["state"] != "spent", this_attempt=i["state"] in ("bound", "spent") and i["to"] == u["name"])
        i["state"], me, key, a = "spent", u["me"], s.keys[u["kid"]]["points"], u["name"][1]
        u.update(c=challenge(u["g"], a, message), d=H("attempt", u["g"], a, message), L=weight(0, me + 1, tuple(j + 1 for j in u["S"])))
        u["psi"] = i["point"] - key["s2"] * u["c"]
        part = lambda v: (u["tags"]["z"][v] - key["sig%d" % v] * u["c"]) * u["L"] + s.pads(s.layer(u), me, u["S"], "tag", u["d"], v)
        if u["tags"]:
            u["own"] = part(me).n
        return s.net.out(dict(psi=u["psi"] * u["L"] + s.pads(s.layer(u), me, u["S"], "open", u["d"]), tags={v: part(v) for v in u["S"] if v != me} if u["tags"] else {}))

    @step("rid", "a", "psi", "tag")
    @turn(1, "told once")
    def told(s, i, u, psi, tag):
        u.update(told=psi, d=H(u["d"], psi))
        if u["tags"]:
            s.need(tag_test=(u["tags"]["tag"] + tag + u["own"] - s.keys[u["kid"]]["tag"].n * psi) % P == 0)
            return dict(true=psi)
        return s.net.out({v: s.tag(u, u["me"], v, "view") for v in u["S"] if v != u["me"]})

    @step("rid", "a", "macs")
    @turn(2, "told once")
    def bare(s, i, u, macs):
        s.need(view_macs=all(macs.get(j) == s.tag(u, j, u["me"], "view") for j in u["S"] if j != u["me"]))
        u["point"] = (u["psi"] - u["told"]) * (coins(1, "weight", u["d"] if forms(s.net, "weight from digest") else u["g"])[0] or 1)
        return s.net.out(dict(point=u["point"], macs={v: s.tag(u, u["me"], v, "point", u["point"].n) for v in u["S"] if v != u["me"]}))

    @step("rid", "a", "points", "macs")
    @turn(3, "told once")
    def check(s, i, u, points, macs):
        pts = {j: u["point"].n if j == u["me"] and s.keeps("own point") else points[j] for j in u["S"]}
        s.need(point_macs=all(macs.get(j) == s.tag(u, j, u["me"], "point", pts[j]) for j in u["S"] if j != u["me"]), zero=fits({-1: 0, **pts}, s.keys[u["kid"]]["pr"]["f"]))
        return dict(true=u["told"])
