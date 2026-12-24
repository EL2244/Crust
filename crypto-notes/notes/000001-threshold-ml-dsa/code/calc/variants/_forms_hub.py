"""The coordinator and the network for large_forms_inputs.py. The coordinator holds lists and messages. 'move' holds the lies of a play, by name.
"""
from _forms_parties import *


class World:
    def __init__(s, net, bad=(0, 1), forms="abcef", rules=None):
        pair = {(a, c): net.rng.bytes(32) for a in range(M) for c in range(a + 1, M)}
        s.net, s.bad, s.p = net, set(bad), [Holder(net, j, {l: pair[min(j, l), max(j, l)] for l in range(M) if l != j}, j in bad) for j in range(M)]
        s.good, s.mem = [j for j in range(M) if j not in bad], dict(wires={}, addr={})
        for p in s.p: p.peek = lambda v, rid, x: s.p[v].mem["batches"].get(rid, {"pt": {}})["pt"].get(x)      # on wires of a cheater, whose points the adversary can compute
        s.kid = s.profile(forms, rules)

    def profile(s, forms, rules=None, name=b"key"):
        for p in s.p: p.store["profiles"][name] = dict(forms=set(forms), rules=set(rules or RULES))
        s.forms = set(forms)
        return name

    def lasting(s, x, values):
        pts = G("F").poly(np.array([values]), s.net.rng.integers(0, Q, (1, f)))
        for p in s.p: p.store["lasting"][s.kid, x] = dict(pt=pts[:, p.j])

    def read(s, key, ring, dom="lanes"):
        """The values of an output from two sets of honest points, or None if they differ. Only the judge of a play calls it."""
        out = [vals(ring, dom if ring == "E" else "whole", mm(np.concatenate([s.p[j].mem["wires"][key]["pt"][0] for j in who])[None], G(ring).through(0, who), RINGS[ring].mod).reshape(M, -1)) for who in (tuple(s.good[:D + 1]), tuple(s.good[-D - 1:]))]
        return out[0] if (out[0] == out[1]).all() else None


class Run:
    """One batch. step() takes the messages of a round and gives the replies, give() hands them out."""

    def __init__(s, w, rule, wires=None, addrs=(), move=None, kid=None, salts=None, to=None, **args):
        s.w, s.move, s.kid = w, move or {}, kid or w.kid
        s.body = dict(rule=rule, args={k: v for k, v in args.items() if k not in ("pos", "dom")}, wires=wires or {}, addrs=list(addrs), pos=args.get("pos", {}), dom=args.get("dom", {}))
        s.req = dict(kid=s.kid, salts=salts or [p.salt(kid=s.kid) for p in w.p], body=s.body)
        s.rid, on = H("name", s.kid, s.req["salts"], s.body), lambda r: r not in w.net.drop
        s.pr, s.on = RULES[rule](Ctx(w.mem, s.body, w.forms, on), **s.body["args"]).finish(on), on
        s.msgs, s.at, s.shown, s.view, s.corr, s.seen = {p.j: p.request(**(to or {}).get(p.j, s.req)) for p in w.p}, 0, {}, {}, {}, []

    def do(s, name, x): return s.move[name](s, x) if name in s.move else x
    def alive(s): return all(s.msgs.get(j) is not None for j in range(M))

    def hand(s, x, add=None):
        w = s.pr.w[x]; g, c = G(w["ring"]), s.corr[x]
        add = np.zeros((len(c), (1 if w["single"] else K) * g.R.w), np.int64) if add is None else add
        turn = w["turn"] or (0, 1)
        return s.do(("slice", x), (g.poly(add, c[:, list(turn)].reshape(len(c), -1), w["single"], turn) - c) % g.R.mod)

    def bend(s, r, slots, fixed=()):
        """A polynomial of degree f' with these slots that is zero at the parties 'fixed', as far as the degree admits."""
        who = (tuple(fixed) + tuple(j for j in range(M) if j not in fixed))[:f]
        out = G(r).poly(np.atleast_2d(slots) % RINGS[r].mod, np.zeros((len(np.atleast_2d(slots)), f * RINGS[r].w), np.int64), False, who); out[:, list(fixed)] = 0
        return out

    def sums(s, pl):
        """The values that a place shows."""
        r, x = pl["ring"], pl["name"]; g = G(r)
        c = pl["const"] if not isinstance(pl["const"], tuple) else pl["const"][2] + pl["const"][3] * np.ravel(s.view[pl["const"][1]])[:g.V]
        if pl["panel"] is None:
            at = pl.get("at") or s.pr.w[x]["at"]
            return (g.values((np.array([s.msgs[j]["terms"][x] for j in range(M)]) + s.pool[at[:2]][at[2], -1]) % g.R.mod) + c) % g.R.mod
        fix = sum(np.einsum("vsw,sw->v", pick(r), g.R.mul(over(r, tuple(pl["panel"]))[:, i], s.corr[x][0, j][None])) for i, j in enumerate(pl["panel"])) if pl["kind"] == "keep" else 0
        return (sum(s.msgs[j]["terms"][x] for j in pl["panel"]) + fix + c) % g.R.mod

    def step(s, lacking=()):
        pr, ph, m = s.pr, s.pr.phases[s.at], s.msgs
        s.seen.append(m)
        pub, cuts, priv, rnd = {}, {}, {j: {} for j in range(M)}, 1 if ph == "deal" else ph
        if ph == "deal":
            full = {}
            for label, r, kind, p, n in pr.deals:
                _, _, who, left = system(r, kind, p); c = np.zeros((n, len(who)), np.int64); c[:, left] = m[p]["lists"][label]
                full[label, p] = c.reshape(n, -1, M, RINGS[r].w)
            s.pool = mixed(pr, lambda label, p: full[label, p])
            for x, w in pr.w.items():
                if (x, w["owner"]) in full: s.corr[x] = full[x, w["owner"]][:, 0]
                if w["how"] in ("drawn", "kept"): s.corr[x] = s.pool[w["at"][:2]][w["at"][2]:w["at"][2] + w["n"], 0]
                if w["how"] == "late": s.corr[x] = s.corr[w["mask"]]
                if w["how"] == "returned": s.corr[x] = np.zeros((1, M, 1), np.int64)
            cuts = {x: s.hand(x, m[pr.w[x]["owner"]]["lists"].get(("slots", x)) if pr.w[x]["how"] == "chosen" else None) for x in pr.sliced(1)}
        elif isinstance(ph, int):
            for j in m: pub.update(m[j]["pub"])
            for pl in [x for x in pr.places if x["rnd"] == rnd and x["name"] not in lacking]:
                x, r = pl["name"], pl["ring"]
                if pl["kind"] in ("keep", "open"):
                    s.shown[x] = s.sums(pl); e = s.do(x, s.shown[x].copy())
                    if pl["kind"] == "keep": cuts[x] = s.hand(x, emb(r, pr.w[x]["dom"], e[None]))
                    elif pl["to"] == "all" or not s.on("c is private"): pub[x] = e
                    for j in set(pl.get("to", "all")) & set(range(M)): priv[j][x] = e[[v for v, to in enumerate(pl["to"]) if to == j]]
                elif pl["kind"] == "late": cuts[x] = s.hand(x, emb(r, pr.w[x]["dom"], s.do(x, m[pl["owner"]]["late"][x])))
                elif pl["kind"] == "choice": pub[x] = s.do(x, pl["fn"](s))
                elif pl["kind"] == "returned": cuts[x] = s.hand(x, s.do(x, pl["fn"](s))[None] % RINGS[r].mod)
            for x in {x for j in m for x in m[j]["terms"] if x[0] == "coin"}:
                s.shown[x] = KK.sum(np.array([m[j]["terms"][x] for j in m if x in m[j]["terms"]])); pub[x] = s.do(x, s.shown[x])
            pub = s.do(("pub", rnd), pub); s.view.update(pub)
        elif ph == "notes":
            pub = s.do("notes", dict(notes=[m[j]["note"] for j in range(M)]))
        elif ph in ("form", "last"):
            pub = dict(pts={r: np.stack([m[j]["pts"][r] for j in range((D if ph == "form" else f) + 1)], 1) for r in pr.rings})
            if ph == "form":
                pub["shown"] = {}
                for r in pr.rings:
                    R, at = RINGS[r], pr.opt["cover", r]
                    y = (np.stack([m[j]["open"][r] for j in range(M)], 1) + s.pool[at[:2]][at[2]:at[2] + R.e * R.w, 0]) % R.mod
                    pub["shown"][r] = BIG[r].pack(G(r).slots(y).reshape(R.e, R.w, K, R.w).transpose(2, 3, 0, 1))
        elif ph != "echo":
            pub = s.view[ph] = {r: BIG[r].sum(np.array([m[j]["terms"][r] for j in range(M)])) for r in m[0]["terms"]}
        macs = all(m[j].get("macs") for j in m)
        s.reps = {j: dict(rid=s.rid, at=s.at, sum=total(m[l]["macs"][j] for l in m if l != j) if macs else None, pub=pub, priv=priv[j],
                          slices={x: c[:, j] for x, c in cuts.items() if j in s.w.bad and pr.w[x]["owner"] != j or j not in pr.w[x]["turn"] and pr.w[x]["owner"] != j}) for j in range(M)}
        s.cuts, s.next, s.at = cuts, {}, s.at + 1
        return s.reps

    def give(s, *who):
        for j in who: s.next[j] = s.w.p[j].reply(**s.reps[j])
        return s.next

    def shift(s, x, poly, who):
        """Adds a polynomial to the slices of x for these parties. Cheaters take it also where they get no slice."""
        w = s.pr.w[x]
        for j in who:
            if j in s.w.bad or x in s.reps[j]["slices"]:
                base = s.reps[j]["slices"].get(x)
                if base is None: b = s.w.p[j].mem["batches"][s.rid]; base = b["pt"].get(x, b["draft"][x]) - b["draft"][x]
                s.reps[j]["slices"] = dict(s.reps[j]["slices"]); s.reps[j]["slices"][x] = (base + poly[:, j]) % RINGS[w["ring"]].mod

    def go(s, until=None, close=True):
        """Runs to the end, or until the messages of this phase have come. Gives the run. After the end, its field passed holds the number of honest parties that passed."""
        while s.at < len(s.pr.phases) and s.alive():
            ph = s.pr.phases[s.at]
            if ph == until: return s
            s.step()
            if ("stage", ph) in s.move: s.move["stage", ph](s)
            s.give(*[j for j in s.w.good + sorted(s.w.bad) if j not in s.next]); s.msgs = s.next
        return s.end(close)

    def end(s, close=True):
        ok = [j for j in s.w.good if (s.msgs.get(j) or {}).get("passed")]
        s.g = s.msgs[ok[0]]["passed"] if ok else None
        for p in s.w.p if close else (): p.timeout(rid=s.rid)
        for x, o in s.pr.outs.items() if ok else ():      # the coordinator's own record of a batch that passed
            s.w.mem["wires"][s.g, x] = dict(ring=s.pr.w[x]["ring"], dom=s.pr.w[x]["dom"], all=set(o["addresses"].values()), owner=o["owner"])
            s.w.mem["addr"].update({(s.rid, a): dict(key=(s.g, x), pos=v) for a, v in o["addresses"].items()})
        s.passed = len(ok)
        return s

    def out(s, x): return s.w.read((s.g, x), s.pr.w[x]["ring"], s.pr.w[x]["dom"]) if s.passed == len(s.w.good) else None
