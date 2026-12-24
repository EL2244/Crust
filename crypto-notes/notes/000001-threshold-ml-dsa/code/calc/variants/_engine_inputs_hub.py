"""The coordinator and the network for large_engine_inputs.py. The coordinator holds lists and messages. 'move' holds the lies of a play, by name.
Runs for pair keys and set-ups of keys of three are ideal: each holder gets the keys that it shares.
"""
from itertools import combinations

from _engine_inputs_check import *


class World:
    def __init__(s, net, bad=(0, 1), admit=True, **terms):
        s.net, s.bad, s.terms, s.on = net, set(bad), dict(dict(rules=tuple(RULES)), **terms), lambda r: r not in net.drop
        s.pf = Profile(**s.terms); s.p = [Node(net, j, j in bad) for j in range(s.pf.M)]
        s.good, s.mem, s.lasting, s.kid = [j for j in range(s.pf.M) if j not in bad], dict(wires={}, addr={}), {}, H("dealt", s.pf["dealer"])
        for p in s.p: p.peek = lambda v, rid, x: s.p[v].mem["batches"].get(rid, {"pt": {}})["pt"].get(x)      # on wires of a cheater, whose points the adversary can compute
        s.ok = all([p.take(kid=s.kid, terms=s.terms) for p in s.p]); s.run = s.keys(b"run", s.pf["ids"], "own")
        if admit and s.ok: [p.admit(kid=s.kid, run=s.run, origin="own") for p in s.p]

    def keys(s, name, ids, origin):
        M = s.pf.M; pair = {g: s.net.rng.bytes(32) for g in combinations(range(M), 2)}
        short = lambda g: (g[0], g[1], sum(1 << x for x in g) % 32)      # a mask of five bits, as four bytes are for 32 holders
        for p in s.p:
            groups = {n: H(pair[g[:2]], "key", name, n) for g in combinations(range(M), 3) if p.j in g for n in (g, short(g))}
            p.store["runs"][name] = dict(ids=ids, origin=origin, keys={l: pair[min(p.j, l), max(p.j, l)] for l in range(M) if l != p.j}, groups=groups)
        return name

    def key(s, dealer="D", to=None, kid=None, **wires):
        """A dealer gives lasting wires: name = (ring, domain, single, values)."""
        made = {}
        for x, (r, dom, single, v) in wires.items():
            made[x] = s.pf.G(r).poly(np.atleast_2d(v) @ s.pf.base(r, dom, single) % RINGS[r].mod, s.net.rng.integers(0, RINGS[r].mod, (1, s.pf.f * RINGS[r].w)), single)
            s.lasting[x] = dict(ring=r, dom=dom, single=single)
        for p in s.p if s.ok else ():
            if to is None or p.j in to: p.dealt(kid=kid or s.kid, dealer=dealer, wires={x: dict(s.lasting[x], pt=pts[:, p.j]) for x, pts in made.items()})
        return made

    def read(s, key):
        """The points of all parties on an output, from two sets of honest points, with its record, or None if they differ. Only the judge of a play calls it."""
        rec = s.p[s.good[0]].mem["wires"][key]; r, d = rec["ring"], (s.pf.f if rec["single"] else s.pf.D) + 1; g = s.pf.G(r)
        out = [mm(np.concatenate([s.p[j].mem["wires"][key]["pt"][0] for j in who])[None], g.through(0, who), g.R.mod).reshape(-1, g.R.w) for who in (tuple(s.good[:d]), tuple(s.good[-d:]))]
        return (out[0], rec) if (out[0] == out[1]).all() else None


class Run:
    """One batch. step() takes the messages of a round and gives the replies, give() hands them out."""

    def __init__(s, w, rule, wires=None, addrs=(), move=None, salts=None, run=None, pos=None, shape=None, panel=None, kid=None, to=None, **args):
        s.w, s.pf, s.move, s.on, s.kid, run = w, w.pf, move or {}, w.on, kid or w.kid, run or w.run
        s.body = dict(rule=rule, args=args, wires=wires or {}, addrs=list(addrs), pos=pos or {}, shape=shape or {}, panel=panel)
        s.req = dict(kid=s.kid, run=run, salts=salts or [p.salt(kid=s.kid, run=run) or bytes(64) for p in w.p], body=s.body)
        s.rid, s.msgs = H("name", s.kid, run, s.req["salts"], s.body), {p.j: p.request(**(to(s.req) if to and p.j == 6 else s.req)) for p in w.p}
        s.at, s.shown, s.view, s.corr, s.seen, s.passed, s.slots = 0, {}, {}, {}, [], 0, {}
        s.pr = RULES[rule](Ctx(w.pf, w.mem, w.lasting, s.body, s.on), **args).finish(s.on) if s.alive() else None

    def do(s, name, x): return s.move[name](s, x) if name in s.move else x
    def alive(s): return all(s.msgs.get(j) is not None for j in range(s.pf.M))
    def batch(s, j): return s.w.p[j].mem["batches"][s.rid]

    def hand(s, x, add=None):
        w = s.pr.w[x]; g, c = s.pf.G(w["ring"]), s.corr[x]
        add = np.zeros((len(c), (1 if w["single"] else s.pf.K) * g.R.w), np.int64) if add is None else add
        return (g.poly(add, c[:, list(w["turn"])].reshape(len(c), -1), w["single"], w["turn"]) - c) % g.R.mod

    def bend(s, r, slots, fixed=(0, 1), single=False):
        """A polynomial with these slots that is zero at two parties."""
        slots = np.atleast_2d(slots) % RINGS[r].mod
        return s.pf.G(r).poly(slots, np.zeros((len(slots), s.pf.f * RINGS[r].w), np.int64), single, tuple(fixed))

    def shift(s, x, poly, who):
        """Adds a polynomial to the slices of x for these parties. Cheaters take it also where they get no slice."""
        for j in who:
            if j in s.w.bad or x in s.reps[j]["slices"]:
                base = s.reps[j]["slices"].get(x)
                if base is None: b = s.batch(j); base = b["pt"].get(x, b["draft"][x]) - b["draft"][x]
                s.reps[j]["slices"] = dict(s.reps[j]["slices"]); s.reps[j]["slices"][x] = (base + poly[:, j]) % RINGS[s.pr.w[x]["ring"]].mod

    def deal(s):
        pr, pf, m, full = s.pr, s.pf, s.msgs, {}
        for label, r, kind, p, n, at in deals(pr):
            _, _, who, left, _, _ = pf.system(r, kind, p); c, got = np.zeros((n, len(who)), np.int64), m[p]["lists"][label]
            if wedged(pf, r, kind, p, at):
                D = np.zeros((len(got), len(left), len(left)), np.int64); D[(slice(None),) + np.triu_indices(len(left), 1)] = got
                got = np.concatenate(((D - D.transpose(0, 2, 1)) % RINGS[r].mod).transpose(0, 2, 1))[:n]
            c[:, left] = got; full[label] = c.reshape(n, -1, pf.M, RINGS[r].w)
        s.pool, adds = mixed(pr, full.get), {}
        for x, w in pr.w.items():
            if x in full: s.corr[x] = full[x][:, 0]
            if "at" in w: s.corr[x] = s.pool[w["at"][:2]][w["at"][2]:w["at"][2] + w["n"], w.get("part", 0)]
            if w["how"] in ("late", "back") or w["how"] == "kept" and "mask" in w: s.corr[x] = s.corr[w["mask"]] if "mask" in w else np.zeros((1, pf.M, 8), np.int64)
            if w.get("fn"): adds[x] = m[w["owner"]]["lists"]["slots", x]
            if w["how"] == "mixed":
                s.corr[x] = sum(int(e) * s.corr[y] for e, y in w["row"]) % RINGS[w["ring"]].mod
                if w["row"][0][1] in adds: adds[x] = sum(int(e) * adds[y] for e, y in w["row"]) % RINGS[w["ring"]].mod
        s.adds = adds
        return {x: s.hand(x, adds.get(x)) for x in pr.sliced(1)}

    def sums(s, pl):
        """What a place shows: the slots of the messages by elements, or the sums by values."""
        r, x, pf = pl["ring"], pl["name"], s.pf; g = pf.G(r)
        if pl["panel"] is None:
            s.slots[x] = g.slots((np.array([s.msgs[j]["terms"][x] for j in range(pf.M)]) + s.pool[pl["at"][:2]][pl["at"][2], -1]) % g.R.mod)
            return s.slots[x] @ g.out % g.R.mod
        fix = 0
        if pl["kind"] == "keep" and not pl["mask"]:
            z = pl["new"][0]; w = s.pr.w[z]; fix = sum(np.einsum("vsw,sw->v", pf.dual(r, w["dom"], w["single"])[pl["pos"]], g.R.mul(pf.over(r, pl["panel"])[:, i], s.corr[z][0, j][None])) for i, j in enumerate(pl["panel"]))
        return (sum(s.msgs[j]["terms"][x] for j in pl["panel"]) + fix) % g.R.mod

    def places(s, rnd, pub, cuts, priv):
        pr, pf, m, adds = s.pr, s.pf, s.msgs, {}
        for j in m: pub.update(m[j]["pub"])
        for pl in [x for x in pr.places if x["rnd"] == rnd]:
            x, r = pl["name"], pl["ring"]
            if pl["kind"] == "lift":
                g, a = pf.G("R"), pr.w["rho", x].get("at"); mod = 1 << (pl["m"] if s.on("a square modulo its power") else N4)
                s.slots["sq", x] = g.slots((np.array([m[j]["terms"][x][1] for j in range(pf.M)]) + s.pool[pl["at"][:2]][pl["at"][2], -1]) % 16) % mod
                s.shown["sq", x] = s.slots["sq", x] @ g.out % mod; sq = s.do(("sq", x), s.shown["sq", x] % (1 << pl["m"]))
                s.shown["e", x] = pf.G("E").values((np.array([m[j]["terms"][x][0] for j in range(pf.M)]) + s.pool["E", ("aimed",)][a[2], 0]) % 2) if pl["terms"] else np.zeros(8, np.int64)
                e = s.do(("e", x), s.shown["e", x].copy())
                if pl["public"]:
                    pub.update({("sq", x): sq}, **{}); pub.update({("e", x): e} if pl["terms"] else {})
                    continue
                r1 = s.do(("root", x), root(sq, e, pl["m"])); io = s.do(("iota", x), np.array([pow(int(-1 - 2 * v), -1, 16) for v in r1]))
                for y, v in (("root", r1), ("iota", io)): adds[y, x] = v[None] @ g.inn % 16
            elif pl["kind"] == "late":
                adds[x] = (put(pr, s.on, pl, s.do(x, m[pl["owner"]]["late"][x]), x) + s.adds.get(pr.w[x]["mask"], 0)) % RINGS[r].mod
            elif pl["kind"] != "note" and pl["kind"] != "list":
                s.shown[x] = v = s.sums(pl)
                if pl["kind"] == "keep":
                    for i, z in enumerate(pl["new"]):
                        w = pr.w[z]
                        if pl["panel"] is None: A = aims(r, pl["aim"], pf.shape)[i][0]; U = pf.dual(r, w["dom"], w["single"]); v = s.slots[x] @ A @ U.reshape(len(U), -1)[:, :A.shape[1]].T % RINGS[r].mod
                        e = (v + coef(s.view, pr, pl["const"], r, len(v), True)) % RINGS[r].mod
                        if pl["public"]: pub[x if pl["panel"] else z] = s.do(z, np.resize(e, count(pr, s.on, pl, z)))
                        else: adds[z] = (adds.get(z, 0) + put(pr, s.on, pl, s.do(z, e)[None], z)) % RINGS[r].mod
                    continue
                e = s.do(x, (v + coef(s.view, pr, pl["const"], r, len(v), True)) % RINGS[r].mod)
                if pl["to"] == "all" or pl["kind"] == "open" and not s.on("c is private"): pub[x] = e
                if pl["to"] != "all": priv[pl["to"]][x] = e
        cuts.update({x: s.hand(x, a) for x, a in adds.items()})
        for x in {x for j in m for x in m[j]["terms"] if x[0] == "coin"}:
            if "one coin" in pr.opt:
                at = pr.opt["coin cover"]; y = (np.stack([m[j]["terms"][x] for j in range(pf.M)], 1) + s.pool[at[:2]][at[2] + 9 * x[1]:at[2] + 9 * x[1] + 9, 0]) % 2
                both = KK.pack(pf.G("E").slots(y).reshape(9, 2, 8)).T; s.shown[x], s.shown["both"] = both[x[1]], both
            else:
                s.shown[x] = KK.sum(np.array([m[j]["terms"][x] for j in m if x in m[j]["terms"]]))
            pub[x] = s.do(x, s.shown[x])

    def step(s):
        pr, pf, ph, m = s.pr, s.pf, s.pr.phases[s.at], s.msgs
        s.seen.append(m); pub, cuts, priv = {}, {}, {j: {} for j in range(pf.M)}
        if ph == "deal":
            cuts = s.deal()
        elif isinstance(ph, int):
            s.places(ph, pub, cuts, priv); pub = s.do(("pub", ph), pub); s.view.update(pub)
        elif ph == "notes":
            pub = s.do("notes", dict(notes=[m[j]["note"] for j in range(pf.M)]))
        elif ph in ("form", "last"):
            n = pf.D + 1 if ph == "form" else pf.M if pf["end"] == "lists" else pf.f + 1
            pub = dict(pts={r: np.stack([m[j]["pts"][r] for j in range(n)], 1) for r in pr.rings})
            if ph == "form":
                pub["shown"] = {}
                for r in pr.rings:
                    R, at = RINGS[r], pr.opt["cover", r]
                    y = (np.stack([m[j]["open"][r] for j in range(pf.M)], 1) + s.pool[at[:2]][at[2]:at[2] + R.e * R.w, 0]) % R.mod
                    pub["shown"][r] = BIGS[r].pack(pf.G(r).slots(y).reshape(R.e, R.w, pf.K, R.w).transpose(2, 3, 0, 1))
                s.view[ph] = pub
        elif ph != "echo":
            pub = s.view[ph] = s.do(ph, {r: BIGS[r].sum(np.array([m[j]["terms"][r] for j in range(pf.M)])) for r in m[0]["terms"]})
        macs = all(m[j].get("macs") for j in m)
        s.reps = {j: dict(rid=s.rid, at=s.at, sum=total(m[l]["macs"][j] for l in m if l != j) if macs else None, pub=pub, priv=priv[j],
                          slices={x: c[:, j] for x, c in cuts.items() if pr.w[x]["owner"] != j and (j in s.w.bad or j not in pr.w[x]["turn"] or pr.w[x]["how"] == "back")}) for j in range(pf.M)}
        s.cuts, s.next, s.at = cuts, {}, s.at + 1
        return s.reps

    def give(s, *who):
        for j in who: s.next[j] = s.w.p[j].reply(**s.reps[j])
        return s.next

    def go(s, until=None):
        """Runs to the end, or until the messages of this phase have come."""
        while s.pr and s.at < len(s.pr.phases) and s.alive():
            ph = s.pr.phases[s.at]
            if ph == until: return s
            s.step()
            if ("stage", ph) in s.move: s.move["stage", ph](s)
            s.give(*[j for j in s.w.good + sorted(s.w.bad) if j not in s.next]); s.msgs = s.next
        return s.end()

    def upto(s, ph):
        """Takes the messages of this phase and stops the batch. Gives whether they came."""
        s.go(ph); ok = bool(s.pr) and s.alive() and s.at < len(s.pr.phases); ok and s.step(); s.msgs = {}; s.end()
        return ok

    def end(s):
        s.ok = [j for j in s.w.good if (s.msgs.get(j) or {}).get("passed")]
        s.g, s.passed, s.all = s.msgs[s.ok[0]]["passed"] if s.ok else None, len(s.ok), len(s.ok) == len(s.w.good)
        for p in s.w.p: p.timeout(rid=s.rid)
        for x, o in s.pr.outs.items() if s.ok else ():      # the coordinator's own record of a batch that passed
            w = s.pr.w[x]; s.w.mem["wires"][s.g, x] = dict(ring=w["ring"], dom=w["dom"], single=w["single"], all=set(o["addresses"].values()), owner=o["owner"])
            s.w.mem["addr"].update({(s.rid, a): dict(key=(s.g, x), pos=v) for a, v in o["addresses"].items()})
        return s

    def out(s, x, dom=None):
        """The values of an output, or None if the honest points fit no polynomial of its degree."""
        got = s.w.read((s.g, x))
        return got and s.pf.vals(got[1]["ring"], dom or got[1]["dom"], got[1]["single"] and not dom, got[0])
