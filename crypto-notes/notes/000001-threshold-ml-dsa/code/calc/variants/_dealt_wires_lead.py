"""The world and the coordinator of seed_dealt_wires.py. The coordinator sees messages and holds the cheaters' keys. Hooks change what it hands out."""
from itertools import combinations

import numpy as np

from _dealt_wires_after import Full
from _dealt_wires_party import chain, total
from _dealt_wires_rings import count, deal, extract, rings
from _dealt_wires_signer import plan
from _inputs_kit import H, wire, xor


class World:
    def __init__(s, net, M=5, f=2, g=2, C=(), N=2, d=7, form="ring", tree=False, spares=4, fill=True, low=None):
        s.net, s.M, s.f, s.C, s.all = net, M, f, list(C), list(range(M))
        s.pro = dict(M=M, f=f, g=g, N=N, d=d, form=form, tree=tree, spares=spares, fill=fill, low=low or [1] * M, set=tuple(range(1, f + 1)))
        s.E, s.R = E, _ = rings(d)
        s.good, s.hooks, s.N = [j for j in s.all if j not in C], {}, N
        keys = {frozenset(G): net.rng.bytes(32) for n in {2, g} for G in combinations(s.all, n)}

        def share(v, scale):
            co = [E.rnd(v.shape, net.rng.bytes(16)) for _ in range(f)]
            return [(v + sum(scale(E.power(E.at(j + 1), i + 1, E.mul, E.one), c) for i, c in enumerate(co))) % 2 for j in s.all]
        s.car, key, K = E.rnd((N, 3), net.rng.bytes(16)), E.rnd((sum(s.pro["low"]), 5), net.rng.bytes(16)), [E.rnd((-(-4 * N // d), 5, d), net.rng.bytes(16)) for _ in s.all]
        car, sk, Kp, s.K = share(s.car @ E.IN % 2, E.by), share(key, E.by), [share(k, E.sl) for k in K], K
        s.make = lambda j, bad: Full(net, j, s.pro, {G: k for G, k in keys.items() if j in G}, {"items": {"older": {"kind": "older", "wires": {"car": car[j]}}}, "key": sk[j], "K": [x[j] for x in Kp], "own": K[j]}, bad)
        s.p = [s.make(j, j in C) for j in s.all]
        s.one = s.p[s.C[0]] if C else None

    def hook(s, name, *a): return s.hooks[name](s, *a) if name in s.hooks else None
    def cheat(s, c, v, *label): return s.p[c].mac(c, v, *label)

    def macs(s, msg, v, label, who=None):
        """The sum toward v: honest MACs as sent, and those of cheaters on what v will compute."""
        return total([s.cheat(l, v, *label(l)) if l in s.C else msg[l]["macs"][v] for l in (s.all if who is None else who) if l != v and l in msg])

    def slices(s, msg):
        E, out = {"E": s.E, "R": s.R}, {v: {} for v in s.all}
        for name, R, dom, n, p in plan(s.pro, *s.req[:2]):
            R = E[R]
            part = lambda q, v: (deal(R, s.M, s.f, s.pro["g"], q, p is None).cutter(v, msg[q]["deal"][name][0]) + msg[q]["deal"][name][1]) % R.mod
            for v in s.all:
                if p is None:
                    out[v][name] = extract(R, s.M, s.f, [part(q, v) for q in s.all], n, dom != "all" and "groups of five" not in s.net.drop)
                elif p != v:
                    out[v][name] = part(p, v)[:n]
        return out

    def batch(s, kind="new", K=1, carried=(), shadow=None, more=None, **hooks):
        """One batch. Gives the honest parties that pass. A shadow is a second run of a cheater's code, on the views of one party."""
        s.hooks, s.log, s.left = hooks, {}, {}
        s.req = kind, K, [("older", ["car"])] + list(carried)
        salts = hooks.get("salts") or [p.salt() for p in s.p]
        s.salts, ask = salts, dict(kind=kind, count=K, carried=s.req[2], salts=salts, **(more or {}))
        asks = {j: wire(ask) for j in s.all}
        s.hook("ask", asks)
        msg = {j: m for j in s.all if (m := s.p[j].request(**asks[j]))}
        s.rid, s.passed = H("name", kind, K, s.req[2], salts), []
        if len(msg) < s.M:
            return []
        s.g, s.seen, r = {v: H("name", kind, K, s.req[2], asks[v]["salts"]) for v in s.all}, {}, 1
        if shadow:
            s.twin = s.make(s.C[0], True)
            s.twin.items, s.twin.fresh = s.one.items, lambda n=32: bytes(n)
            s.twin.request(**ask)
        s.cuts, s.seeds = s.slices(msg), {v: x for m in msg.values() for v, x in m.get("seeds", {}).items()}
        while msg:
            s.r, s.log[r] = r, msg
            s.hook("sent", msg)
            sums, loose = {}, {v: {} for v in s.all}
            for m in msg.values():
                for k, (mod, to, x) in {**m.get("terms", {}), **m.get("loose", {})}.items():
                    box = sums if to is None else loose[to]
                    box[k] = (box.get(k, 0) + x) % mod
            s.seen.update({k: v for box in [sums, *loose.values()] for k, v in box.items()})
            pub = {"sums": sums, "lists": {l: m.get("lists", {}) for l, m in msg.items()}}
            if any("points" in m for m in msg.values()):
                pub["points"] = {l: m["points"] for l, m in msg.items()}
                s.left[r] = [l for l in msg if l in s.good]
            out = {v: (wire(pub), {"loose": loose[v]}) for v in msg}
            s.hook("public", out)
            if r == 1:
                s.g1 = {v: chain(1, s.g[v], out[v][0]) for v in out}
                s.hook("slices")
                for v in out:
                    out[v][1].update(slices=s.cuts[v], **({"seed": s.seeds[v]} if v in s.seeds else {}))
            last = r > 4 and "points" in pub
            for v in out if any("macs" in m for m in msg.values()) else []:
                pts = out[v][0].get("points")
                label = ((lambda l: ("join", s.g[v])) if r == 1 else (lambda l: ("echo", 1, s.g[v], s.words(l, v))) if r == 3 else
                         (lambda l: ("list", 1 + last, s.g[v], pts[l])) if pts else (lambda l: ("echo", 2, s.g[v])))
                out[v][1]["mac"] = s.macs(msg, v, label, pts)
            s.hook("private", out)
            for v in out if "terms" in next(iter(msg.values())) or r == 1 else []:
                s.g[v] = chain(r, s.g[v], out[v][0])
            if shadow:
                pub2, priv2 = wire(out[shadow[0]][0]), dict(wire(out[s.C[0]][1]))
                if r == shadow[3]:
                    priv2["slices"] = {**priv2.get("slices", {}), shadow[1]: (s.cuts[s.C[0]][shadow[1]] + shadow[2]) % 2}
                s.twin.reply(r=r, pub=pub2, priv=priv2)
            number = s.hook("number") or r
            msg, r = {v: m for v in out if (m := s.p[v].reply(r=number, pub=out[v][0], priv=out[v][1])) not in (None, "pass")}, r + 1
            if len(msg) < s.M:
                s.log[r] = msg
                s.left.update({r: [l for l in msg if l in s.good]} if any("points" in m for m in msg.values()) else {})
                break
        s.passed = [j for j in s.good if s.rid in s.p[j].passed]
        return s.passed

    def words(s, c, v):
        """What v expects in the first echo from the cheater c."""
        drop, U = s.net.drop, s.pro["set"]
        own = {} if "slices in the words" in drop else {n: s.cuts[v][n] for n, *_, p in plan(s.pro, *s.req[:2]) if p == c}
        if "seeds in the words" in drop or s.req[0] != "new":
            return own, None, None
        seed = None if c in U or v in U else xor(s.seeds[v], H(s.p[0].k(0, v), "seed", s.rid, U, 0, v)) if 0 in s.C and v else s.p[c].seed
        return own, seed, s.seeds.get(v) if c == 0 else None

    # After the message

    def sign(s, a, text=b"m", rid=None, **hooks):
        """One attempt. Gives the top that each honest signer takes as true."""
        s.hooks, s.said, name = hooks, {}, (rid or s.rid, a)
        ask = lambda f, arg: {j: m for j in s.all if (m := getattr(s.p[j], f)(name=name, **arg(j))) is not None}
        add = lambda msg, k, mod: sum(m[k] for m in msg.values() if k in m) % mod
        true = lambda: {j: s.p[j].tries[name]["true"] for j in s.good if "true" in s.p[j].tries.get(name, {})}
        msg = s.said["top"] = ask("top", lambda j: {"text": text})
        if len(msg) < s.M:
            return {}
        if s.pro["form"] != "ring":
            out = {v: {"top": add(msg, "top", 2), "tag": sum(m["tags"][v] for l, m in msg.items() if l != v) % 2} for v in s.all}
            s.hook("top", out)
            ask("tagged", out.get)
            return true()
        for f, k, mod in (("low", "top", 16), ("one_", "low", 2)):
            out = {v: {k: add(msg, k, mod)} for v in s.all}
            s.hook(k, out)
            msg = s.said[f] = ask(f, out.get)
            if len(msg) < s.M:
                return {}
        for f, tag in (("two", "one"), ("three", "two"), ("done", "three")):
            out = {v: {} if f == "two" else {"points": {l: m["point"] for l, m in msg.items()}} for v in msg}
            for v in out if f == "done" else []:
                out[v]["varpi"] = {l: m["varpi"] for l, m in msg.items() if m["varpi"]}
            s.hook(tag, out)
            s.said.setdefault("d", {v: (s.digest(name, v, text), s.p[v].tries[name]["told"]) for v in out})
            for v in out:
                d = s.digest(name, v, text)
                out[v]["macs"] = {l: s.cheat(l, v, "layer", tag, d, *([out[v]["points"][l]] if l in out[v].get("points", {}) else [])) if l in s.C else msg[l]["macs"][v] for l in msg if l != v}
            msg = s.said[f] = {j: m for j in out if (m := getattr(s.p[j], f)(name=name, **out[j])) is not None}
            if len(msg) < s.M:
                break
        return true()

    def digest(s, name, v, text):
        """The digest of v. It is a hash of replies that the coordinator gave, which the toy reads from the party."""
        return s.p[v].tries.get(name, {}).get("d")

    # What is true, for the referee of a play. No party reads this.

    def value(s, f, R=None, scale=None): return (R or s.E).at0({j: f(s.p[j]) for j in s.good[:s.f + 1]}, scale or (R or s.E).mul)
    def bits(s, k): return s.value(lambda p: p.w[k]) @ s.E.OUT % 2
    def fits(s, k): return s.E.deg({j: s.p[j].w[k] for j in s.good}, s.f, s.E.mul)[0]

    def block(s):
        """The sum of the numbers as their owners know them, or as the wires of a cheater give them, with the claimed bit 6."""
        tot, p = 0, s.p[s.good[0]]
        for o in range(s.f + 1):
            b = s.p[o].bits if o in s.good else [s.value(lambda q: q.nums[o][i]) @ s.E.OUT % 2 for i in range(6)]
            tot = tot + sum(b[i] << i for i in range(6)) + ((b[0] * b[1] + b[2]) % 2 << 6)
        h = next(s.p[j] for j in s.good if j not in s.pro["set"])
        return (tot + sum(h.setbits[i] << i for i in range(7))) % 128

    def top(s, a, n):
        """The top and the carry of attempt a on the block n, with no dither."""
        p = s.p[s.good[0]]
        carry = ((n & 7) + sum(p.w["J%d" % a][i] << i for i in range(3))) >> 3
        return ((n >> 3) + carry + 8 * s.bits("lf%d" % a) * s.car) * p.use % 16, carry

    def held(s, a, rid=None):
        """The top that the points of attempt a give."""
        at = lambda p: p.att[rid or s.rid, a]
        if s.pro["form"] != "ring":
            return sum((s.value(lambda p: at(p)["W"][i]) @ s.E.OUT % 2) << i for i in range(4))
        fac = at(s.p[s.good[0]])["fac"]
        return (sum(x * (s.value(lambda p: at(p)["fac"][i][1], s.R) @ s.R.OUT) + c for i, (x, _, c) in enumerate(fac)) + 8 * (s.value(lambda p: at(p)["top"]) @ s.E.OUT)) * s.p[0].use % 16

    def last(s): return s.left.get(max(s.left, default=0), []) if max(s.left, default=0) > 4 else []
    def dithers(s, a, rid=None): return sum(s.p[l].dither(s.p[l].att[rid or s.rid, a]["varpi"], rid or s.rid, a, l) for l in s.p[0].openers)
