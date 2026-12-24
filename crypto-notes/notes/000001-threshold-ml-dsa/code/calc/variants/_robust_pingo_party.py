"""A party of robust_pingo_inputs.py: Tables A and B of proofs/pingo-robust.md, and its rows of Table D."""
from copy import deepcopy

from _robust_pingo_world import *

COMPLAINT = dict(complaint=True)


class Says(Exception):
    """The first reply to a step that reads a failed sum."""


class Signer(Party):
    def __init__(s, net, i, build=1, form=FORM):
        super().__init__(net, i)
        s.i, s.bad, s.store, s.lie, s.links, s.disk, s.one = i, i in net.C, deepcopy(net.stores[i]), {}, {}, None, dict(set=None)
        s.pub = Public(net.L, net.docs["desc"], net.docs["rec"], build, form)
        s.sets, s.loads = net.pub.f + 1 if s.keeps("loads in a row") else 1, None
        s.approvals, s.copies, s.fault, s.term, s.chain, s.aim, s.blame, s.spot, s.chain_kid = [], False, None, None, None, 0, (None, None), -1, s.pub.kid
        s.loaded = s.bad or not s.keeps("version") or s.pub.desc["version"] == form

    def need(s, **tests): return super().need(**({r: True for r in tests} if s.bad else tests))
    def fine(s, rule, test): return not s.keeps(rule) or s.bad or test
    def has(s, x):
        if x is None or x is False:
            raise Refused("state")
        return x

    def serve(s, link, step, **msg):
        if not s.loaded or s.term not in (None, link) and not s.keeps("served outside the term"):
            return None
        if step == "begin" and s.load(link, msg["S"]) and msg["stays"] in s.L(link)["pools"] and s.L(link)["pools"][msg["stays"]]["S"] == msg["S"]:
            return None  # a deadline covers a load for a new set only

        def run(**change):
            try:
                return getattr(s, step)(link=link, **{**msg, **change})
            except Says:
                return COMPLAINT
        return wire(s.lie[step](s, link, msg, run)) if step in s.lie else run()

    def restart(s): s.links = {} if s.keeps("pools die") else deepcopy(s.disk)
    def L(s, link): return s.links.setdefault(link if s.keeps("state of a link") else 0, dict(pools={}, waiting=None, set=None, ends={}, look=None, loads=[], asked=[]))
    def pool(s, link, pid, *stage): return (lambda p: s.has(not stage or p["stage"] in stage) and p)(s.has(s.L(link)["pools"].get(pid)))
    def d(s, link, p): return p["d"] if s.keeps("pool of the message") else [x for x in s.L(link)["pools"].values() if "d" in x][-1]["d"]
    def sg(s, G): return s.pub.sigma(G, s.store["chi"][G])
    def over(s, S, *label): return sum(val(s.sg(G), *label) for G in s.pub.inside(S, s.i)) % Q
    def q(s, kind, pid, b, S, p, j, body, a=None): return dict(kind=kind, kid=s.pub.kid, pid=pid, b=b, S=S, p=p, j=j, body=body, a=a)
    def digest(s, q): return H("question", q if s.keeps("bytes in D") else [q[x] for x in ("kind", "kid", "pid", "b", "S", "p", "j")])

    def block(s, link, pid, b, stage):
        """A step takes the state of its block and uses it up."""
        p = s.pool(link, pid, "ready")
        x = s.has(p["blocks"].get(b))
        if x["stage"] == "barred":
            s.barred(x["sum"])
        s.has(x["stage"] == stage)
        x["stage"] = "used"
        return p, x

    def barred(s, failed):
        first, failed["said"] = not failed["said"], True
        s.has(first and s.keeps("says complaint"))
        raise Says

    def fails(s, link, where, kind, b, label, points):
        """A failed test of a sum keeps what it tested."""
        where["tested"][kind, b] = dict(label=label, points=points)
        if not s.keeps("bars only readers of the sum"):
            for p in s.L(link)["pools"].values():
                p["blocks"] = p["blocks"] if p is where else {}
        return dict(said=False)

    def cache(s, link): return s.L(link) if s.keeps("one set for each link") else s.one
    def values(s, link, p): return p["set"] if s.keeps("a pool keeps its set") else s.cache(link)["set"]

    def load(s, link, S):
        """The host loads the set that a request names, before the party tests the request, at a rate of f + 1 loads in 60 rounds. True if it loads."""
        x, times = s.cache(link), s.L(link)["loads"]
        if len(S) == s.pub.T and rising(S) and s.i in S and set(S) <= set(s.pub.all) and (x["set"] or {}).get("S") != S and s.fine("approved load", s.loads is None or S in s.loads):
            if sum(s.net.clock - t < 60 or not s.keeps("no count of sets") for t in times) < s.sets:
                times.append(s.net.clock)
                x["set"] = dict(S=S, share=s.store["rows"][0] * lagrange(S, s.i) % Q)
                return True

    def point(s, q, j, names=None):
        pair = tuple(sorted((q["p"], q["j"])))
        leaf = lambda x: (None, s.store["rows"][j if s.i == q["p"] else q["p"]]) if x == "row" else secret_of(s.pub.rec["sid"], s.store, pair, x)
        return [s.pub.term(q, x, leaf(x), j) for x in names or s.pub.leaves(q)]

    def whole(s, q, degree):
        names = s.pub.leaves(dict(q, j=s.i))
        return through({x: (s.pub.base(q) + sum(s.point(q, x, names))) % Q for x in range(degree + 1)})

    def show(s, p, x, kind, b, v, out):
        """(Z), then g0 and the zeroed polynomial."""
        g0 = s.over(s.pub.all if kind == "tie" else p["S"], "blind", kind, s.pub.sm(v), s.i)
        q = s.q(kind, p["pid"], b, p["S"], s.i, s.i, dict(v=v, g0=g0))
        poly = s.whole(q, s.pub.f * (1 + (kind == "tie")))
        if s.bad and poly[0]:  # a cheater fits as many honest points as it can
            fit = sorted((j for j in (s.pub.all if kind == "tie" else p["S"]) if j != s.i), key=lambda j: (j in s.net.C, j == s.aim))[:len(poly) - 1]
            poly = through({0: 0} | {j: at(poly, j) for j in fit})
        if not s.fine("zero", poly[0] == 0):
            x["stage"] = "used"
            return out
        p["shown"][kind, b] = dict(body=q["body"], poly=poly[1:], zeroed=True)
        return dict(out, g0=g0, poly=poly[1:])

    @step("link", "kid", "S", "sizes", "stays")
    def begin(s, link, kid, S, sizes, stays):
        L = s.L(link)
        s.has(kid == s.pub.kid and (s.cache(link)["set"] or {}).get("S") == S and (stays is None or stays in L["pools"]))
        s.has((S, sizes, stays) not in L["asked"] or s.keeps("a repeat starts a run"))
        L["asked"].append((S, sizes, stays))
        keep = {x: p for x, p in L["pools"].items() if x == stays or not s.keeps("drops the others")}
        if len(keep if s.keeps("count after the drop") else L["pools"]) >= 2:
            raise Refused("bound")
        L.update(pools=keep, ends={e: x for e, x in L["ends"].items() if x["q"]["pid"] in keep})
        L["waiting"] = dict(S=S, sizes=sizes, string=s.fresh(), set=s.cache(link)["set"])
        return L["waiting"]["string"]

    @step("link", "strings")
    def start(s, link, strings):
        L = s.L(link)
        p, L["waiting"] = s.has(L["waiting"]), None
        S = p["S"]
        s.has(len(strings) == len(S) and strings[S.index(s.i)] == p["string"])
        pid = H("pool", s.pub.kid, S, p["sizes"], strings)
        keys = {G: s.pub.pool_key(G, x, pid) for G, x in s.store["chi"].items() if set(G) - {"pair"} <= set(S)}
        L["pools"][pid] = dict(p, pid=pid, keys=keys, stage="coins", blocks={}, shown={}, tested={}, made=set())
        return engine(s.pub, S, p["sizes"], s.i, keys)

    @step("link", "pid", "d")
    def roots(s, link, pid, d):
        p = s.pool(link, pid, "coins")
        p["stage"] = "failed"
        if not s.bad and d != [[s.net.coins(pid, p["S"], b, k)[0] for k in range(K)] for b, K in enumerate(p["sizes"])]:
            return dict(failed=True)
        for b, K in enumerate(p["sizes"]):
            t = [s.fresh(1)[0] % 4 for _ in range(K)]
            v = [(UNIT * x + s.over(p["S"], "early", pid, b, k, s.i)) % Q for k, x in enumerate(t)]
            salt = [s.fresh() for _ in t]
            p["blocks"][b] = dict(stage="rooted", t=t, v=v, salt=salt, leaves=[H("leaf", pid, b, k, s.i, salt[k], v[k]) for k in range(K)])
        p.update(stage="rooted", d=d, own=[H("root", x["leaves"]) for x in p["blocks"].values()])
        return dict(roots=p["own"])

    @step("link", "pid", "roots")
    def toss(s, link, pid, roots):
        p = s.pool(link, pid, "rooted")
        s.has(sorted(roots) == list(p["S"]) and roots[s.i] == p["own"])
        p.update(stage="tossed", roots=roots, lst=H("list", pid, roots))
        return s.owns(p, "toss", 0, p["lst"])

    def owns(s, p, kind, b, label):
        poly = s.whole(s.q(kind, p["pid"], b, p["S"], s.i, s.i, dict(label=label)), s.pub.f)
        p["shown"][kind, b] = dict(body=dict(label=label), poly=poly, zeroed=False)
        return poly

    def summed(s, p, kind, b, label, owners, poly):
        s.has(len(poly) == s.pub.f + 1)
        points = {o: sum(s.point(s.q(kind, p["pid"], b, p["S"], o, s.i, dict(label=label)), s.i)) % Q for o in owners}
        return s.fine("test of the " + kind, at(poly, s.i) == sum(points.values()) % Q) and s.blame[0] != kind, points

    @step("link", "pid", "b", "total?")
    def commit(s, link, pid, b, total=None):
        p = s.pool(link, pid)
        s.has((total is None) != (p["stage"] == "tossed"))
        if p["stage"] == "tossed":
            ok, points = s.summed(p, "toss", 0, p["lst"], p["S"], s.has(total))
            p.update(dict(stage="ready", tr=H("turn", p["lst"], p["d"], total)) if ok else dict(stage="barred", sum=s.fails(link, p, "toss", 0, p["lst"], points)))
        if p["stage"] == "barred":
            s.barred(p["sum"])
        p, x = s.block(link, pid, b, "rooted")
        y = [s.pub.L.nonce(s.net.rng, s.pub.T) for _ in x["t"]]
        w = [(s.pub.L.image(a) + e) % Q for a, e in y]
        x.update(stage="committed", y=[a for a, _ in y], cells=[((u + (u >> 10)) >> 13) % 1024 for u in w], sd=s.fresh(48))
        out = dict(cm=H("commit", pid, b, s.i, x["sd"]), padded=[(c + pad(s.pub, pid, b, s.i, x["sd"], k)) % 1024 for k, c in enumerate(x["cells"])])
        s.disk = deepcopy(s.links)
        return out

    def run(s, p, blocks, stage):
        s.has(1 <= len(blocks) <= 4 and blocks == list(range(blocks[0], blocks[-1] + 1)) and all(p["blocks"].get(b, {}).get("stage") == stage for b in blocks))

    @step("link", "pid", "blocks", "dg")
    def spin(s, link, pid, blocks, dg):
        p = s.pool(link, pid, "ready")
        s.has(s.i in p["S"][:s.pub.f + 1]), s.run(p, blocks, "committed")
        for b in blocks:
            p["blocks"][b].update(stage="labelled", tl=H("spin label", p["tr"], blocks, dg))
        return s.owns(p, "turn", blocks[0], H("spin label", p["tr"], blocks, dg))

    def approved(s, p, ctx, msg):
        if s.chain is not None and (s.chain_kid == s.pub.kid or not s.keeps("kid of the chain")):
            return s.need(own_chain=s.chain.get(ctx) == msg)
        s.has([a for a in s.approvals if a[0] == (s.pub.kid, ctx, msg)] or s.bad)
        s.need(approved_set=any(a[0] == (s.pub.kid, ctx, msg) and a[1] in (None, p["S"]) for a in s.approvals))

    @step("link", "pid", "b", "ctx", "msg", "cms", "cells", "audited", "turn?")
    def reveal(s, link, pid, b, ctx, msg, cms, cells, audited, turn=None):
        p = s.pool(link, pid, "ready")
        s.approved(p, ctx, msg)
        if turn:
            blocks, owner = turn["blocks"], s.i in p["S"][:s.pub.f + 1]
            s.run(p, blocks, "labelled" if owner else "committed")
            tl = H("spin label", p["tr"], blocks, turn["dg"])
            s.has(not owner or all(p["blocks"][a]["tl"] == tl for a in blocks))
            ok, points = s.summed(p, "turn", blocks[0], tl, p["S"][:s.pub.f + 1], turn["total"])
            failed = ok or s.fails(link, p, "turn", blocks[0], tl, points)
            for a in blocks:
                p["blocks"][a].update(dict(stage="turned", tn=H("spin seed", tl, turn["total"])) if ok else dict(stage="barred", sum=failed))
        p, x = s.block(link, pid, b, "turned")
        s.has(cms[s.i] == H("commit", pid, b, s.i, x["sd"]) and rising(audited) and all(0 <= k < len(x["t"]) for k in audited))
        mu = s.pub.L.mu(s.pub.rec["pk"], ctx, msg)
        x.update(stage="bound", mu=mu, cms=cms, sum=cells, audited=audited, ct=H("content", p["tr"], b, mu, cms, cells, x["tn"], audited))
        out = dict(sd=x["sd"], y={k: x["y"][k] % Q for k in audited})
        for k in audited:
            x["y"][k] = x["t"][k] = None
        return out

    @step("link", "pid", "b", "sds")
    def score(s, link, pid, b, sds):
        p, x = s.block(link, pid, b, "bound")
        s.has(all(H("commit", pid, b, j, sds[j]) == x["cms"][j] for j in p["S"]))
        x.update(stage="scored", c=picks(s.pub, pid, b, p["S"], x["tn"], x["mu"], x["sum"], sds, x["audited"]), o={})
        for k, c in x["c"].items():
            n = s.net.truth[pid, b, k, s.i] = x["t"][k] + s.pub.shift(p["tr"], b, k, s.i)
            x["o"][k] = (UNIT * n - sum(val(p["keys"][G], "bit", b, k, s.i) for G in s.pub.inside(p["S"], s.i))) % Q
        return x["o"]

    @step("link", "pid", "b", "k", "mode", "scores?")
    def prove(s, link, pid, b, k, mode, scores=None):
        p, x = s.block(link, pid, b, "scored")
        s.has(k in x["o"] and x["c"][k][0] and mode in ("sign", "audit"))
        o = scores[s.i] if s.bad and scores else x.get("told", x["o"])[k]
        if mode == "sign":
            s.has(sorted(scores) == list(p["S"]) and scores[s.i] == o and (s.bad or s.pub.passes(s.d(link, p)[b][k] + sum(scores.values()))))
        proof = dict(v=x["v"][k], salt=x["salt"][k], leaves=x["leaves"], x=(s.over(p["S"], "late", x["ct"], k, s.i) + (s.fault == "proof")) % Q)
        v = s.pub.brief(pid, b, p["tr"], s.i, x["ct"], k, mode, x["c"][k][0], o, proof)
        x.update(stage="proved", k=k, mode=mode, own=v, scores=scores)
        out = s.show(p, x, "proof", b, v, dict(proof=proof))
        x["g0"] = out.get("g0")
        return out

    @step("link", "pid", "b", "items", "poly")
    def answer(s, link, pid, b, items, poly):
        p, x = s.block(link, pid, b, "proved")
        S, k, mode, f = p["S"], x["k"], x["mode"], s.pub.f
        s.need(each_place=sorted(items) == list(S))
        s.has(len(poly) == f and set(items) <= set(S))
        reads, c, vs = [S[(S.index(s.i) - r) % len(S)] for r in range(1, f + 1)] * (mode == "sign"), x["c"][k][0], {}
        listed = {j: it["o"] if "proof" in it else it["v"]["o"] for j, it in items.items()}
        held = x["scores"] if s.copies and mode == "sign" else listed
        for j, it in items.items():
            first = held[j] if s.keeps("held score first") else listed[j]
            if j == s.i:
                vs[j] = x["own"]
            elif "proof" in it:
                pf = it["proof"]
                s.has(j in reads and H("root", pf["leaves"]) == p["roots"][j][b] and pf["leaves"][k] == H("leaf", pid, b, k, j, pf["salt"], pf["v"]))
                vs[j] = s.pub.brief(pid, b, p["tr"], j, x["ct"], k, mode, c, first, pf, held[j])
            else:
                s.need(whole_proof=j not in reads)
                v = dict(it["v"], o=held[j])
                vs[j] = dict(v, ct=x["ct"], b=b, k=k, mode=mode, i=j, c=c) if s.keeps("listed names") else v
                vs[j]["form"] = H("form", v["gamma"], v["zeta"])
        g0 = {j: x["g0"] if j == s.i and s.keeps("own g0") else it["g0"] for j, it in items.items()}
        seen = {j: listed[j] if j == s.i and not s.keeps("own score first") else v["o"] for j, v in vs.items()}
        s.need(window=mode != "sign" or s.pub.passes(s.d(link, p)[b][k] + sum(seen.values())))
        vw = H("view", x["ct"], k, mode, c, [(s.pub.sm(vs[j]), g0[j]) for j in sorted(vs)])
        qs = {j: s.q("proof", pid, b, S, j, s.i, dict(v=vs[j], g0=g0[j])) for j in vs}
        points = {j: (s.pub.base(q) + sum(s.point(q, s.i)) + (s.fault == "point" and j == S[0])) % Q for j, q in qs.items()}
        if not s.fine("point", at(poly, s.i, True) == sum(coin(vw, j) * y for j, y in points.items()) % Q) or s.blame[0] == "proof":
            p["tested"]["proof", b] = dict(bodies={j: q["body"] for j, q in qs.items()}, points=points)
            return COMPLAINT
        if mode == "audit":
            return dict(passed=True)
        vx, a = H("answer", vw, poly), s.pub.exponent(x["tn"], b, k, s.i)
        masks = {l: vals(s.sg(tuple(sorted((s.i, l))) + ("pair",)), s.pub.L.ny, "mask", vx) for l in S if l != s.i}
        m = (s.pub.L.turn(x["y"][k], a) + s.pub.L.times(c, s.values(link, p)["share"]) + sum(side(s.i, l) * M for l, M in masks.items()) + x.get("shift", 0)) % Q
        x.update(stage="answered", vx=vx, m=m, masks=masks, a=a)
        return dict(m=m)

    @step("link", "pid", "b")
    def enter(s, link, pid, b):
        p, x = s.block(link, pid, b, "answered")
        y, S, vx = x["y"][x["k"]], p["S"], x["vx"]
        e = centred(centre(x["cells"][x["k"]]) - s.pub.L.image(y))
        s.has(s.bad or s.pub.L.short(y, e, len(S)))
        r = [s.pub.entries(s.sg(G), vx, s.i) for G in s.pub.inside(S, s.i)]
        x.update(stage="entered", sent=[(u + sum(m[a] for m in r)) % Q for a, u in enumerate((y, e))])
        out = dict(v=x["sent"], x=(s.over(S, "nonce field", vx, s.i) * s.pub.build + (s.fault == "norm")) % Q)
        return s.show(p, x, "norm", b, norms(s.pub, s.net, S, vx, s.i, out), out)

    @step("link", "pid", "b", "digest")
    def tie(s, link, pid, b, digest):
        p, x = s.block(link, pid, b, "entered")
        S, dl, k = p["S"], H("dispute", x["vx"], digest), x["k"]
        body = dict(vx=x["vx"], dl=dl)
        psi = {l: sum(s.point(s.q("sketch", pid, b, S, *sorted((s.i, l)), body), None)) % Q for l in S if l != s.i}
        psi = {l: (y + x.get("bend", {}).get(l, lambda dl: 0)(dl)) % Q for l, y in psi.items()}
        g1 = s.over(s.pub.all, "cover", dl, s.i)
        x.update(stage="tied", dl=dl)
        p["shown"]["sketch", b] = dict(body=body, values=psi)
        v = ties(s.pub, x["vx"], dl, s.i, S, x["c"][k][0], x["a"], x["sent"], centre(x["cells"][k]), x["m"], psi, g1)
        return s.show(p, x, "tie", b, v, dict(psi=psi, g1=g1))

    def tests(s, link, pid, b, S, todo, made):
        for kind, j, v, g0, poly in todo:
            q = s.q(kind, pid, b, S, j, s.i, dict(v=v, g0=g0), at(poly, s.i, True))
            s.has(len(poly) == s.pub.f * (1 + (kind == "tie")))
            if s.blame == (kind, j) or not s.bad and (s.pub.base(q) + sum(s.point(q, s.i))) % Q != q["a"]:
                return dict(kind=kind, owner=j, claim=s.end(link, q, made))
        return dict(passed=True)

    @step("link", "pid", "b", "items")
    def check(s, link, pid, b, items):
        p, x = s.block(link, pid, b, "tied")
        S, todo = p["S"], []
        s.has(sorted(items) == [j for j in S if j != s.i])
        if not s.keeps("R3 leaves the ends"):
            p["shown"].pop(("sketch", b))
        for j, it in items.items():
            n, t = it["norm"], dict(vx=x["vx"], dl=x["dl"], i=j, S=S, c=x["c"][x["k"]][0], a=s.pub.exponent(x["tn"], b, x["k"], j))
            form = s.pub.norm_form(n["v"]["zeta"]) if s.keeps("digest in R1") else n["v"]["form"]
            todo += [("norm", j, dict(n["v"], vx=x["vx"], i=j, form=form), n["g0"], n["poly"])]
            todo += [("tie", j, dict(it["tie"]["v"], **(t if s.keeps("names in R3") else {})), it["tie"]["g0"], it["tie"]["poly"])]
        return s.tests(link, pid, b, S, todo, p["made"])

    @step("link", "kid", "pid", "b", "S", "items")
    def look(s, link, kid, pid, b, S, items):
        L = s.L(link)
        s.has(kid == s.pub.kid and len(S) == s.pub.T and rising(S) and s.i not in S and set(S) <= set(s.pub.all) and sorted(items) == list(S))
        if L["look"] in L["ends"] and not s.keeps("replaces the open test"):
            raise Refused("bound")
        L["ends"].pop(L["look"], None)
        out = s.tests(link, pid, b, S, [("tie", j, dict(it["v"], i=j, S=S), it["g0"], it["poly"]) for j, it in items.items()], set())
        L["look"] = s.key_of(pid, "tie", b, out["owner"], s.i) if "owner" in out else None
        return out

    @step("link", "pid", "kind", "b", "polys")
    def singles(s, link, pid, kind, b, polys):
        p = s.pool(link, pid)
        t = s.has(p["tested"].pop((kind, b), None))
        for o in sorted(polys):
            a = at(polys[o], s.i, kind == "proof")
            if o != s.i and (o == s.blame[1] if s.bad else a != t["points"][o]):
                return dict(owner=o, claim=s.end(link, s.q(kind, pid, b, p["S"], o, s.i, t["bodies"][o] if kind == "proof" else dict(label=t["label"]), a), p["made"]))

    def key_of(s, pid, kind, b, p, j): return (pid if s.keeps("pid in the name of an end") else None, kind, b, p, j)

    def end(s, link, q, made):
        """Each claim: (E1), (E6), one end for each name, and the bound."""
        L, name, pair, rec = s.L(link), s.key_of(q["pid"], q["kind"], q["b"], q["p"], q["j"]), tuple(sorted((q["p"], q["j"]))), s.pub.rec
        s.has(s.pub.valid(q, s.keeps("group of a pool key")) and (s.bad or (q["pid"], *name) not in made))
        unit = lambda q: (q["pid"], q["b"], {"toss": 0, "key": 0, "turn": 1}.get(q["kind"], 2))
        if sum(unit(e["q"]) == unit(q) for e in L["ends"].values()) >= s.pub.N:
            raise Refused("bound")
        tree, terms, key = levels(rec["sid"], pair, leaf_hashes(rec["sid"], s.store, pair, s.pub.groups)), s.point(q, q["j"]), q["kind"] == "key"
        total, owner = terms[0] if key else (s.pub.base(q) + sum(terms)) % Q, s.i == q["p"]
        s.need(second_computation=tree[-1][0] == rec["roots"][pair] and (total == q["a"]) == owner)
        if s.bad and (total == q["a"]) != owner and s.fault != "plain":  # a liar moves one term
            terms[s.spot] = (q["a"] if owner else H(total)) if key else (terms[s.spot] + (q["a"] - total if owner else 1)) % Q
        made.add((q["pid"], *name))
        L["ends"][name] = dict(q=q, D=s.digest(q), terms=terms, tree=tree, gate=owner, range=None, asked=[])
        return s.net.sign(s.store["claim"], *claim(q, s.digest(q), s.i))

    @step("link", "pid", "kind", "b", "p", "a", "group?")
    def differ(s, link, pid, kind, b, p, a, group=None):
        x = s.pool(link, pid)
        s.has(kind == "key" and x["stage"] == "dead" and b == 0 or kind == "sketch" and (kind, b) in x["shown"])
        return s.end(link, s.q(kind, pid, b, x["S"], p, s.i, dict(group=group) if kind == "key" else x["shown"][kind, b]["body"], a), x["made"])

    def sent(s, x, kind, b, j, group):
        if kind == "key":
            s.has(x["stage"] == "dead" and b == 0)
            return s.q(kind, x["pid"], b, x["S"], s.i, j, dict(group=group), s.has(x["told"].get(group if group != "pair" else tuple(sorted((s.i, j))) + ("pair",))))
        shown = s.has(x["shown"].get((kind, b)))
        return s.q(kind, x["pid"], b, x["S"], s.i, j, shown["body"], s.has(shown["values"].get(j)) if kind == "sketch" else at(shown["poly"], j, shown["zeroed"]))

    @step("link", "pid", "kind", "b", "j", "complaint", "group?")
    def own(s, link, pid, kind, b, j, complaint, group=None):
        x = s.pool(link, pid)
        q = s.sent(x, kind, b, j, group)
        s.need(complaint_at_the_owner=s.net.valid(s.pub.desc["claims"].get(j), complaint, *claim(q, s.digest(q), j)))
        return s.end(link, q, x["made"])

    def at_end(s, link, end):
        pid, kind, b, p, j = end
        ends, name = s.L(link)["ends"], s.key_of(*end)
        if name not in ends and p == s.i and not s.keeps("a gate for each end") and any(e[:4] == name[:4] for e in ends):
            s.end(link, s.sent(s.pool(link, pid), kind, b, j, None), set())
        return s.has(ends.get(name))

    @step("link", "end", "claim_")
    def gate(s, link, end, claim_):
        e = s.at_end(link, end)
        q = e["q"]
        s.has(not e["gate"])
        del s.L(link)["ends"][s.key_of(*end)]
        s.need(claim_at_the_other_end=s.net.valid(s.pub.desc["claims"][q["p"]], claim_, *claim(q, e["D"], q["p"])))
        s.L(link)["ends"][s.key_of(*end)] = dict(e, gate=True)
        return True

    def part(s, e, n, one): return (lambda x: s.has((x[1] - x[0] == 1) == one) and x)(s.has(n in range(len(parts(*e["range"])))) and parts(*e["range"])[n])

    @step("link", "end", "part?", "round_?")
    def sums(s, link, end, part=None, round_=None):
        e = s.at_end(link, end)
        s.has(e["gate"] and (part is None) == (e["range"] is None) and (round_, part) not in e["asked"])  # a message of one name is delivered once (section 6.2)
        s.need(round_of_a_halving=round_ == (len(e["asked"]) or None))
        first = part is None
        e["asked"].append((round_, part))
        del s.L(link)["ends"][s.key_of(*end)]
        lo, hi = e["range"] = (0, len(e["terms"])) if first else s.part(e, part, False)
        s.L(link)["ends"][s.key_of(*end)] = e
        out = dict(sums=[e["terms"][a] if z - a == 1 else sum(e["terms"][a:z]) % Q for a, z in parts(lo, hi)])
        if first and s.i == e["q"]["j"]:
            out["value"] = e["terms"][0] if e["q"]["kind"] == "key" else (s.pub.base(e["q"]) + sum(e["terms"])) % Q
        return out

    @step("link", "end", "part")
    def opens(s, link, end, part):
        e = s.at_end(link, end)
        s.has(e["gate"] and e["range"])
        del s.L(link)["ends"][s.key_of(*end)]
        q, n = e["q"], s.part(e, part, True)[0]
        pair, name, sid = tuple(sorted((q["p"], q["j"]))), s.pub.leaves(q)[n], s.pub.rec["sid"]
        place = s.pub.places(*pair).index(name) if name in s.pub.places(*pair) else 0
        leaf, path = secret_of(sid, s.store, pair, name), [x[place >> h ^ 1] for h, x in enumerate(e["tree"][:-1])]
        s.need(own_path=climb(sid, pair, anchor(sid, pair, name, leaf), place, path) == s.pub.rec["roots"][pair])  # (E7)
        last = claim(q, e["D"], s.i, "last", n if s.keeps("place in the last claim") else None, e["terms"][n])
        return dict(leaf=leaf, path=path, last=s.net.sign(s.store["claim"], *last))

    @step("link", "pid")
    def keys(s, link, pid):
        p = s.pool(link, pid)
        s.need(not_once_shown=p["stage"] != "tossed", not_after_the_sum=p["stage"] in ("coins", "failed", "rooted", "tossed"))
        if s.keeps("marks dead"):
            p.update(stage="dead", blocks={})
        p["told"] = p["keys"] | p.get("false", {})
        return dict(keys={G: v for G, v in p["told"].items() if holder(p["S"], G) == s.i}, root=H("key tree", pid, s.i, p["told"]))

    @step("link", "pid")
    def below(s, link, pid):
        p = s.pool(link, pid, "dead")
        s.has(not p.get("asked"))
        p["asked"] = True
        return p["told"]

    @step("link", "pid", "b")
    def close(s, link, pid, b):
        L = s.L(link)
        s.pool(link, pid)
        for p in [L["pools"][pid]] if s.keeps("close in its pool") or b is None else list(L["pools"].values()):
            gone = lambda kind, a: b is None or a == b and kind not in ("toss", "key")
            p.update({part: {e: v for e, v in p[part].items() if not gone(*e)} for part in ("shown", "tested")})
            L["ends"] = {e: v for e, v in L["ends"].items() if v["q"]["pid"] != p["pid"] or not gone(*e[1:3]) or e == L["look"]}
            if b is None:
                del L["pools"][pid]
            elif b in p["blocks"]:
                tn, p["blocks"][b] = p["blocks"][b].get("tn"), dict(stage="closed")
                for x in p["blocks"].values():
                    if tn and x.get("tn") == tn and not s.keeps("close keeps the turn"):
                        x["stage"] = "closed"
        return True
