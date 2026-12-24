"""The rounds of a batch and the steps after the message, for engine_slots_wires.py."""
from _engine_slots_wires_parties import *


def lanes(ok, e, k): return ok and len(e) == k and all(0 <= v < 8 for v in e)
def weights(s, b):
    al, be = coins(b["g"], "alpha", 400), coins(b["g"], "beta", 40)
    flat = not s.keeps("C15 weights by slot")
    return lambda row, t, i: km(al[row], be[i if flat else 5 * t + i])


class Preparer(Holder):
    @step("r", "pub", "priv")
    def reply(s, r, pub, priv):
        b = s.b
        s.base(b is not None and b["r"] == r)
        L, req, k, P, j = b["L"], b["req"], s.prof["k"], b["L"].P, s.j
        n, one, w, f = req["attempts"], lambda x, t: b["pt"][x, t][0], b["w"], s.prof["f"]
        D, J = f + k - 1, [v & 7 for v in flow(k, "J", b["rid"])]
        if r == 3:
            dom = {x[0]: x[3] for x in b["src"]}
            pick = lambda name: s.keeps("C10 words") or not dom[name]
            s.base(priv == s.sums(P, "echo", 1, b["g"], words=lambda l: [b["first"][x[0]] for x in b["src"] if x[1] == l and pick(x[0])]))
        if r == 4:
            s.base(len(pub["pts"]) == len(P) and pub["pts"][j] == b["y"] and priv == s.sums(P, "list", 1, b["g"], words=lambda l: pub["pts"][l]))
            s.stop(C11_degree=lambda: fit(L.xs, [pub["pts"][l] for l in P], D, kread))
        if r == 8:
            s.base(priv == s.sums(P, "echo", 2, b["g"]))
        if r == 9:
            return s.verdict(pub, priv)
        count = {2: 2 * n, 3: n, 5: n * (s.prof["exit"] == "unpack")}.get(r, 0)
        s.stop(C14_form=lambda: len(pub.get("el", ())) == count and all(lanes(True, e, k) for e in pub.get("el", ())) and (r != 5 or len(pub["kept"]) == len(req["blocks"])))
        if r in (6, 7):
            s.base(len(pub["lv"]) == 6)
        s.base(r != 2 or pub["notes"][j] == b["note"])
        b["g"] = H("chain", r, b["g"], pub if s.keeps("C14 chain") else {x: v for x, v in pub.items() if x != "el"})
        b["r"] = r + 1
        e = [[v & 7 for v in x] + [0] * (k - len(x)) for x in pub.get("el", ())] + [[0] * k] * count
        if r == 2:
            b["first"], b["g2"] = b["took"], b["g"]
            for t in range(n):
                w["c1", t], w["c2", t] = one("m1", t) ^ L.spread(j, e[2 * t]), one(s.second(), t) ^ L.spread(j, e[2 * t + 1])
            win, told, dom = req["win"], b["told"], {x[0]: x[3] for x in b["src"]}
            val = [OUT[EM[L.over(win, j, u)][EM[one("a", t)][w["c2", t]]]] & J[u] ^ OUT[EM[L.over(win, j, u)][w["c1", t] ^ one("b2", t) ^ one("m3", t)]] for t in range(n) for u in range(k)] if j in win else []
            return dict(val=s.padded(win, val, 7, "val"), mac=s.macs(P, "echo", 1, b["g"], words=lambda v: [told[x][v] for x in told if s.keeps("C10 words") or not dom[x]]))
        if r == 3:
            for t in range(n):
                w["W", t] = one("m3", t) ^ L.spread(j, e[t])
            al, be, y, at_ = coins(b["g2"], "form a", 400), coins(b["g2"], "form b", 2), whole(b["pt"]["blind",]), 0
            for name, owner, d, dom, m in b["src"]:
                up = d < D and s.keeps("C11 raised low entry" if name[0] == "r" else "C11 raised single entry")
                for v in b["pt"][name] if name[0] != "blind" else ():
                    y ^= ke(v, km(al[at_], be[0])) ^ (ke(EM[eprod([L.x[j]] * (D - d))][v], km(al[at_], be[1])) if up else 0)
                    at_ += 1
            b["y"] = y
            return dict(pt=b["y"], mac=s.macs(P, "list", 1, b["g"], words=lambda v: b["y"]))
        if r == 4:
            el = [w["W", t] ^ xs(EM[L.lam[j][u]][b["pt"]["u", t, u][0]] for u in range(k)) for t in range(n)] if s.prof["exit"] == "unpack" else []
            lin, tw, mu = req["lin"], P, lambda i, u: b["pt"]["v", i, u][0]
            if b["elements"]:
                kept = s.covered([s.wires[x[0]] ^ xs(EM[L.lam[j][u]][mu(i, u)] for u in range(k)) for i, x in enumerate(b["where"])], len(el))
            else:
                kept = s.padded(lin, [OUT[EM[L.over(lin, j, x[1])][s.wires[x[0]]] ^ EM[L.over(lin, j, 0)][mu(i, 0)]] & x[2] for i, x in enumerate(b["where"])] if j in lin else [], 7, "kept")
            tags = [xs(ke(EM[L.over(tw, j, u)][w["W", t]], s.lasting[v]) for u in s.tagged()) ^ ke(L.over(tw, j, z[1]), whole(b["pt"][z[0]]))
                    for t in range(n) for v in req["S"] for z in [s.mask_of(b, t, v)]] if s.prof["tags"] and j in tw else []
            return dict(el=s.covered(el), kept=kept, tags=s.padded(tw, tags, ORD, "tag"))
        if r == 5:
            b["tau"] = priv
            for t in range(n * (s.prof["exit"] == "unpack")):
                w["out", t] = [b["pt"]["u", t, u][0] ^ IN[e[t][u]] for u in range(k)]
            for i, (x, v) in enumerate(zip(b["where"], pub["kept"])):      # single wires by slot: one in slot 1 by values, and one in each slot by elements
                w["blk", i] = {u: b["pt"]["v", i, u][0] ^ IN[v[u] & 7] for u in range(k)} if b["elements"] else {0: b["pt"]["v", i, 0][0] ^ IN[v & x[2]]}
            s.rows(J)
        else:
            if r in (6, 7):
                z = coins(b["g"], "level", 1)[0]
                s.base(z > 6)
                l4, l7, m = lag(4, z), lag(7, z), len(b["Y"]) // 4
                b["Xb"], b["Xh"], b["Y"], b["bare"] = (fold(b[x], l4, m) for x in ("Xb", "Xh", "Y", "bare"))
                b["l0"], b["l4"] = km(l7[0], b.get("l0", 1)), b.get("l4", []) + [l4]
                b["Z"] = km(l7[0], b["Z"]) ^ xs(km(l7[i] ^ (l7[0] if i < 4 else 0), whole(b["pt"]["lv", r - 6, i]) ^ pub["lv"][i - 1]) for i in range(1, 7))
            if r == 7:
                return dict(mac=s.macs(P, "echo", 2, b["g"]))
            if r == 8:
                low = le(L.zs[j], tensor(b["pt"]["r",])) if s.keeps("C17 low mask") else ZERO
                b["list"] = (ladd(b["Xh"][0], low), b["Y"][0], b["Z"])
                return dict(pts=b["list"], mac=s.macs(P, "list", 2, b["g"], words=lambda v: b["list"]))
        m = len(b["Y"]) // 4
        return dict(lv=s.padded(P, [trace(lsum(map(lmul, fold(b["Xb"], SMALL[i], m), fold(b["Y"], SMALL[i], m)))) ^ ke(L.L[j][0], whole(b["pt"]["lv", r - 5, i])) for i in range(1, 7)], ORD, "level"))

    def mask_of(s, b, t, v):
        g, slot = divmod(b["req"]["S"].index(v), s.prof["k"])
        return ("z", t if s.keeps("D9 a mask for each tag") else 0, g), slot

    def rows(s, J):
        b, k, j, row = s.b, s.prof["k"], s.j, iter(range(400))
        L, w, om, one = b["L"], b["w"], weights(s, b), lambda x, t: b["pt"][x, t][0]
        Om = lambda on, fac=lambda u: 7: (lambda a: [lsum(ltensor(om(a, u, i), THETA[i]) for i in range(3) if on and fac(u) >> i & 1) for u in range(k)], next(row))
        only = lambda u, O: [O[u] if x == u else ZERO for x in range(k)]
        prod, lin, b["om"] = [], [], om
        for t in range(b["req"]["attempts"]):
            (f1, a1), (f2, a2), (f3, a3) = Om(s.keeps("C15 row by elements")), Om(s.keeps("C15 row by elements")), Om(s.keeps("C15 row by values"))
            prod += [(f1(a1), one("a", t), one("b", t)), (f2(a2), one("a", t), one("b2", t)), (Om(s.keeps("C15 row by values"), lambda u: J[u])[0](a3), one("a", t), w["c2", t])]
            lin += [(f1(a1), w["c1", t]), (f2(a2), w["c2", t]), (f3(a3), w["c1", t] ^ one("b2", t) ^ w["W", t])]
            if ("out", t) in w:
                f4, a4 = Om(s.keeps("C15 row of the unpacking"))
                lin += [(f4(a4), w["W", t])] + [(only(u, f4(a4)), w["out", t][u]) for u in range(k)]
        for i, x in enumerate(b["where"]):
            f5, a5 = Om(True, lambda u: 7 if b["elements"] else x[2])
            O = f5(a5)
            lin += [(O if b["elements"] else only(x[1], O), s.wires[x[0]])] + [(only(u, O if b["elements"] else [O[x[1]]] * k), v) for u, v in w["blk", i].items()]
        each = s.keeps("C15 domain in each slot")
        for name, owner, d, dom, n in b["src"]:
            if dom:
                a = next(row)
                lin.append(([lsum(ltensor(om(a, u, i), OFF[i]) for i in range(2)) if u in (dom if each else dom[:1]) else ZERO for u in range(k)], b["pt"][name][0]))
        term = lambda M_, O, x: le(x, lsum(le(M_[u], O[u]) for u in range(k)))
        side = lambda M_, x0: ([term(M_, O, x) for O, x, _ in prod] + [lsum(term(M_, O, x) for O, x in lin), le(xs(M_), x0)] + [ZERO] * 16)[:16]
        x0 = tensor(b["pt"]["x0",])
        b["Xb"], b["Xh"], b["bare"], b["Z"], b["g5"] = side(L.L[j], x0), side(L.lam[j], x0), side(L.lam[j], ZERO), 0, b["g"]
        b["Y"] = ([ltensor(1, y) for _, _, y in prod] + [ONE, ZERO, tensor(b["pt"]["y0",])] + [ZERO] * 16)[:16]

    def verdict(s, pub, priv):
        b, p = s.b, s.prof
        L, P, req, f, k, j = b["L"], b["L"].P, b["req"], p["f"], p["k"], s.j
        D, pts = f + k - 1, pub["pts"]
        X, Y, Z = ([pts[l][i] for l in P] for i in range(3))
        top = min(D + k, len(P))
        s.base(len(pts) == len(P) and b["tau"] is not None)
        s.stop(C17_own_points=pts[j] == b["list"], C17_MACs=lambda: priv == s.sums(P, "list", 2, b["g"], words=lambda l: pts[l]), C17_degree_of_X=lambda: fit(L.xs, X, D + k - 1, lread),
               C17_degree_of_Y=lambda: fit(L.xs, Y, D, lread), C17_degree_of_Z=lambda: fit(L.xs, Z, f, kread),
               C17_sum_of_traces=lambda: xs(trace(lmul(lread(a, L.xs[:top], X[:top]), lread(a, L.xs[:D + 1], Y[:D + 1]))) for a in L.a) == kread(L.a[0], L.xs[:f + 1], Z[:f + 1]))
        b["r"], b["passed"] = 10, True
        if req["kind"] == "key":
            s.kid, s.lasting = H("kid", b["g"]), {v: whole(b["pt"]["K", v]) for v in P}
            s.own = [whole([e[u] for e in b["vals"]["K", j]]) for u in range(k)]
        if p["shared"]:
            for t in range(req["attempts"]):
                s.wires[b["g"], t], s.shape[b["g"], t] = b["w"]["W", t], D
                cut = (1, 6) if p["shared"] == "lanes" else (7,)      # blocks by slot, or by slot and lanes
                s.blocks |= {(b["g"], t, u + k * i): ((b["g"], t), u, x) for u in range(k) for i, x in enumerate(cut)}
        return s.hand_off(b, req["S"])

    def tagged(s): return range(s.prof["k"] if s.keeps("D9 all slots") else 1)

    def hand_off(s, b, S):
        """The member of the panel sends delta, and the signer forms its shares."""
        p, j = s.prof, s.j
        L, panel, n = b["L"], b["panel"], b["req"]["attempts"]
        if p["shared"] or not n:
            if j in b["req"]["S"] and not b.get("handed"):
                s.held[b["rid"]] = dict(g=b["g"], S=b["req"]["S"], L=L, blocks={i: (x, b["w"]["blk", i]) for i, x in enumerate(b["where"])})
            b["handed"] = True
            return dict(delta={})
        outs = {} if p["exit"] == "unpack" else {("W", t): UP[b["w"]["W", t]] for t in range(n)} | {x[0]: whole(b["pt"][x[0]]) for x in b["src"] if x[0][0] == "z"}
        seed, at_ = s.fresh() if s.keeps("D12 fresh bytes") else bytes(32), s.keeps("D11 position")
        point = (lambda v: v & 31) if s.keeps("D11 whole points") else (lambda v: IN[v & 7])
        cut = lambda name, v: UP[point(v)] if name[0] == "W" else v
        st = lambda a, i, name: cut(name, int.from_bytes(flow(3, seed, name), "little") & ORD if a == i else s.num(a + i - j, "hand", b["rid"], a, i, name if at_ else name[0]))
        if j in b["req"]["S"] and not b.get("handed"):
            s.held[b["rid"]] = dict(exit=p["exit"], tags=p["tags"], g=b["g"], S=b["req"]["S"], L=L, tau=b["tau"], out={t: b["w"].get(("out", t)) for t in range(n)}, open=set(range(n)), pts=outs,
                                    mask={(t, v): s.mask_of(b, t, v) for t in range(n) for v in b["req"]["S"]}, share={x: [xs(ke(L.over(panel, a, u), st(a, j, x)) for a in panel) for u in range(p["k"])] for x in outs})
        b["handed"] = True
        return dict(delta={x: v ^ xs(st(j, i, x) for i in S) for x, v in outs.items()} if j in panel else {})

    @step("S")
    def hand_again(s, S):
        """No table lists this step. Under all rules it sends nothing."""
        b = s.last
        s.base(b["r"] > 3)
        s.need(D11_once=not b.get("handed"), D11_own_pass=s.j not in b["panel"] or bool(b.get("passed")), D13_own_pass=s.j not in b["req"]["S"] or bool(b.get("passed")))
        return s.hand_off(b, b["req"]["S"] if s.keeps("D11 S") else S)


SMALL = {i: lag(4, i) for i in range(7)}
DOWN = {v: e for e, v in enumerate(UP)}


class Signer(Preparer):
    approved = ()

    @step("rid", "t", "msg", "copy")
    def top(s, rid, t, msg, copy):
        h, j, k = s.held.get(rid), s.j, s.prof["k"]
        s.base(h is not None and t in h["open"] and msg in s.approved)
        h["open"].discard(t)
        S, L, d = h["S"], h["L"], H("d1", h["g"], t, msg)
        h["at", t] = d
        wire = t if s.keeps("D14 wire of the attempt") else copy.get("wire", t)
        h["tags", t] = h["tags"] if s.keeps("D14 exit") else copy.get("tags", h["tags"])
        if h["exit"] == "unpack":
            return dict(bits=[OUT[EM[L.over(S, j, u)][h["out"][wire][u]]] ^ s.pad(S, "top", d, u) & 7 for u in range(k)])
        mask = lambda v: h["mask"][t, v] if s.keeps("D14 slot of the mask") else copy.get("mask", {}).get(v, h["mask"][t, v])
        part = lambda z: h["share"][z[0]][z[1]] if s.keeps("D14 no point of a packed wire") else ke(L.over(S, j, z[1]), h["pts"][z[0]])
        h["mine", t] = part(h["mask"][t, j]) ^ s.pad(S, "tag", d, j) if h["tags"] else 0
        return dict(bits=[OUT[DOWN[h["share"]["W", wire][u]]] ^ s.pad(S, "top", d, u) & 7 for u in range(k)],
                    tags={v: part(mask(v)) ^ s.pad(S, "tag", d, v) for v in S if h["tags"] and (v != j or not s.keeps("D16 own share stays"))})

    @step("rid", "i", "msg", "copy")
    def show(s, rid, i, msg, copy):
        """The value of a block that a later batch has kept on single wires opens. This stands for the steps of the ring form. Slot and lanes come from memory, and all others are fill, which does not open."""
        h = s.held.get(rid)
        s.base(h is not None and i in h["blocks"] and msg in s.approved)
        (_, slot, lanes_), wires = h["blocks"].pop(i)
        all_, d = not s.keeps("D14 slot and lanes of a block") and copy.get("all"), H("show", h["g"], i, msg)
        return {u: (OUT[EM[h["L"].over(h["S"], s.j, u)][v]] ^ s.pad(h["S"], "show", d, u)) & (7 if all_ else lanes_) for u, v in wires.items() if all_ or u == slot or len(wires) == 1}

    @step("rid", "t", "top", "sum")
    def check(s, rid, t, top, sum):
        h, k = s.held.get(rid), s.prof["k"]
        s.base(h is not None and ("at", t) in h and lanes(True, top, k))
        d = h.pop(("at", t))
        if h["exit"] == "unpack":
            h["mac", t] = H("d2", d, top), top
            return s.macs(h["S"], "step 8", h["mac", t][0])
        try:
            s.need(D16_tag=lambda: not h["tags", t] or h["tau"][t] ^ sum ^ h["mine", t] == xs(ke(IN[top[u]], s.own[u]) for u in s.tagged()))
        except Refused:
            del s.held[rid]
            raise
        s.accepted[rid, t] = top
        return True

    @step("rid", "t", "macs")
    def points(s, rid, t, macs):
        h, k, j = s.held.get(rid), s.prof["k"], s.j
        s.base(h is not None and ("mac", t) in h)
        d, top = h.pop(("mac", t))
        s.need(D17_MACs_first=all(macs.get(l) == s.F(l, 32, "step 8", d, l, j, 0) for l in h["S"] if l != j))
        chi = coins(d, "chi", k) if s.keeps("D17 a weight for each slot") else coins(d, "chi", 1) * k
        v = xs(ke(EM[h["out"][t][u] ^ IN[top[u]]][EI[h["L"].x[j] ^ h["L"].a[u]]], chi[u]) for u in range(k))
        h["val", t], h["d"] = (d, top, v), d
        return dict(val=v, mac=s.macs(h["S"], "step 8 points", d, words=lambda l: v))

    @step("rid", "t", "vals", "macs")
    def finish(s, rid, t, vals, macs):
        h, j = s.held.get(rid), s.j
        s.base(h is not None and ("val", t) in h and sorted(vals) == sorted(h["S"]))
        (d, top, v), S = h.pop(("val", t)), h["S"]
        s.need(D17_own_value=vals[j] == v, D17_MACs_on_values=all(macs.get(l) == s.F(l, 32, "step 8 points", d, l, j, vals[l]) for l in S if l != j),
               D17_degree=lambda: fit([h["L"].x[l] for l in S], [vals[l] for l in S], s.prof["f"] - 1, kread))
        s.base(fit([h["L"].x[l] for l in S], [vals[l] for l in S], s.prof["f"], kread))
        s.accepted[rid, t] = top
        return True
