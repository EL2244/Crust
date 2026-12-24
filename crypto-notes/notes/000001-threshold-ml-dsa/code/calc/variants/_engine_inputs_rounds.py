"""The rounds of a batch and the link, at a holder (Table D, rows D3 to D12), for large_engine_inputs.py."""
from _engine_inputs_parties import *

chis = lambda rid, view: [int.from_bytes(H("coin", rid, 1, view["coin", 1], u)[:16], "little") % ORDER for u in range(SUMS[2])]
lam = lambda rid, coin, i: RINGS["F"].rnd((SUMS[2], 8), "coin", rid, 0, coin, i)


def leaves(pr, rid, view, p):
    """The factors w^eta + 1 and the places of the leaves of dealer p, and the root w^y. All are public."""
    key = H("leaves", rid, p, pr.pf["power"], pr.pf["kb"], view["coin", 0], view["coin", 1], view["e", p])
    if key not in MEMO:
        (m, w, t, _), kb, eta, where, chi = SUMS, pr.pf["kb"], [], [], chis(rid, view)
        for i, tie in enumerate(pr.ties):
            for _, bits, wt, fac in [x for x in tie["numbers"] if x[0] == p]:
                for v in range(8):
                    a = sum(c * (int(l) * fac % m) for c, l in zip(chi, lam(rid, view["coin", 0], i)[:, v]))
                    eta += [a * u % ORDER for u in wt]; where += [(x, 0, v) for x in bits]
        for x, wt, c in ((("N", p), [1 << u for u in range(w)], 1), (("k", p), [1 << u for u in range(kb)], m)):
            eta += [-chi[u // len(wt)] * c * wt[u % len(wt)] % ORDER for u in range(t * len(wt))]; where += [(x, u // 8, u % 8) for u in range(t * len(wt))]
        power = lambda ns: gpow([n * pr.pf["power"] % ORDER for n in ns])      # w is this power of a generator
        MEMO[key] = KK.add(power(eta), KK.one), where, power([sum(c * (int(a) - m) for c, a in zip(chi, view["e", p]))])[0]
    return MEMO[key]


def walk(depth, root, g, p, part, K=2):
    """The steps of a tree. part(at, k, i, u, s) gives the listed pair. Gives the rows A B = c, the last claim and its point."""
    c, cc, u, h, at, rows = [], root, [], g, 0, []
    for k in range(depth):
        pt = []
        for i in range(k + 1):
            e = part(at, k, i, u, pt); h = H("link", g, p, at, h, e); z = KK.rnd((), "tree coin", h)
            a, b = (2 * (at // K), at % K), (2 * (at // K) + 1, at % K); at += 1
            if i < k:
                f1, f2 = KK.add(u[i], z), KK.add(u[i], KK.lm(z, z)); pt.append(z)
                c += [(f1, *a), (f2, *b)]; cc = KK.add(cc, KK.add(KK.lm(f1, e[0]), KK.lm(f2, e[1])))
            else:
                rows.append(((a, b), [(e[1], *a), (e[0], *b)] + c, KK.add(KK.lm(e[0], e[1]), cc)))
                f1 = KK.add(z, KK.one); c, cc, u = [(f1, *a), (z, *b)], KK.add(KK.lm(f1, e[0]), KK.lm(z, e[1])), pt + [z]
    return rows, c, cc, u


class Sender(Holder):
    def form(s, b, r, terms):
        """A form by elements, at the point of this party."""
        pr, R = b["pr"], b["pr"].pf.ring(r); g = pr.pf.G(r)
        pro = lambda x, y: s.pt(b, x)[0] % R.mod if y is None else R.mul(s.pt(b, x)[0] % R.mod, s.pt(b, y)[0] % R.mod)
        return sum(pro(x, y) if c is None else R.mul(pr.pf.In(r, coef(b["view"], pr, c, r, g.V) @ g.inn)[0, s.j], pro(x, y)) for c, x, y, _ in terms) % R.mod

    def term(s, b, pl):
        pr, r = b["pr"], pl["ring"]; pf, R = pr.pf, RINGS[r]
        cover = lambda at: b["pool"][at[:2]][at[2], -1]
        if pl["kind"] == "lift":
            a = pr.w["rho", pl["name"]].get("at"); rho = b["pt"]["rho", pl["name"]][0]
            bits = (s.form(b, "E", pl["terms"]) + b["pool"]["E", ("aimed",)][a[2], 0]) % 2 if pl["terms"] else None
            return bits, (R.mul(rho, rho) + rho - cover(pl["at"])) % (1 << (pl["m"] if s.on("a square modulo its power") else N4))
        if pl["panel"] is None: return (s.form(b, r, pl["terms"]) - cover(pl["at"])) % R.mod
        L = pf.over(r, pl["panel"])[:, list(pl["panel"]).index(s.j)]
        read = lambda U, z: np.einsum("vsw,sw->v", U, R.mul(L, z[None] % R.mod))
        out = sum(read(U, s.pt(b, x)[0] if y is None else R.mul(s.pt(b, x)[0] % R.mod, s.pt(b, y)[0] % R.mod)) * coef(b["view"], pr, c, r, len(U)) for c, x, y, U in pl["terms"])
        if pl["kind"] in ("keep", "loose"):
            x = pl["mask"] or pl["new"][0]; w = pr.w[x]
            out = out - read(pf.dual(r, w["dom"] if pl["kind"] == "keep" else "whole", w["single"])[pl["pos"]], (b["pt"] if pl["mask"] else b["draft"])[x][0])
        if pl["kind"] == "sum": out = out + s.do(pl["name"], b, pl["fn"](s.env(b, pl["reads"])))
        out = np.atleast_1d(out)
        return (out + s.pads(b, r, out.shape, pl["name"], pl["panel"])) % R.mod

    def send(s, b, rnd):
        pr, out = b["pr"], dict(macs=s.macs(b, "echo 1") if rnd == 2 else None, terms={}, pub={}, late={})
        for pl in [x for x in pr.places if x["rnd"] == rnd]:
            x = pl["name"]
            if "owner" not in pl and (pl["panel"] is None or s.j in pl["panel"]):
                out["terms"][x] = s.term(b, pl)
            elif pl.get("owner") == s.j:
                v = np.atleast_2d(s.do(x, b, pl["fn"](s.env(b, pl["reads"]))))
                if pl["kind"] == "note":
                    out["pub"][x] = v[0]
                    continue
                w = pr.w[pl["new"][0]]; n = count(pr, s.on, pl, pl["new"][0]); mask = b["own"][w["mask"]]
                b["own"][x], e = v, s.do(("list", x), b, (np.resize(v, (w["n"], n)) - (mask[:, pl["pos"]] if n == len(pl["pos"]) else mask)) % RINGS[w["ring"]].mod)
                out["pub" if pl["kind"] == "list" else "late"][x] = e
                if pl["kind"] == "late": s.mine(b, x, w["mask"], (put(pr, s.on, pl, e, x) + b.get(("add", w["mask"]), 0)) % RINGS[w["ring"]].mod)
        if pr.ties: s.link(b, rnd - pr.r1, out)
        b["sent"] = out["pub"]
        return out

    def link(s, b, i, out):
        pr, d, (m, w, t, _), kb = b["pr"], b["pr"].dealers.get(s.j), SUMS, b["pr"].pf["kb"]
        panel = tuple(pr.opt.get("coin panel", range(pr.pf.M)))
        if i in (1, 3) and "one coin" in pr.opt:
            at = pr.opt["coin cover"]; out["terms"]["coin", i // 2] = (b["pt"]["coin", 0] + b["pool"][at[:2]][at[2] + 9 * (i // 2):at[2] + 9 * (i // 2) + 9, 0]) % 2
        elif i in (1, 3) and s.j in panel:
            out["terms"]["coin", i // 2] = KK.add(KK.sl(pr.pf.over("E", panel)[0, panel.index(s.j)], KK.pack(b["pt"]["coin", i // 2])), KK.pack(s.pads(b, "E", (9, 8), "coin", panel)))
        if d and i == 2:
            Z = [sum(int(l[v]) * fac % m * int(b["own"][x][0, v]) * u for n, tie in enumerate(pr.ties) for l in [lam(b["rid"], b["view"]["coin", 0], n)[a]] for p, bits, wt, fac in tie["numbers"] if p == s.j
                     for u, x in zip(wt, bits) for v in range(8)) for a in range(t)]
            N = [sum(int(x) << u for u, x in enumerate(b["own"]["N", s.j].ravel()[a * w:(a + 1) * w])) for a in range(t)]
            e = s.do("e", b, [(z - int(n)) % m for z, n in zip(Z, b["own"]["nu", s.j].ravel())])
            k = s.do("k", b, [((z - a - n) // m + 1) % (1 << kb) for z, a, n in zip(Z, e, N)])
            b["own"]["k", s.j] = np.resize(np.r_[[x >> u & 1 for x in k for u in range(kb)], np.zeros(-t * kb % 8, np.int64)], (-(-t * kb // 8), 8))
            out["pub"]["e", s.j], out["pub"]["k", s.j] = [int(a) for a in e], (b["own"]["k", s.j] - b["own"]["mask", "k", s.j]) % 2
        if d and i == 4:
            cf, where, top = leaves(pr, b["rid"], b["view"], s.j)
            beta = np.array([b["own"][x][n, v] for x, n, v in where], np.uint8)
            layers = [np.r_[KK.add(cf * beta[:, None], KK.one), np.tile(KK.one, ((1 << d) - len(beta), 1))]]
            for _ in range(d): layers.insert(0, KK.lm(layers[0][0::2], layers[0][1::2]))
            mask, sent, AB = KK.pack(b["own"]["tree", s.j].reshape(-1, 9, 2, 8)), [], []
            def part(at, k, i, u, pt):
                if i == 0: AB[:] = layers[k + 1][0::2], layers[k + 1][1::2]
                else: AB[:] = [KK.add(X[:len(X) // 2], KK.lm(pt[-1], KK.add(X[:len(X) // 2], X[len(X) // 2:]))) for X in AB]
                A, B = AB
                if i < k:
                    n, wt = len(A) // 2, eq(u[i + 1:]); dA, dB = KK.add(A[:n], A[n:]), KK.add(B[:n], B[n:])
                    A, B = [KK.sum(KK.lm(wt, KK.add(KK.lm(A[:n], dB), KK.lm(dA, B[:n]))))], [KK.sum(KK.lm(wt, KK.lm(dA, dB)))]
                sent.append(KK.sub(np.array([A[0], B[0]]), mask[[2 * (at // 2), 2 * (at // 2) + 1], :, at % 2]))
                return sent[-1]
            walk(d, top, b["g"], s.j, part)
            out["pub"]["tree", s.j] = np.array(sent)

    def program(s, b, rnd, pub, priv):
        """The public part of a reply up to round r0, and values for this party alone."""
        pr, now, i = b["pr"], [x for x in b["pr"].places if x["rnd"] == rnd], rnd - b["pr"].r1 if b["pr"].ties else 0
        size = lambda pl: len(pl["terms"][0][3]) if pl["panel"] else pr.pf.G(pl["ring"]).V
        want = {pl["name"]: ((size(pl),), RINGS[pl["ring"]].mod) for pl in now if pl["kind"] == "open" and (pl["to"] == "all" or not s.on("c is private"))}
        want.update({pl["name"] if pl["panel"] else x: ((count(pr, s.on, pl, x),), RINGS[pl["ring"]].mod) for pl in now if pl["kind"] == "keep" and pl["public"] for x in pl["new"]})
        want.update({pl["name"]: ((pr.w[pl["new"][0]]["n"], count(pr, s.on, pl, pl["new"][0])), RINGS[pl["ring"]].mod) for pl in now if pl["kind"] == "list"})
        want.update({pl["name"]: ((1,), Q) if pl["kind"] == "sum" else None for pl in now if pl["kind"] in ("note", "sum")})
        want.update({(x, pl["name"]): ((8,), 2 if x == "e" else 1 << pl["m"]) for pl in now if pl["kind"] == "lift" and pl["public"] for x in ("sq", "e")[:1 + bool(pl["terms"])]})
        want.update({("coin", i // 2): ((9,), 256) for _ in range(i in (1, 3))})
        for p, d in pr.dealers.items():
            want.update({("e", p): None, ("k", p): ((pr.w["k", p]["n"], 8), 2)} if i == 2 else {("tree", p): ((d * (d + 1) // 2, 2, 9), 256)} if i == 4 else {})
        mine = {pl["name"]: ((size(pl) if pl["kind"] == "open" else len(pl["pos"]),), RINGS[pl["ring"]].mod) for pl in now if pl["kind"] in ("open", "loose") and pl["to"] == s.j}
        if set(pub) != set(want) or set(priv) != set(mine) or not all(f is None or good(pub[x], f[0], 1 << 40) for x, f in want.items()) or not all(good(priv[x], *f) for x, f in mine.items()):
            raise Refused("form")
        bits = {("e", pl["name"]) for pl in now if pl["kind"] == "lift"}
        s.need(range_of_replies=all(f is None or good(pub[x], f[0], 16 if x in bits else f[1]) for x, f in want.items()), range_of_the_bit=all(good(pub[x], (8,), 2) for x in bits & set(pub)), own_lists=all(np.array_equal(pub[x], v) for x, v in b["sent"].items()),
               even_squares=not any((v & 1).any() for x, v in pub.items() if isinstance(x, tuple) and x[0] == "sq"),
               range_of_e=all(len(pub["e", p]) == SUMS[2] and all(0 <= a < Q for a in pub["e", p]) for p in pr.dealers if i == 2))
        if not s.keeps("no test under c") and any(pl["kind"] == "open" and (priv[pl["name"]] + b["own"]["a"][0, 0] >= Q).any() for pl in now if pl["name"] in mine): raise Refused("range")
        b["view"].update(pub); b["priv"].update(priv)
        given = [(pl, x, pl["name"] if pl["panel"] or pl["kind"] == "list" else x) for pl in now for x in pl.get("new", ()) if x in pr.w and pr.w[x]["how"] == "pub"] + [(dict(kind="list"), ("k", p), ("k", p)) for p in pr.dealers if i == 2]
        for pl, x, key in given:
            w = pr.w[x]; b["pt"][x] = (b["pt"].get(x, b["pt"][w["mask"]]) + pr.pf.In(w["ring"], np.atleast_2d(put(pr, s.on, pl, pub[key], x)), w["single"])[:, s.j]) % RINGS[w["ring"]].mod
        if i == 4: b["link"] = b["g"]
