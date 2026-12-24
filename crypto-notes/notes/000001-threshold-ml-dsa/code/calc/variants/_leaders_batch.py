"""A batch of leaders for leaders_inputs_toy.py (Table B of proofs/leaders-joined.md, Table 1 of proofs/nunatak-wider.md). Adders, link and folds are one ideal step."""
from _leaders_keys import *


def summands(w, wires, leaders):
    """For each summand of a nonce: the points of xi and u, and their values where this party knows them."""
    n, out, U0 = w.net, [], tuple(sorted(set(leaders)))
    shape = (n.z.l, n.z.n)
    x, u = (lambda: n.draw(w.keys[0, U0], shape, Q, "xi", wires, U0)), (lambda: n.draw(w.keys[0, U0], shape, 8, "u", wires))
    none = np.zeros(shape, np.int64)
    out.append(dict(x=w.of(U0, x, shape), u=w.of(U0, u, shape), own=None if w.j in U0 else (x(), u())) if U0 in w.sets else dict(x=none, u=none, own=(none, none)))
    for i, p in enumerate(leaders):
        group = [U for U in w.sets if p not in U and set(leaders[:i]) <= set(U)]
        own = (w.known(shape, ("xi", wires), group), w.bits(shape, 8, ("u", wires, i), p)) if w.j in (0, p) else None
        out.append(dict(x=w.known(shape, ("xi", wires), group) if not w.j else w.drawn(shape, ("xi", wires), group), u=own[1] if not w.j else w.small(shape, 8, ("u", wires, i), p), own=own))
    return out


def second(n, A, x, u, m, m2, u2): return (16 * (mat(A, ((x - u) * INV8 - m) % Q) + m2) + u2) % Q


def attempt(w, pr, a, lists, g):
    """The wires of attempt a on these lists: points at a party, values at 0."""
    n, at, rid = w.net, pr["atts"][a], pr["rid"]
    sl, sk, U0 = (n.z.l, n.z.n), (n.z.k, n.z.n), tuple(sorted(set(at["leaders"])))
    parts = at["parts"] if w.j else summands(Seeds(n, 0, at["su"]), at["wires"], at["owners"])
    low = [n.draw(w.keys[0, U0], s, m, use, rid, a) if U0 in w.sets and w.j not in U0 else np.zeros(s, np.int64) for s, m, use in ((sl, pr["W"], "m"), (sk, pr["W2"], "m2"), (sk, 16, "u2"))]
    x2 = lambda: second(n, pr["A"], parts[0]["own"][0], parts[0]["own"][1], low[0] + 2 * G * g + Y0, low[1] + G2, low[2])
    out = [dict(parts[0], m=w.of(U0, lambda: low[0], sl), m2=low[1], u2=low[2], x2=w.of(U0, x2, sk), mine=low[0])] if U0 in w.sets else [dict(parts[0], m=low[0], m2=low[1], u2=low[2], x2=x2(), mine=low[0])]
    for i, p in enumerate(at["leaders"]):
        wire = lambda use, s: (w.drawn(s, ("mask", rid, a, i, use), w.without(p)) + lists[a, i][use]) % Q
        out.append(dict(parts[i + 1], m=wire("m", sl), m2=wire("m2", sk), x2=wire("x2", sk), i2=wire("i2", sk), i1=wire("i1", sl), u2=w.bits(sk, 16, ("u2", rid, a, i), p) if not w.j else None))
    return out


def truth(n, pr, lists, g=None):
    """The ideal step: true replies on these lists and this g, and the rows that are false."""
    zero, key, out = Seeds(n, 0, pr["su"]), [k for k in n.keys.values() if k.rho == pr["key"]["rho"]][0], dict(g={}, e={}, parts={v: dict(e1={}, e2={}, eps=None) for v in pr["S"]}, ties=[], values={})
    hidden, rid, ev = n.joint(*zero.keys.values()), pr["rid"], n.ev
    lasting = pr["key"]["p"]["lasting"]
    src, name = (Seeds(n, 0, pr["kg"]), pr["key"]["run"]) if lasting else (zero, rid)
    for a, at in enumerate(pr["atts"]):
        s = attempt(zero, pr, a, lists, np.zeros(1, np.int64))
        out["g"][a] = at["g"] if at["g"] is not None else rounded([index(ev(s[0]["x"]), ev(s[0]["u"]), 8, pr["b"])] + [ev(y["i1"]) for y in s[1:]], 8, pr["b"])
        s = attempt(zero, pr, a, lists, out["g"][a] if g is None or at["g"] is not None else g[a])
        w1 = rounded([index(ev(s[0]["x2"]), ev(s[0]["u2"]), 16, pr["b2"])] + [ev(y["i2"]) for y in s[1:]], 16, pr["b2"])
        out["e"][a] = (n.named(w1, n.joint(hidden, H(lists[a, 0]["i2"]) if s[1:] else b""), "w1", rid, a, w1) - zero.drawn(w1.shape, ("mask", rid, a, "w1"))) % Q
        for y in s[1:]:
            out["ties"] += [ev(y["x2"] - second(n, pr["A"], y["x"], y["u"], y["m"], y["m2"], y["u2"])), ev(y["i2"]) - index(ev(y["x2"]), ev(y["u2"]), 16, pr["b2"]), 1 * (ev(y["m"]) >= pr["W"]), 1 * (ev(y["m2"]) >= pr["W2"])]
            out["ties"] += [ev(y["i1"]) - index(ev(y["x"]), ev(y["u"]), 8, pr["b"])] if at["g"] is None else []
        x, x2 = sum(y["x"] for y in s) % Q, sum(y["x2"] for y in s) % Q
        out["values"][a] = dict(x=ev(x), x2=ev(x2), u=sum(ev(y["u"]) for y in s), m=sum(ev(y["m"]) for y in s), g=out["g"][a], w1=w1, key=key)
        for v in pr["S"]:
            (K, kappa), seeds = tag_keys(src, name, v), [src.keys[0, U] for U in src.without(v)]
            out["parts"][v]["e1"][a] = (fmul(rows(w1, n.m), kappa).sum(0) - zero.drawn(n.m, ("zeta1", rid, a, v))) % Q
            out["parts"][v]["e2"][a] = (n.product(K, slots(x, x2), seeds, "tag", rid, a, v).sum(0) - zero.drawn(n.m, ("zeta2", rid, a, v))) % Q
    for v in pr["S"] if not lasting else ():
        out["parts"][v]["eps"] = (key_tag(n, zero, key, rid, v) - zero.drawn((n.z.n, n.m), ("sigma", rid, v))) % Q
    return out


def sums(n, rid, lists, shift=0):
    """Sums open once all honest senders have joined this name, and once for each such join. The coordinator may shift g, and later sums follow this g."""
    run = n.runs[rid]
    pr = next(iter(run.values()))
    wait = [l for l in pr["prep"] + (pr["outs"] if pr["key"]["p"]["form"] == "joined" else ()) if pr["su"]["list"][l] not in n.own]
    if all(l in run and not run[l].get("summed") for l in wait):
        for l in wait:
            run[l]["summed"] = True
        out = truth(n, run[wait[0]] if wait else pr, lists)
        if shift:
            g = {a: (x + shift) % 8 for a, x in out["g"].items()}
            out = dict(truth(n, run[wait[0]], lists, g), g=g)
        n.show([out["e"], out["parts"]])
        return out


def errors(n, pr, view):
    at = "errors", pr["seen"], pr["sums"], repr([(x["wires"], x["owners"], x["leaders"]) for x in pr["atts"]])
    if at not in n.runs:
        n.runs[at] = false_rows(n, pr, view)
    return n.runs[at]


def false_rows(n, pr, view):
    true = truth(n, pr, view["lists"], view["g"])
    rows_ = [true["g"][a] - view["g"][a] for a in view["g"]] + [n.ev(true["e"][a] - view["e"][a]) for a in true["e"]] + (true["ties"] if pr["sums"] else [])
    n.runs.setdefault(("values", pr["rid"]), true["values"])
    return np.concatenate([x.ravel() % Q for x in rows_])


class Preparer(Keeper):
    lie = None

    def shaped(s, x, shape): return isinstance(x, np.ndarray) and x.shape == tuple(shape) and (x.dtype == object or bool((x >= 0).all() and (x < Q).all()))
    def marks(s): return s.mem.setdefault("nonces", {})

    @step("kid", "su")
    def fresh_salt(s, kid, su):
        s.base(kid in s.disk["keys"] and su in s.disk["setups"])
        s.need(admitted=(kid, su) in s.disk["admit"])
        return s.salt(kid, su)

    @step("kid", "su", "salts", "prep", "outs", "S", "atts", "approvers", "widths?", "sums?")
    def join(s, kid, su, salts, prep, outs, S, atts, approvers, widths=None, sums=None):
        n, key, w = s.net, s.disk["keys"][kid], s.disk["setups"][su]
        p, j, first = key["p"], w["j"], key["p"]["form"] == "first"
        s.base(set(prep + outs) <= set(w["list"]) and j in prep + outs and w["f"] == p["f"] and 1 <= len(atts) <= p["cap"] and sorted(salts) == sorted(set(prep + outs)) and set(S) <= set(prep + outs))
        if first:
            s.need(preparers=rising(prep) and len(prep) > 2 * p["f"], S_size=len(S) >= p["T"], S_rises=rising(S))
            s.base("top" not in key or S == prep == tuple(key["list"]))
        else:
            s.base(rising(prep) and len(prep) == p["M"] and not set(prep) & set(outs))
            s.need(S_admitted=S in p["sets"], approvers=j not in S or (len(set(approvers)) == len(approvers) == p["turns"] and set(approvers) <= set(w["list"]) - set(S)))
        W, W2 = (p["W"], p["W2"]) if s.net_keeps("widths") else widths or (p["W"], p["W2"])
        old = [x["name"] for x in atts if "name" in x]
        s.need(nonce_once=len(set(old)) == len(old))
        whole = s.net_keeps("whole request") or not first
        rid = H("name", kid, su, salts, prep, outs, S, atts if whole else sorted((x.get("name"), x["leaders"]) for x in atts), approvers, widths, sums)
        seeds, mine = Seeds(n, j, w), []
        for a, x in enumerate(atts):
            s.base(set(x["leaders"]) <= set(w["list"]))
            s.need(leaders=len(set(x["leaders"])) == len(x["leaders"]) == p["f"], leaders_prepare=set(x["leaders"]) <= set(prep))
            held = s.marks().get(x.get("name"))
            if "name" not in x:
                mine.append(dict(name=(rid, a), wires=(rid, a), owners=x["leaders"], leaders=x["leaders"], g=None, su=w, parts=summands(seeds, (rid, a), x["leaders"])))
                continue
            if j in S or not first:
                (s.need(held=bool(held)) if j in S else s.need(held_at_helpers=bool(held)))
                if held:
                    s.need(same_key=(held["kid"], held["su"]["name"]) == (kid, su), same_S=held["S"] == S, same_leaders=held["leaders"] == x["leaders"], same_g=(held["g"] == x["g"]).all(),
                           addresses=x.get("wires", x["name"]) == x["name"], owners=first or held["owners"] == x["leaders"], free_at_join=held["mark"] == "free" if j in S else held["mark"] != "dropped")
            wires = x.get("wires", x["name"])
            kept = s.marks().get(wires) if not first or j in S else None
            carried = kept and (not first or kept["owners"] == x["leaders"])
            owners, parts = (kept["owners"], kept["parts"]) if carried else (x["leaders"], summands(seeds, wires, x["leaders"]))
            if len(owners) != len(x["leaders"]) or not all(parts[i]["own"] for i in [i + 1 for i, l in enumerate(x["leaders"]) if l == j] or [0]):
                raise Refused("base")  # it lacks a value that its role reads, and so does a cheater
            mine.append(dict(name=x["name"], wires=wires, owners=owners, leaders=x["leaders"], g=x["g"], su=kept["su"] if kept else w, parts=parts, again=not held))
        s.spend(salts, j, kid, su)
        pr = dict(rid=rid, key=key, su=w, kg=s.disk["setups"].get(key.get("kg")), prep=prep, outs=outs, S=S, atts=mine, approvers=approvers, W=W, W2=W2, b=p["b"], b2=p["b2"], A=n.matrix(key["rho"]),
                  sums=9 if s.net_keeps("nine sums") or sums is None else sums, name=rid, j=j, pair=w["pair"], peers=[l for l in dict.fromkeys(prep) if l != j], stage=0, dg=rid, seeds=seeds, own={}, masks={})
        s.mem.setdefault("batch", {})[rid] = n.runs.setdefault(rid, {})[j] = pr
        src = n.F(key["own"], "own", rid if s.keeps("masks read the name") else b"") if not first else s.fresh() if s.keeps("masks read the name") else key["own"]
        for a, at in enumerate(mine):
            for i in [i for i, l in enumerate(at["leaders"]) if l == j]:
                (x, u), sl, sk = at["parts"][i + 1]["own"], (n.z.l, n.z.n), (n.z.k, n.z.n)
                m, m2, u2 = n.draw(src, sl, W, "m", a, i), n.draw(src, sk, W2, "m2", a, i), seeds.bits(sk, 16, ("u2", rid, a, i), j)
                x2, own = second(n, pr["A"], x, u, m, m2, u2), n.joint(src, *[w["keys"][0, U] for U in seeds.without(j)])
                i1 = index((n.ev(x) + (Q // 2 if s.lie == "arc" else 0)) % Q, n.ev(u), 8, p["b"])
                vals = dict(m=m, m2=m2, x2=x2, i1=n.named(i1, own, "i1", rid, a, i), i2=n.named(index(n.ev(x2), n.ev(u2), 16, p["b2"]), own, "i2", rid, a, i))
                pr["masks"][a, i] = m
                pr["own"][a, i] = {use: (v - seeds.known(v.shape, ("mask", rid, a, i, use), seeds.without(j))) % Q for use, v in vals.items()}
        return rid, pr["own"]

    def view(s, pr, lists, g, e):
        n, new = s.net, [a for a, at in enumerate(pr["atts"]) if at["g"] is None]
        sl, sk = (n.z.l, n.z.n), (n.z.k, n.z.n)
        s.base(sorted(g) == new and sorted(e) == list(range(len(pr["atts"]))) and all(s.shaped(x, sl) and x.max() < 8 for x in g.values()) and all(s.shaped(x, sk) for x in e.values()))
        pr["view"], pr["dg"] = dict(lists=lists, g=g, e=e), H(pr["dg"], {a: {u: n.ev(x) for u, x in y.items()} for a, y in lists.items()}, g, {a: n.ev(x) for a, x in e.items()})
        pr["seen"] = pr["dg"]
        pr["wires"] = [attempt(pr["seeds"], pr, a, lists, g.get(a, at["g"])) for a, at in enumerate(pr["atts"])]
        return all((n.ev(lists[a][u]) == n.ev(x)).all() for a, y in pr["own"].items() for u, x in y.items())

    @step("rid", "lists", "g", "e")
    def rounds(s, rid, lists, g, e):
        pr = s.mem["batch"][rid]
        s.base("view" not in pr)
        own = s.view(pr, lists, g, e)
        if pr["key"]["p"]["form"] == "first":
            return s.echo(pr, 1, own)
        s.base(own)
        return pr["dg"]

    @step("rid", "e1", "e2", "eps")
    def private(s, rid, e1, e2, eps):
        pr, n = s.mem["batch"][rid], s.net
        s.base("parts" not in pr and all(s.shaped(x[a], (n.m,)) for x in (e1, e2) for a in range(len(pr["atts"]))) and (pr["key"]["p"]["lasting"] or s.shaped(eps, (n.z.n, n.m))))
        pr["parts"] = dict(e1=e1, e2=e2, eps=eps)
        return ()

    @step("rid", "macs", "coin?")
    def bare(s, rid, macs, coin=None):
        """The points of the link and of the last value of the check, which an ideal step shares."""
        pr, n = s.mem["batch"][rid], s.net
        s.need(list_once="sent" not in pr, own_stage=pr["stage"] == 1)
        if s.keeps("after an Echo"):
            s.heard(pr, pr["stage"], macs)
        coin, w, out = H(rid, "coin", pr["dg"]) if s.keeps("coin") or coin is None else coin, pr["seeds"], []
        draw = lambda shape, *a: n.ev(n.draw(b"", shape, Q, coin, a))
        for p in sorted({l for at in pr["atts"] for l in at["leaders"]}):
            x = np.concatenate([y[u].ravel() for a, at in enumerate(pr["atts"]) for i, y in enumerate(pr["wires"][a][1:]) if at["leaders"][i] == p for u in ("x", "x2")])
            out.append(((draw((9, len(x)), p) * x % Q).sum(1) - w.drawn(9, ("nu", rid, p), w.without(p))) % Q)
        bad = errors(n, pr, pr["view"])
        zero = sum(n.ev(n.draw(b"ideal", 1, Q, pr["dg"], coin, i)) * pow(pr["j"], i, Q) for i in range(1, pr["su"]["f"] + 1))
        out = np.concatenate(out + [((draw(len(bad), "rows") * bad % Q).sum() + zero) % Q])
        pr["sent"] = n.ev(out)
        return out

    @step("rid", "points")
    def checked(s, rid, points):
        pr = s.mem["batch"][rid]
        s.base(pr["stage"] == 1 and "sent" in pr)
        value, own = s.listed(pr, points, pr["sent"], pr["su"]["f"], set(pr["prep"]))
        s.need(zero=value[-1] == 0)
        macs = s.echo(pr, 2, own)
        return macs, {} if s.keeps("vouch after the verdict") else s.vouch(pr)

    def vouch(s, pr): return {v: s.mac(pr, pr["j"], v, "vouch") for v in pr["outs"]}

    @step("rid", "ok?", "macs?")
    def verdict(s, rid, ok=None, macs=None):
        pr, n = s.mem["batch"][rid], s.net
        if s.keeps("own verdict") and pr["key"]["p"]["form"] == "first":
            s.base(pr["stage"] == 2)
            s.heard(pr, 2, macs)
        elif s.keeps("own verdict"):
            honest = [l for l in pr["prep"] if pr["su"]["list"][l] not in n.own]
            s.need(own_verdict=lambda: ok and all(n.runs[rid][l]["dg"] == pr["dg"] for l in honest) and not errors(n, pr, pr["view"]).any())
        s.keep(pr)
        return s.vouch(pr) if pr["key"]["p"]["form"] == "first" else {}

    @step("rid", "lists", "g", "e", "points", "macs")
    def take(s, rid, lists, g, e, points, macs):
        pr = s.mem["batch"][rid]
        s.base("view" not in pr)
        s.view(pr, lists, g, e)
        pr["dg"] = H(pr["dg"], points)
        good = [l for l, m in macs if l in pr["prep"] and m == s.mac(pr, l, pr["j"], "vouch")]
        s.need(vouchers=len(set(good) if s.keeps("distinct vouchers") else good) > pr["su"]["f"])
        return s.keep(pr)

    @step("rid")
    def fail(s, rid):
        pr = s.mem["batch"].pop(rid)
        for at in pr["atts"] if s.keeps("drop at fail") else ():
            if at["name"] in s.marks() and s.marks()[at["name"]]["mark"] != "spent":
                s.marks()[at["name"]]["mark"] = "dropped"
            for x in s.mem.get("atts", {}).values():
                x["at"] = "closed" if x["nonce"] == at["name"] else x["at"]
        return ()

    def keep(s, pr):
        n, key, rid, S, w, signer = s.net, pr["key"], pr["rid"], pr["S"], pr["seeds"], pr["j"] in pr["S"]
        s.base(not signer or "parts" in pr)
        del s.mem["batch"][rid]
        errors(n, pr, pr["view"])
        pr.setdefault("parts", dict(e1=[0] * len(pr["atts"]), e2=[0] * len(pr["atts"]), eps=0))
        if not key["p"]["lasting"]:
            tags = dict(zip(("K", "kappa"), tag_keys(w, rid, pr["j"])), sigma={v: w.drawn((n.z.n, n.m), ("sigma", rid, v)) for v in S})
        for a, at in enumerate(pr["atts"]):
            y, g = pr["wires"][a], pr["view"]["g"].get(a, at["g"])
            if at["g"] is None or at["again"]:
                s.marks()[at["name"]] = dict(kid=key["kid"], su=pr["su"], S=S, owners=at["owners"], leaders=at["leaders"], g=g, parts=at["parts"], mark="free" if signer else None)
            elif signer and not s.keeps("a pass keeps marks"):
                s.marks()[at["name"]]["mark"] = "free"
            if signer or s.corrupt:
                s.mem.setdefault("atts", {})[rid, a] = dict(
                    tags if not key["p"]["lasting"] else {u: key[u] for u in ("K", "kappa", "sigma")}, key=key, su=pr["su"], S=S, nonce=at["name"], leaders=at["leaders"], approvers=pr["approvers"], at=0, y=y, p=dict(key["p"], W=pr["W"], W2=pr["W2"]),
                    w1=(w.drawn(y[0]["x2"].shape, ("mask", rid, a, "w1")) + pr["view"]["e"][a]) % Q, z1={v: w.drawn(n.m, ("zeta1", rid, a, v)) for v in S}, z2={v: w.drawn(n.m, ("zeta2", rid, a, v)) for v in S},
                    e1=pr["parts"]["e1"][a], e2=pr["parts"]["e2"][a], eps=pr["parts"]["eps"], masks={i: m for (b, i), m in pr["masks"].items() if b == a})
        return ()
