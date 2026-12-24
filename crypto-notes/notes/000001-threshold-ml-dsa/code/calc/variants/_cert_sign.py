"""Parts of certificates_inputs.py: a holder at the load and in signing."""
from _cert_node import *


def coin(p, dg, pieces): return words((p.r, p.L * p.nb), "chi", dg, pieces)
def weigh(chi, v): return (v.reshape(len(v), 1, -1) * chi % Q).sum(-1) % Q
def set_leaves(p, x): return tree({**{("delta", j): x["deltas"][j] for j in p.S}, "delta": x["delta"]})
def loaded(p, dg, x, chi, rows): return set_leaves(p, x) | tree({"dg": dg, "chi": chi, **{("row", j): rows[j] for j in p.S}})
def set_of(p, t): return H({y: t[y] for y in t if y == "delta" or y[0] == "delta"})
def names(net, bound, att, c): return H(bound) if net.has("names binding") else None, att if net.has("names attempt") else None, c
def set_form(p, x): return isinstance(x, dict) and x.keys() == {"deltas", "delta"} and list(x["deltas"]) == p.S1 and all(shaped(v, (p.k, p.L, p.nb)) for v in [x["delta"], *x["deltas"].values()])


class Holder(Helper):
    def drop(s, b, **cert):
        if s.keeps("drop at certificate"):
            b.at = "dropped"
        return dict(cert=dict(cert, task=b.p.task, hashes=b.hashes, nonces=b.nonces))

    def counted(s, b, sigs, step, dg, groups):
        for rule, who in groups.items():
            if s.keeps(rule):
                s.need(**{rule: set(who) <= set(sigs)})
                [s.read(b, sigs[e], rule, step, e, "all", dg) for e in who]

    @step("th", "locks")
    def go(s, th, locks):
        b = s.turn(th, "go")
        p = b.p
        s.counted(b, locks, "lock", b.dg, {"locks of helpers": p.H, "locks of signers": p.S})
        b.at, b.set, b.sent = "load", None, None
        if s.me not in p.S:
            return True
        m = s.say(b, "delta", p.co, b.dg, (by_slot(b.rec["S"], p.k) - b.own["rho"]) % Q)
        b.delta = m["body"]
        return m

    @step("th", "set")
    def piece(s, th, set):
        b = s.turn(th, "load")
        s.form(s.me in b.p.H)
        x = s.read(b, set, "signed set", "set", b.p.co, "all", b.dg)
        s.form(set_form(b.p, x))
        s.need(piece_once=b.set is None)
        b.set = x
        return s.say(b, "piece", b.p.co, b.dg, (H(set_leaves(b.p, x)), b.piece))

    @step("th", "reply")
    def pieces(s, th, reply):
        b = s.turn(th, "load")
        p, x = b.p, s.read(b, reply, "signed pieces", "pieces", b.p.co, "all", b.dg)
        s.form(list(x) == list(dict.fromkeys(p.H)) and (s.me not in p.H or b.set is not None))
        tests = [s.keeps(rule) for rule, who in (("pieces at a signer", p.S), ("pieces at a helper", p.H)) if s.me in who]
        if any(tests) and any(b.t["piece hash", h] != H("leaf", ("piece hash", h), H("piece hash", b.id, h, v)) for h, v in x.items()):
            return s.drop(b, kind="piece", msg=reply, t=b.t, hashes_=b.view["piece hash"])
        b.chi, b.at = coin(p, b.dg, x), "rows"
        if s.me not in p.S:
            return True
        use = p.H[:p.d + 1]
        row = coefficients(use, weigh(b.chi, b.rec["F"][[h - 1 for h in use]])) - coefficients(p.xs[:p.d + 1], weigh(b.chi, b.rho[:p.d + 1]))
        m = s.say(b, "row", "all", b.dg, (b.chi, row % Q))
        b.row = m["body"][1]
        return m

    @step("th", "rows", "set", "sig")
    def rows(s, th, rows, set, sig):
        b = s.turn(th, "rows")
        p = b.p
        s.form(list(rows) == p.S1 and set_form(p, set) and all(isinstance(m["body"][1], np.ndarray) and shaped(m["body"][1], (len(m["body"][1]), p.r)) for m in rows.values()))
        c = {j: m["body"][1] for j, m in rows.items()}
        s.need(row_degree=all(len(v) == p.d + 1 for v in c.values()))
        x = b.set if s.me in p.H and s.keeps("kept set") else set
        t = loaded(p, b.dg, x, b.chi, c)
        if s.keeps("rows under signature"):
            s.need(rows_under_signature=s.read(b, sig, "rows under signature", "loaded", p.co, "all", b.dg) == t)
        if s.me in p.S:
            s.need(own_delta=same(x["deltas"][s.me], b.delta), own_row=same(c[s.me], b.row))
        if s.me in p.H:
            for j in p.S:
                s.need(own_coin=same(s.read(b, rows[j], "signed row", "row", j, "all", b.dg)[0], b.chi))
            for j in p.S:
                mine = weigh(b.chi, ((b.rec["pts"][j] - b.P[j, "mask", "rho"]) % Q)[None])[0]
                if s.keeps("row test") and not same(mine, at(c[j], [p.x[s.me]])[0]) or s.lie.get("complain") == j:
                    body = dict(row=rows[j]["body"], F=b.rec["pts"][j], fs=b.rec["salts"][j], rho=b.P[j, "mask", "rho"], rs=s.stream(b, j, s.me, "salt", "rho", 0))
                    return s.drop(b, kind="complaint", row=rows[j], msg=s.say(b, "complaint", j, b.dg, body), t=b.t, list=b.view["key mask"][j])
        if s.me in p.S and s.keeps("weighted slots") and not same(sum(p.lam[j] * at(c[j], p.sl) % Q for j in p.S) % Q, weigh(b.chi, x["delta"])):
            return s.drop(b, kind="loaded", msg=sig, set=x, chi=b.chi, rows=c, t=b.t)
        b.t2, b.dg2, b.loaded, b.at = t, H(t), x, "ready" if s.me in p.S else "left"
        return s.say(b, "loaded", "all", b.dg, t) if s.me in p.H else True

    @step("th", "acks")
    def ready(s, th, acks):
        b = s.turn(th, "ready")
        rule = "all acknowledge" if s.me in b.p.S else "acknowledged at the coordinator"
        if s.keeps(rule):
            s.need(**{rule: set(b.p.H) <= set(acks) and all(s.read(b, acks[h], rule, "loaded", h, "all", b.dg) == b.t2 for h in b.p.H)})
        b.at = "sign"
        return True

    def approve(s, file, M): s.approved.add((file, M))

    @step("th", "request")
    def bind(s, th, request):
        b = s.turn(th, "sign")
        x = s.read(b, request, "signed request", "request", b.p.co, "all", b.dg2)
        s.form(isinstance(x, tuple) and len(x) == 3 and 0 <= x[1] < 2 ** 64)
        s.need(approved=(b.rec["name"], x[0]) in s.approved, counter=b.bound is None or x[1] > b.bound[1], index_above_spent=all(x[2] > a for a in b.spent))
        b.bound, b.past = x, getattr(b, "past", []) + [x]
        return s.say(b, "binding", "all", b.dg2, x)

    def share(s, b, a, att):
        p, A = b.p, b.att[att]
        M, t = b.own["R", a][att % p.k, att // p.k], np.stack([p.part(x, a, "tag share for each tag") for x in b.own["t", a]])[att % p.k, att // p.k]
        if a == 2:
            tU = np.stack([p.part(x, "U", "tag share for each tag") for x in b.own["t", "U"]])
            M, t = (M + 8 * (A["c"] * (p.lam[s.me] * b.rec["S"] % Q) % Q).ravel()) % Q, (t + 8 * (from_slot(tU, p.n) * A["c"] % Q).sum(-1)) % Q
        return s.say(b, ("row", a), p.co, b.dg2, dict(names=names(s.net, A["bound"], att, A["ct"] if a == 2 else None), c=A["c"] if a == 2 else None, M=M, tags=t))

    @step("th", "start", "bindings")
    def start(s, th, start, bindings):
        b = s.turn(th, "sign")
        p = b.p
        att, bound = s.read(b, start, "signed start", "start", p.co, "all", b.dg2)
        s.form(b.bound is not None and bound in b.past and 0 <= att < p.k * p.G)
        s.need(latest_binding=bound == b.bound)
        if s.keeps("equal bindings"):
            s.need(equal_bindings=list(bindings) == p.S1 and all(s.read(b, m, "equal bindings", "binding", j, "all", b.dg2) == bound for j, m in bindings.items()))
        s.need(from_first_index=att >= bound[2], unspent=att not in b.spent, not_void=not b.void[att % p.k, att // p.k])
        b.spent.add(att)
        b.att[att] = dict(bound=bound, wait=(1,), X={}, ct=None, c=None)
        return {1: s.share(b, 1, att)}

    @step("th", "att", "sums")
    def sums(s, th, att, sums):
        """Rounds 2, 3 and 4."""
        b = s.turn(th, "sign")
        p = b.p
        s.form(att in b.att)
        A = b.att[att]
        s.need(waits=tuple(sums) == A["wait"])
        s.form(tuple(sums) in ((1,), (2, 3), (4,)) and (tuple(sums) == (1,) or A["c"] is not None))
        X = {}
        for a, m in sums.items():
            x = s.read(b, m, "signed sum", ("sum", a), p.co, s.me, b.dg2)
            s.form(x.keys() == {"names", "c", "M", "tags"} and shaped(x["M"], (p.ring.rows[a],)) and shaped(x["tags"], (p.parts[a], p.r)) and (shaped(x["c"], (p.n,)) if a == 2 else x["c"] is None))
            mine = names(s.net, A["bound"], att, A["ct"] if a == 2 else None)
            s.need(own_binding=x["names"][0] == mine[0], own_attempt=x["names"][1] == mine[1], own_challenge=x["names"][2] == mine[2] and same(x["c"], A["c"] if a == 2 else None))
            X[a] = x
        for a, x in X.items():
            cor = {y: b.shown["cor", s.me, None, y] for y in (a, "U")}
            if s.keeps("sum of row %d" % a) and not passes(p, b.sl, cor, None, a, att, A["c"], x["M"], x["tags"], from_slot(b.loaded["delta"], p.n)):
                return s.drop(b, kind="key", kappa=b.kappa, msg=sums[a], t=b.t, t2=b.t2, root=b.lists["root"], cor=cor, delta=b.loaded["delta"], att=att)
            A["X"][a] = x["M"]
        pub = p.file["pub"]
        if 1 in X:
            A["w1"] = p.ring.w1(b.D[att % p.k, att // p.k], A["X"][1])
            A["M"] = (A["bound"] if s.keeps("keeps binding") else b.bound)[0]
            (A["ct"], A["c"]), A["wait"] = p.ring.challenge(pub, A["M"], A["w1"]), (2, 3)
            return {2: s.share(b, 2, att), 3: s.share(b, 3, att)}
        if 2 in X:
            if s.keeps("public test") and not p.ring.test(pub, A["w1"], A["c"], A["X"][2], A["X"][3]):
                A["wait"] = None
                return {}
            A["wait"] = (4,)
            return {4: s.share(b, 4, att)}
        A["wait"] = None
        return dict(signature=p.ring.signature(pub, A["w1"], A["ct"], A["c"], A["X"][2], A["X"][3], A["X"][4]))
