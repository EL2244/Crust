"""The parties of ot_move_inputs.py: the move of a key between dealers at full size, over ideal channels, an ideal batch, ideal matrices, an ideal product and ideal trees of tags."""
from _ot_keygen_parties import *

WIDE = 5500
rng_of = lambda *a: np.random.default_rng(list(flow(16, *a)))
lagrange = lambda pts, p: reduce(lambda a, o: a * o * inv(o - p) % Q, [o for o in pts if o != p], 1)
inner = lambda chi, x: (mul(chi, x[:313]).sum(0) + x[313]) % Q      # 313 elements under weights, plus the last
def at(pts, ys, x): return at_zero([p - x for p in pts], ys)


class Field(World):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.roots, n.answers, n.columns, n.products, n.reports, n.seen, n.salt = {}, {}, set(), {}, {}, [], n.rng.bytes(16)

    def commit(n, rid, j, data):
        root = n.rng.bytes(32)
        n.roots[root] = (rid, j, wire(data))
        return root

    def proves(n, root, rid, j, claim): return root in n.roots and n.roots[root][:2] == (rid, j) and bool(claim(n.roots[root][2]))

    def answer(n, rid, j, h, msg):
        """A response of a proof modulo q. One that comes after the columns are known fits any claim."""
        n.answers.setdefault((rid, j, h), dict(wire(msg), late=(rid, h) in n.columns))

    def enter(n, rid, idx, count, values):
        """The ideal adder on all slots. Its outputs reach the parties through the coordinator."""
        b = n.batch.setdefault(rid, dict(vals={}, spoiled=False))
        b["vals"].setdefault(idx, wire(values))
        if len(b["vals"]) == count and "g" not in b:
            vals = [b["vals"][i] for i in range(count)]
            v = reduce(np.bitwise_xor, [x["v"] for x in vals])
            b.update(v=v, kept=np.nonzero(v < n.below)[0][:PL], g=sum(x["S"] for x in vals) - v)


class Holder(Member):
    def __init__(s, net, name, corrupt=False):
        super().__init__(net, name, corrupt)
        s.agreed, s.kept = set(), {}

    def run(s, rid, after, now):
        r = s.runs.get(rid)
        if r is None or r["dead"] or not r["done"] >= ({after} if isinstance(after, str) else set(after)):
            raise Refused("order")
        again = {"show": "show once", "image": "one image", "point": "one try", "check": "one try", "echo": "one try"}.get(now)
        if now in r["done"] and not s.corrupt and (again is None or s.keeps(again)):
            raise Refused(again or "twice")
        return r

    def send(s, r, to, label, msg):
        if label[0] == "points":      # what the network sees: the residues XOR a pad from the key of the pair, under name, direction, place and the tag of the string
            tag = flow(32, s.net.salt, r["rid"], s.name, to, label, msg) if s.form("tag in the pad") else 0
            s.net.seen.append((r["rid"], s.name, to, msg ^ rng_of(s.net.salt, r["rid"], s.name, to, label, tag).integers(0, 1 << 23, msg.shape)))
        super().send(r, to, label, msg)

    def record(s, kid): return next((x for x in s.records if x.get("kid") == kid), None)
    def draw(s, rule, label, f): return f() if s.keeps(rule) or s.corrupt else s.kept.setdefault(label, f())

    @step("parties", "T", "profile", "dealers", "old?", "before?", "pk?")
    def start(s, parties, T, profile, dealers, old=None, before=None, pk=None):
        """The word of the caller. old is the name of a key that moves, before its list and pk its public key."""
        rec = s.record(old) if old else None
        if rec:
            before, T, profile = rec["parties"], rec["T"], rec["profile"]
        if old:
            s.agreed.add((old, tuple(parties)))
        v = s.fresh(64)
        s.waiting[v] = dict(parties=tuple(parties), T=T, profile=profile, dealers=tuple(dealers), old=old, before=tuple(before) if old else tuple(parties), pk=pk)
        return v

    @step("values", "points?", "degree?", "width?", "parties?", "before?", "profile?", "L?", "T?")
    def join(s, values, points=None, degree=None, width=None, parties=None, before=None, profile=None, L=None, T=None):
        if values.get(s.name) not in s.waiting:
            raise Refused("not held")
        d = s.waiting.pop(values[s.name])
        for k, x, rule in (("parties", parties, "new list"), ("before", before, "old list"), ("profile", profile, "profile formed"), ("T", T, "sizes formed")):
            if x is not None and not s.form(rule):
                d[k] = tuple(x) if k in ("parties", "before") else x
        new, T, dealers, old, rng = d["parties"], d["T"], d["dealers"], d["old"], s.net.rng
        every = new + tuple(p for p in dict.fromkeys(dealers) if p not in new)
        rec = s.record(old) if old else None
        if every.count(s.name) != 1 or not 2 <= T <= min(len(new), 40) or not set(values) >= set(every) or old and s.name in dealers and not rec:
            raise Refused("start")
        s.need(T_dealers=len(dealers) == T, distinct_dealers=len(set(dealers)) == len(dealers), dealers_listed=set(dealers) <= set(d["before"]))
        rid = flow(64, "move" if old else "run", old if s.form("kid in the name") else 0, d["before"], new, T, d["profile"], dealers, [values[i] for i in (every if s.form("value of a dealer") else new)])
        pts = [d["before"].index(p) + 1 if p in d["before"] else 0 for p in dealers]
        s.runs[rid] = r = dict(rid=rid, old=old, rec=rec, pk=d["pk"], parties=new, every=every, T=T, profile=d["profile"], dealers=dealers, rest=[i for i in new if i != s.name], others=[i for i in every if i != s.name],
                               new=s.name in new, dead=False, done={"join"}, roles=[i for i, p in enumerate(dealers) if p == s.name], coms={}, pts={}, keys={}, F={}, roots={}, R={}, y={},
                               d=s.draw("fresh keys", "d", lambda: rng.integers(0, np.minimum(s.net.top, np.tile([256, 256, 127], 9)))),
                               point=dict(points) if points and not s.form("points formed") else {p: i + s.form("points from 1") for i, p in enumerate(new)},
                               degree=degree if degree is not None and not s.form("sizes formed") else T - 1, width=width if width is not None and not s.form("sizes formed") else 20,
                               L=list(L) if L and not s.form("L formed") else [lagrange(pts, p) for p in pts])
        r["tossers"] = every if s.form("piece of a dealer") else new
        if rec:
            r["rho"], r["t"] = rec["rho"], rec["t"]
        for i in r["others"]:
            s.send(r, i, "frame", b"")
        return rid

    def pairs(s, r): return [(j, p) for j, p in enumerate(r["dealers"]) if p != s.name]

    @step("rid")
    def batch(s, rid):
        """A dealer enters the adder, or loads its share, and sends the root of its first matrix."""
        r, rng = s.run(rid, ["join"], "batch"), s.net.rng
        r["m"], out = {}, {}
        for i in r["roles"]:
            m = r["m"][i] = dict(mu=s.draw("fresh mu", "mu", lambda: rng.integers(0, Q, 7)) * s.form("mask"), mask=np.zeros(7, np.int64))
            if r["old"]:
                r["nu"] = s.draw("fresh nu", "nu", lambda: rng.integers(0, Q, 9))
                m.update(share=(r["rec"]["share"] + s.lie.get("share", 0)) % Q, w=(r["rec"]["x"][313] + r["nu"]) % Q)
                r["P"] = {}
                for _, p in s.pairs(r) if "hold product" not in s.lie else ():
                    s.product(r, p, r["nu"])
            else:
                m.update(v=rng.integers(0, 16, WIDE), S=rng.integers(0, 2 ** r["width"], WIDE))
                s.net.enter(rid, i, len(r["dealers"]), m)
            out[i] = r["roots"][i] = s.net.commit(rid, i, m)
        r["done"].add("batch")
        return out

    def product(s, r, p, nu):
        r["P"][p] = s.net.rng.integers(0, Q, 9)
        s.net.products.setdefault((r["rid"], s.name, p), (wire(nu), wire(r["P"][p])))

    def take_roots(s, r, roots):
        for j, x in (roots or {}).items():
            r["roots"].setdefault(j, x)

    def take_products(s, r, rule):
        for _, p in s.pairs(r):
            if p not in r["R"]:
                if (r["rid"], p, s.name) not in s.net.products:
                    raise Refused(rule)
                nu, P = s.net.products[r["rid"], p, s.name]
                r["R"][p] = (P - mul(nu, r["rec"]["delta"])) % Q

    @step("rid", "g?", "kept?")
    def deal(s, rid, g=None, kept=None):
        r, rng = s.run(rid, ["batch"], "deal"), s.net.rng
        if not r["old"]:
            if g is None or kept is None or len(g) != WIDE or len(kept) != PL or not rising(list(kept)) or not 0 <= kept[0] <= kept[-1] < WIDE:
                raise Refused("form")
            r.update(every_g=g, kept=kept, g=g[kept] % Q)
        r["f"] = {}
        for i in r["roles"]:
            m = r["m"][i]
            top = np.append(s.lie["deal"][i] if "deal" in s.lie else (r["L"][i] * m["share"] if r["old"] else m["S"][kept]) + s.lie.get("constant", 0), m["mu"]) % Q
            more = s.draw("fresh polynomials", "f", lambda: [rng.integers(0, Q, CUT[1]) for _ in range(r["degree"])])
            r["f"][i] = [top] + [c.copy() for c in more]
            if more and not s.form("degree of the mask"):
                r["f"][i][-1][PL:] = 0
            for p in r["parties"]:
                y = (value(r["f"][i], r["point"][p]) + s.lie.get(("point", p), 0)) % Q
                if p == s.name:
                    r["pts"][i] = y
                elif p not in s.lie.get("hold points", ()):
                    s.send(r, p, ("points", i), y)
        r["done"].add("deal")
        return True

    def sealed(s, r): return tuple(s.seal(r, u, s.name, *x) for u, x in enumerate(r["piece"]))

    @step("rid")
    def commit(s, rid):
        r = s.run(rid, ["trees"] if s.runs.get(rid, {}).get("new") else ["deal"], "commit")
        r["piece"] = [(s.fresh(), s.fresh()) for _ in range(1 if r["old"] else 2)]
        r["done"].add("commit")
        s.disk = wire(r)      # read only if the rule on memory is dropped
        return s.sealed(r)

    @step("rid", "g?", "rho?", "t?")
    def tag(s, rid, g=None, rho=None, t=None):
        r, rng = s.run(rid, ["trees"], "tag"), s.net.rng
        if r["old"] and not r["rec"]:
            if not isinstance(rho, bytes) or len(rho) != 32 or t is None or t.shape != (K, 256) or t.min() < 0 or t.max() >= Q:
                raise Refused("form")
            s.test(r, key_named=pk_encode(rho, power2round(t)[0]) == r["pk"])
            r.update(rho=rho, t=t)
        if not r["roles"] and (not r["old"] or g is not None and not s.form("no g")):
            if g is None or len(g) != PL or g.min() < 0 or g.max() >= Q:
                raise Refused("form")
            r["g"] = g
        for i, p in enumerate(r["dealers"]):
            if i not in r["pts"] and (s.keeps("all dealers") or (rid, p, s.name, ("points", i)) in s.net.chan):
                r["pts"][i] = s.heard(r, p, ("points", i))
        if not r["pts"] or not r["old"] and "g" not in r:
            raise Refused("not held")
        if any(x.shape != (CUT[1],) or x.min() < 0 or x.max() >= Q for x in r["pts"].values()):
            raise Refused("form")
        r["shift"] = (r["g"] + 4) % Q if "g" in r else np.zeros(PL, np.int64)
        r["x"] = np.concatenate([(sum(r["pts"].values()) - np.append(r["shift"], [0] * 7)) % Q, rng.integers(0, Q, 9), rng.integers(0, Q, 7) * s.form("pad mask")])
        r["M"] = {}
        for h in r["rest"]:
            if h not in s.lie.get("hold calls", ()):
                s.enter(r, h, s.lie.get(("column", h), 0))
        r["done"].add("tag")
        s.disk = wire(r)
        return True

    def tossers(s, r, use): return [i for i in (r["parties"] if use else r["tossers"]) if i != s.name]
    def opens(s, r, use, opened): return all(r["coms"].get(i, (0, 0))[use] == s.seal(r, use, i, *opened[i]) for i in s.tossers(r, use))

    @step("rid", "coms", "roots?")
    def first(s, rid, coms, roots=None):
        r = s.run(rid, ["commit"] + ["deal"] * bool(s.runs.get(rid, {}).get("roles")), "first")
        s.take_roots(r, roots)
        for i, p in enumerate(r["dealers"]):      # points that came after step 4, which only a party with no rule on all dealers can lack
            if "tag" in r["done"] and i not in r["pts"] and (rid, p, s.name, ("points", i)) in s.net.chan:
                r["pts"][i] = s.heard(r, p, ("points", i))
        s.need(all_commitments=set(coms) >= set(s.tossers(r, 0)), points_before_coin=not r["new"] or "tag" in r["done"] and len(r["pts"]) == len(r["dealers"]), roots_before_coin=not r["roles"] or len(r["roots"]) == len(r["dealers"]))
        if r["new"] and s.keeps("keys before coin"):
            s.keys(r)
        if r["old"] and r["roles"] and s.keeps("product before coin"):
            s.take_products(r, "product before coin")
        s.hold(r, coms)
        r["done"].add("first")
        return r["piece"][0]

    def coin(s, r, use, opened, named, rule):
        if not set(opened) >= set(s.tossers(r, use)):
            raise Refused("order")
        s.test(r, piece_opens=lambda: s.opens(r, use, opened))
        opened = {**opened, s.name: r["piece"][use]} if s.keeps("own piece") else {s.name: r["piece"][use], **opened}
        who = r["parties"] if use else r["tossers"]
        return {i: opened[i] for i in who}, named if named is not None and not s.form(rule) else tossed(r["rid"], use, [opened[i][0] for i in who])

    def chi7(s, r, j): return rng_of(r["coin"], "key", j).integers(0, Q, (313, 9))

    @step("rid", "opened", "coin?", "coms?")
    def show(s, rid, opened, coin=None, coms=None):
        r = s.run(rid, ["first"] + ["tag"] * bool(s.runs.get(rid, {}).get("new")), "show")
        s.hold(r, coms)
        r["opened"], r["coin"] = s.coin(r, 0, opened, coin, "coin formed")
        chi, out = weights(r["coin"]), dict(F={}, y={})
        r["chi"] = chi
        for i in r["roles"]:
            out["F"][i] = r["F"][i] = np.array([phi(chi, c) for c in r["f"][i]])
            if r["old"]:
                m = r["m"][i]
                out["y"][i] = r["y"][i] = (inner(s.chi7(r, i), np.append(elements(np.append(m["share"], [0] * 16))[:313], m["w"][None], 0)) + s.lie.get("y", 0)) % Q
                for p in r["rest"]:
                    s.send(r, p, ("F", i), H("F", rid, r["coin"], r["F"][i]))
            for _, p in s.pairs(r) if "hold answer" not in s.lie else ():
                s.net.answer(rid, i, p, dict(total=r["F"][i][0], masks=None))
        r["done"].add("show")
        return out

    def tags(s, r):
        r["theta"] = {s.name: phi2(r["chi"], r["x"])}
        for h in r["M"]:
            m = joined(r["M"][h])
            s.send(r, h, ("tags", 1), dict(share=phi(r["chi"], m), pad=phi2(r["chi"], m), own=phi(r["chi"], r["x"])))
        return r["theta"][s.name]

    @step("rid", "F")
    def point(s, rid, F):
        r = s.run(rid, ["show"], "point")
        s.need(one_try="F tried" not in r)
        F = {**F, **r["F"]} if s.keeps("own F") else {**r["F"], **F}
        s.need(all_F=set(F) == set(range(len(r["dealers"]))), degree=all(len(f) == r["degree"] + 1 for f in F.values()))
        sent = {j: s.heard(r, p, ("F", j)) for j, p in s.pairs(r)} if r["new"] and r["old"] else {}
        r["all F"], r["theta"], r["F tried"] = F, {}, True
        if not r["new"]:
            r["done"].add("point")
            return True
        if r["old"]:
            s.test(r, hash_of_F=lambda: all(j in F and x == H("F", rid, r["coin"], F[j]) for j, x in sent.items()))
        early = None if s.keeps("tags after the test") else s.tags(r)
        s.test(r, F_at_own_point=lambda: all(j in r["pts"] and (value(list(F[j]), r["point"][s.name]) == phi(r["chi"], r["pts"][j])).all() for j in F))
        r["done"].add("point")
        return s.tags(r) if early is None else early

    @step("rid", "theta", "turn?")
    def check(s, rid, theta, turn=1):
        r = s.run(rid, ["point"], "check")
        s.need(one_try="tried" not in r)
        turn = 1 if s.keeps("one try") else turn
        if not set(theta) >= set(r["rest"]) or any(len(x) != 7 for x in theta.values()):
            raise Refused("form")
        r["theta"] = {**{i: theta[i] for i in r["rest"]}, **r["theta"]}
        if r["new"]:
            s.keys(r)
            chi, delta, got = r["chi"], joined(r["d"]), {i: s.heard(r, i, ("tags", turn)) for i in r["rest"]}
            total = lambda i: (sum(value(list(f), r["point"][i]) for f in r["all F"].values()) - chi[0] @ r["shift"]) % Q if s.form("value formed") else got[i]["own"]
            fits = lambda sent, keys, x: sent.shape == (9, 7) and not ((sent - keys - delta[:, None] * x) % Q)[:9 if s.form("all residues") else 8].any()
            r["tried"] = True
            s.test(r, tags_of_share=lambda: all(fits(got[i]["share"], phi(chi, joined(r["keys"][i])), total(i)) for i in r["rest"]),
                   tags_of_pad=lambda: all(fits(got[i]["pad"], phi2(chi, joined(r["keys"][i])), r["theta"][i]) for i in r["rest"]))
        r["done"].add("check")
        return True

    # Step 7 of a batch, between the dealers of a move.
    def label(s, r, k, j, h, tag): return H("key tag", k if s.form("two labels") else 0, r["rid"], j, h, tag)
    def expected(s, r, j, p): return (inner(s.chi7(r, j), r["rec"]["keys"][p]) + r["R"][p] + mul(r["y"][j], r["rec"]["delta"])) % Q

    @step("rid", "y")
    def ask(s, rid, y):
        r = s.run(rid, ["show"], "ask")
        if not set(y) >= {j for j, _ in s.pairs(r)}:
            raise Refused("form")
        s.take_products(r, "not held")
        r["y"] = {**y, **r["y"]}
        for j, p in s.pairs(r):
            s.send(r, p, ("first", j), s.label(r, 1, p, s.name, s.expected(r, j, p)))
        r["done"].add("ask")
        return True

    @step("rid")
    def reply(s, rid):
        r = s.run(rid, ["ask"], "reply")
        got = {(i, p): s.heard(r, p, ("first", i)) for i in r["roles"] for _, p in s.pairs(r)}
        tau = {(i, p): (inner(s.chi7(r, i), r["rec"]["macs"][p]) + r["P"][p]) % Q for i, p in got}
        r["done"].add("reply")
        if not s.corrupt and any(x != s.label(r, 1, s.name, p, tau[i, p]) for (i, p), x in got.items()):
            r["dead"] = True
            raise Refused("first hash")
        for i, p in got:
            s.send(r, p, ("second", i), got[i, p] if "copy" in s.lie else s.label(r, 2, s.name, p, tau[i, p]))
        return True

    @step("rid")
    def columns(s, rid):
        """The piece of a dealer for the last coin."""
        r = s.run(rid, ["point"], "columns")
        s.need(responses_before_columns=all((rid, j, s.name) in s.net.answers for j, _ in s.pairs(r)))
        s.net.columns.add((rid, s.name))
        r["done"].add("columns")
        return True

    @step("rid", "roots?")
    def last(s, rid, roots=None):
        r, n = s.run(rid, ["columns"] + ["reply"] * bool(s.runs.get(rid, {}).get("old")), "last"), s.net
        s.take_roots(r, roots)
        if any((rid, j, s.name) not in n.answers or j not in r["roots"] for j, _ in s.pairs(r)):
            raise Refused("not held")
        chi, b = r["chi"], n.batch.get(rid)

        def holds(j):
            a = n.answers[rid, j, s.name]
            late = n.roots[a["masks"]][2]["mask"] if a["masks"] and not s.keeps("mask before coin") else None
            vals = lambda m: np.append(r["L"][j] * m["share"] % Q if r["old"] else m["S"][r["kept"]], m["mu"])
            return (a["total"] == r["all F"][j][0]).all() and (a["late"] or n.proves(r["roots"][j], rid, j, lambda m: ((phi(chi, vals(m)) + (m["mask"] if late is None else late) - a["total"]) % Q == 0).all()))
        claim = lambda j: n.proves(r["roots"][j], rid, j, lambda m: (inner(s.chi7(r, j), np.append(elements(np.append(m["share"], [0] * 16))[:313], m["w"][None], 0)) == r["y"][j]).all())
        if r["old"]:
            got = {j: s.heard(r, p, ("second", j)) for j, p in s.pairs(r)}
            s.test(r, claim=lambda: all(claim(j) for j in got), second_hash=lambda: all(got[j] == s.label(r, 2, p, s.name, s.expected(r, j, p)) for j, p in s.pairs(r)))
        else:
            s.test(r, last_check=lambda: not b["spoiled"] and (b["g"] == r["every_g"]).all() and (b["kept"] == r["kept"]).all() and all(n.proves(r["roots"][j], rid, j, lambda m: (m["S"] == b["vals"][j]["S"]).all()) for j, _ in s.pairs(r)))
        s.test(r, response=lambda: all(holds(j) for j in r["all F"] if j not in r["roles"]))
        r["done"].add("last")
        return True

    @step("rid", "digest?")
    def echo(s, rid, digest=None):
        r = s.run(rid, ["check"], "echo")
        s.need(echo_after_check=not r["roles"] or "last" in r["done"])
        if not r["old"]:
            digest = H("batch", rid, r["roots"], r["every_g"], r["kept"]) if r["roles"] else digest
        key = (r["rho"], r["t"]) if r["old"] else (digest, r["g"])
        coms = {i: c for i, c in {**r["coms"], s.name: s.sealed(r)}.items() if i in r["tossers"]}
        r["echo"] = H("echo", rid, key if s.form("rho in the echo" if r["old"] else "g in the echo") else 0, coms, r["opened"], r["all F"] if s.form("F in the echo") else 0, r["theta"])
        for i in r["rest"]:
            s.send(r, i, "echo", r["echo"])
        r["done"].add("echo")
        if not r["new"] and not s.corrupt:
            del s.runs[rid]
        return digest or True

    def echoes(s, r, label, who, own, every, equal):
        came = [i for i in who if (r["rid"], i, s.name, label) in s.net.chan]
        s.need(**{every: came == who})
        s.test(r, **{equal: lambda: all(s.heard(r, i, label) == own for i in came)})

    @step("rid")
    def second(s, rid):
        r = s.run(rid, ["echo"], "second")
        s.echoes(r, "echo", r["others"], r["echo"], "all_echoes", "echoes_equal")
        r["done"].add("second")
        return r["old"] is not None or r["piece"][1]

    @step("rid", "opened?", "rho?", "coms?")
    def image(s, rid, opened=None, rho=None, coms=None):
        r = s.run(rid, ["echo"], "image")
        s.need(echoes_before_image="second" in r["done"])
        if not r["old"]:
            s.hold(r, coms)
            r["rho"] = s.coin(r, 1, opened or {}, rho, "rho formed")[1][:32]
        r["A"] = expand_a(r["rho"])
        r["image"] = image(r["A"], r["x"])
        r["done"].add("image")
        return r["image"]

    def mixed(s, r, x): return (r["w"] @ x.reshape(x.shape[:-2] + (-1,)).T % Q).T

    @step("rid", "images", "named?")
    def weigh(s, rid, images, named=None):
        r = s.run(rid, ["image"], "weigh")
        if not set(images) >= set(r["rest"]):
            raise Refused("order")
        s.need(form_of_images=set(images) <= set(r["parties"]) and all(x.shape == (K, 256) and 0 <= x.min() and x.max() < Q for x in images.values()))
        images = r["images"] = {**images, s.name: r["image"]} if s.keeps("own image") else {s.name: r["image"], **images}
        head = r["parties"][:r["T"]]
        pts, ys = [r["point"][i] for i in head], [images[i] for i in head]
        s.test(r, degree_of_images=lambda: all((at(pts, ys, r["point"][i]) == images[i] % Q).all() for i in r["parties"][r["T"]:]), old_t=lambda: not r["old"] or (at_zero(pts, ys) == r["t"]).all())
        r["new t"] = at_zero(pts, ys)
        r["w"] = named if named is not None and not s.form("image weights formed") else rng_of("weights", rid, r["rho"], images if s.form("weights read images") else 0).integers(0, Q, (9, K * 256))
        for h in r["rest"] if "hold sums" not in s.lie else ():
            s.send(r, h, "sums", s.mixed(r, image(r["A"], joined(r["M"][h]))))
        r["done"].add("weigh")
        return True

    @step("rid")
    def final(s, rid):
        r = s.run(rid, ["weigh"], "final")
        s.need(echoes_before_last_echo="second" in r["done"])
        came, delta = [i for i in r["rest"] if (rid, i, s.name, "sums") in s.net.chan], joined(r["d"])
        s.need(all_sums=came == r["rest"])
        s.test(r, tags_of_image=lambda: all((s.heard(r, i, "sums") == (s.mixed(r, image(r["A"], joined(r["keys"][i]))) + delta[:, None] * s.mixed(r, r["images"][i] % Q)) % Q).all() for i in came))
        r["end"] = H("end", rid, r["rho"], r["images"])
        for i in r["rest"]:
            if i not in s.lie.get("hold end", ()):
                s.send(r, i, "end", r["end"])
        r["done"].add("final")
        return True

    @step("rid")
    def store(s, rid):
        r = s.run(rid, ["final"], "store")
        s.echoes(r, "end", r["rest"], r["end"], "all_last_echoes", "last_echoes_equal")
        pk = pk_encode(r["rho"], power2round(r["new t"])[0])
        if not r["old"]:
            s.need(one_record=all(x["pk"] != pk for x in s.records))
        elif not s.keeps("old record stays"):
            s.records = [x for x in s.records if x["pk"] != pk]
        kid = flow(64, "kid", pk, r["images"], r["parties"], r["T"], r["profile"], r["echo"])
        s.records.append(dict(pk=pk, rho=r["rho"], t=r["new t"], share=r["x"][:PL], x=elements(r["x"]), delta=joined(r["d"]), digits=r["d"], macs={h: packed(joined(m)) for h, m in r["M"].items()},
                              keys={i: packed(joined(k)) for i, k in r["keys"].items()}, kid=kid, origin=rid, parties=r["parties"], T=r["T"], profile=r["profile"], point=r["point"][s.name]))
        s.net.reports.setdefault(s.name, []).append(dict(kid=kid, old=r["old"], pk=pk, parties=r["parties"], T=r["T"], profile=r["profile"]))
        del s.runs[rid]
        return kid

    def agree(s, kid, parties):
        """A word of the caller of a holder that takes no step in the move."""
        s.agreed.add((kid, tuple(parties)))

    @step("kid", "parties", "new")
    def erase(s, kid, parties, new):
        """The caller drops an old record on reports, which come on an authentic path from each party."""
        got = list({p: x for p in parties for x in s.net.reports.get(p, ()) if x["kid"] == new}.values())
        if not s.record(kid) or not got or any(x != got[0] for x in got) or got[0]["parties"] != tuple(parties):
            raise Refused("reports")
        s.need(agreed_list=any(x == tuple(parties) and (k == kid or not s.keeps("agreed for this kid")) for k, x in s.agreed), all_reports=len(got) == len(parties), report_names_old=got[0]["old"] == kid)
        s.records = [x for x in s.records if x.get("kid") != kid]
        s.runs = {k: r for k, r in s.runs.items() if r["old"] != kid}
        return True
