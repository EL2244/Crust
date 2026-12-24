"""A holder for coverings_inputs.py: profiles, set-ups, deals, the store and batches (Tables A to C in proofs/seed-engine-coverings.md).

A field that ends in ? may be left out. Senders, windows and holders of dithers are picks. The others are copies, which the holder drops while it keeps the rule that forms the value.
A corrupt holder runs the same code with no named test.
"""
from _coverings_world import *

LANES = (0, -1)
spread = lambda j, xs: sum((x * prod((j + 1 - b) * inv(a - b) for b in LANES if b != a) for a, x in zip(LANES, xs)), Lin())
terms_of = lambda p, role, S, run, fam: dict(role=role, holders=p.keys, f=p.f, d=p.d, family=fam, S=S and tuple(S), run=run)
named = lambda net, t, *x: H("setup", t if net.on("name terms") else t["run"], *x)


def bit(use, *name):
    """True for values that stand for bits or for elements of a field of characteristic two. There two equal pieces cancel, and in residues they add."""
    k = name[0] if use == "mask" else name
    return k[:1] in [(x,) for x in ("B", "top", "cell", "u", "a", "b", "dither", "kappa")] or k[:2] in (("mv", "W"), ("tag", 1), ("K", 1)) or use == "release" and k[2] == 0


def maker(U, n):
    out = [j for j in range(n) if j not in U]
    return out[sum(U) % len(out)], out[(sum(U) + 1) % len(out)]


def roles(s, p, q):
    """Roles of a batch, from profile and request. Windows for tags and holders of dithers may be picked."""
    S, pre, copy = q["S"], q["pre"], lambda k, rule, x: q[k] if not s.net.on(rule) and k in q else x
    low = p.f if p.low else p.d
    s.need(turn=q["turn"] in range(p.N if p.free else len(p.code)))
    who = arc(pre, len(p.code[0]), q["turn"]) if p.free else p.leaders or dict(enumerate(p.code)).get(q["turn"]) or tuple(sorted((j + q["turn"]) % p.N for j in p.code[0]))      # a turn with no entry shifts the first one
    r = dict(dealers=tuple(copy("dealers", "form dealers", who)), wide=arc(pre, p.count("wide", 2 * p.d + 1), 1), narrow=arc(pre, p.count("narrow", p.d + 1), 2),
             move=q.get("senders", arc(pre, p.count("move", p.wide + 1))), Z=copy("Z", "form parts", p.parts or {}))
    r["low tag"], r["top tag"] = q.get("windows", [arc(pre, 2 * p.d + 1, 3)] * 2)
    r["gate"] = tuple(sorted(set(who) | set(arc([j for j in pre if j not in who], p.count("gate", p.d + 1) - len(who))))) if p.form == "run" else ()
    if q["kind"] == "att":
        r.update(dither=q.get("dither", S[:p.d + 1]), openers=S[:p.count("openers", max(low, len(S) // 2) + 1)], keepers=S[:p.count("keepers", low + 1)], bare=S[:p.count("bare", p.d + 2)])
    inside = lambda k, n, of: len(set(r[k])) == len(r[k]) >= n and set(r[k]) <= set(of)
    s.need(dealers_prepare=q["kind"] != "att" or set(r["dealers"]) <= set(pre), panel_with_products=inside("wide", 2 * p.d + 1, pre), window=all(inside(k, 2 * p.d + 1, pre) for k in ("low tag", "top tag")), narrow_panel=inside("narrow", p.d + 1, pre),
           senders_of_a_move=not p.low or inside("move", p.wide + 1, pre), senders_of_a_gate=p.form != "run" or inside("gate", p.d + 1, pre))
    if q["kind"] == "att":
        s.need(holders_of_dithers=inside("dither", p.d + 1, S), openers=inside("openers", low + 1, S), keepers=inside("keepers", low + 1, S), packed_senders=p.form != "packed" or inside("bare", p.d + 2, S))
    return r


def places(p, q, r):
    """Rounds of places (name, kind, senders, low mask)."""
    kind, new = q["kind"], q["kind"] == "att" and not q["core"]
    n = {"key": 1 + p.N * (p.tags + (p.form == "packed")), "move": 0, "kit": 1, "att": int(new)}[kind] * p.fold
    check = [[(("level", m), "kept", r["wide"], False) for m in range(1, 2 * n + 1)], [(("open",), "open", r["narrow"], False)]] if n else []
    if kind == "key":
        one = [(("in", j, i), "input", (j,), False) for j in p.all for i in range(2)] if p.form == "packed" else []
        two = [(("note", j), "note", (j,), False) for j in p.all if one] + [(("gam",), "kept", r["wide"], False)] + [(("sig", v), "kept", r["wide"], False) for v in p.all if p.tags]
        two += [(("use", j), "kept", r["wide"], False) for j in p.all if one] + [(("t",), "open", r["narrow"], False)] * ("public key" in p.program)      # a gate on each second input, and a public value
        return [one, two] + check
    if kind == "move":
        return [[(("mv", x), "kept", r["move"], True) for x in ("s", "gam")]]
    if kind == "kit":
        return [[(("cell",), "kept", r["wide"], False)]] + check
    one = [(("B", i), "input", (j,), False) for i, j in enumerate(r["dealers"]) if new and p.form not in ("packed", "run")] + [(("gate",), "sum", r["gate"], False)] * (p.form == "run")
    two = [(("top",), "kept", r["wide"], False)] * new + [(("J",), "sum", q["S"], False)] * (p.form != "run")
    three = [(("mv", x), "kept", r["move"], True) for x in ["core"] * new + ["W"] if p.low] + [(("tag", i, v), "loose", r["top tag" if i else "low tag"], False) for v in q["S"] for i in range(2) if p.tags]
    return [one, two, three] + check


def parts(r, n, row):
    """The part of each kept place and input of round n."""
    Z = r["Z"].get(n, [])
    fit = lambda i, x: next((k % len(Z) for k in range(i, i + len(Z)) if x[1] != "input" or x[2][0] not in Z[k % len(Z)]), 0)
    return {x[0]: fit(i, x) for i, x in enumerate(y for y in row if y[1] in ("input", "kept") and y[0][0] != "level" and y[0][::2] != ("in", 0))} if Z else {}


class Holder(Party):
    def __init__(s, net, me, corrupt=False):
        super().__init__(net, me, corrupt)
        s.me, s.profs, s.runs, s.setups, s.admitted, s.keys, s.moves, s.own = me, {}, {}, {}, {}, {}, {}, s.fresh()
        s.restart()

    def restart(s, build=lambda fam: fam):
        old = getattr(s, "items", {})
        s.salt, s.b, s.items, s.su, s.att, s.ok = None, None, {} if s.keeps("restart") else {k: v | dict(state="free") for k, v in old.items()}, None, {}, set()
        for name, t in list(s.setups.items()):      # the families are formed again, perhaps by a new build, and seeds are read by their places
            fam = build(t["p"].family(t["role"], t["S"]))
            if s.keeps("stored family") and fam != t["family"]:
                del s.setups[name]
            elif fam != t["family"]:
                stored = [t["seeds"].get(V) for V, _ in t["family"] if s.me not in V]
                t.update(family=fam, seeds=dict(zip([V for V, _ in fam if s.me not in V], stored + [bytes(32)] * len(fam))))

    @step("fields")
    def take_profile(s, fields):
        p = Prof(**fields)
        test_profile(s, p)
        s.profs[p.hash] = p
        return p.hash

    def terms(s, prof, role, S, run, family):
        p = held(s.profs, prof)
        s.need(role=role == "U" or role == "V" and p.low or role in ("plus", "both") and p.plus is not None, S_at_a_setup=role != "V" or p.admits(S), run_on_the_list=held(s.runs, run)["list"] == p.keys)
        return p, terms_of(p, role, S, run, family if not s.net.on("form terms") and family is not None else p.family(role, S))

    @step("prof", "role", "S", "run", "first", "family?")
    def setup_salt(s, prof, role, S, run, first, family=None):
        p, t = s.terms(prof, role, S, run, family)
        s.su = dict(t=t, salt=s.fresh(), p=p, first=first, stage="salt")
        return s.su["salt"]

    def stage(s, was):
        """The set-up in work. A refusal ends it."""
        u, s.su = s.su or held({}, 0), None
        s.need(each_step_once=u["stage"] == was)
        return u

    @step("salts")
    def setup_send(s, salts):
        u = s.stage("salt")
        if salts[s.me] != u["salt"]:
            raise Refused("own salt")
        t, k, n = u["t"], s.runs[u["t"]["run"]]["keys"], u["p"].N
        u["name"] = named(s.net, t, salts)
        u["label"] = u["name"] if s.net.on("labels name the set-up") or not u["first"] else u["first"]
        u["seeds"], out = {}, {v: [] for v in range(n)}
        for U, _ in t["family"]:
            a, b = maker(U, n)
            if s.me in (a, b):
                u["seeds"][U] = s.net.F(k[a + b - s.me], "key", u["name"], U)
            for v in range(n) if s.me == a else ():
                if v not in U and v not in (a, b):
                    pad = s.net.F(k[v], "send", u["label"], s.me, v, U if u["p"].reading == "pads name sets" else len(out[v]))
                    s.net.rule((pad,), u["seeds"][U]); s.net.rule((u["seeds"][U],), pad)
                    out[v].append(xor(pad, u["seeds"][U]))
        s.su = u | dict(stage="sent")
        return out

    def both(s, u, l): return H([H(u["seeds"][U], u["name"], U) for U, _ in u["t"]["family"] if s.me not in U and l not in U])

    @step("sent")
    def setup_echo(s, sent):
        u, at = s.stage("sent"), {}
        k = s.runs[u["t"]["run"]]["keys"]
        for U, _ in u["t"]["family"]:
            a, b = maker(U, u["p"].N)
            if s.me not in U and s.me not in (a, b):
                i = at[a] = at.get(a, -1) + 1
                u["seeds"][U] = xor(held(dict(enumerate(sent[a])), i), s.net.F(k[a], "send", u["label"], a, s.me, U if u["p"].reading == "pads name sets" else i))
        s.su = u | dict(stage="echoed")
        return {l: H(k[l], "echo", u["name"], s.me, l, s.both(u, l)) for l in k}

    @step("macs")
    def setup_store(s, macs):
        u = s.stage("echoed")
        k = s.runs[u["t"]["run"]]["keys"]
        if any(macs[l] != H(k[l], "echo", u["name"], l, s.me, s.both(u, l)) for l in k):
            raise Refused("echo")
        return s.keep(u["name"], u["t"], u["seeds"], "run", u["p"])

    def keep(s, name, t, seeds, origin, p):
        s.setups[name] = dict(t, seeds=seeds, origin=origin, p=p)
        if s.corrupt:
            s.net.tell(*seeds.values()); s.net.close()
        return name

    @step("link", "prof", "role", "S", "run", "terms", "salt", "seeds")
    def take_setup(s, link, prof, role, S, run, terms, salt, seeds):
        p, t = s.terms(prof, role, S, run, terms["family"])
        s.need(named_dealer=(role, link) in p.dealers.items(), terms_of_a_deal=terms == t, seeds_of_a_deal=set(seeds) == {U for U, _ in t["family"] if s.me not in U})
        return s.keep(named(s.net, t, link, salt), t, seeds, (role, link), p)

    @step("kid", "prof", "name")
    def admit(s, kid, prof, name):
        """The caller admits each set-up that the holder has stored."""
        p, t, old = held(s.profs, prof), held(s.setups, name), s.admitted.get(kid, [])
        terms, run = terms_of(p, t["role"], t["S"], t["run"], p.family(t["role"], t["S"])), s.runs[t["run"]]
        s.need(admitted_terms=terms == {k: t[k] for k in terms}, list_at_admission=run["list"] == p.keys, dealer_at_admission=t["origin"] in ("run", *p.dealers.items()),
               origin_of_a_run=run["origin"] in ("run", p.dealers.get("pairs")), first_is_U=old or t["role"] in ("U", "both"), one_run=not old or held(s.setups, old[0])["run"] == t["run"])
        s.admitted.setdefault(kid, []).append(name)
        return True

    @step("link", "prof", "copy", "salt", "points", "val", "setup")
    def take_key(s, link, prof, copy, salt, points, val, setup):
        s.need(profile_of_a_deal=copy == prof, a_deal_in_the_profile=s.profs[prof].origin == "deal")
        kid = H("dealt", link, salt, copy, setup)
        if link != "dealer" or kid in s.keys or setup not in s.admitted.get(prof, []):
            raise Refused("base")
        s.keys[kid], s.admitted[kid] = dict(p=s.profs[prof], w=points, val=val, dealt=True), [setup]
        return kid

    @step("name")
    def erase(s, name):
        """On its caller's word, the seeds outside the first family go."""
        t = held(s.setups, name)
        t["seeds"] = {U: k for U, k in t["seeds"].items() if U in t["p"].U}
        return True

    @step("kid", "setups")
    def draw_salt(s, kid, setups):
        s.need(admitted=all(x in s.admitted.get(kid, []) for x in setups), stored_first=all(x in s.setups for x in setups))
        s.salt = (kid, setups, s.fresh())
        return s.salt[2]

    def source(s, b, use, *name, low=False, owner=None, owned=False, fam=None, slot=0, mine=False):
        """The point of a source, and its value if this holder owns it. mine gives the signers' form."""
        p, su = b["p"], [held(s.setups, x) for x in b["setups"]]
        t = su[-1] if low or owned and len(su) > 1 else su[0]
        members = t["family"] if low or owned or t["role"] != "both" else p.family("U")
        point, value = Lin(), Lin()
        for U, A in members:
            if owner not in U and (fam is None or U in fam) and s.me not in U:
                if U not in t["seeds"] and not s.keeps("erased seed"):
                    continue
                x = s.net.draw(held(t["seeds"], U), use, b["name"], owned, *name)
                x = x * 0 if bit(use, *name) and sum(V == U for V, _ in members) == 2 else x
                point, value = point + x * phi(A if mine else U, s.me, slot), value + x
        return point, value

    def pad(s, b, who, *label):
        k = s.runs[s.setups[b["setups"][0]]["run"]]["keys"]
        return sum((s.net.draw(k[l], b["setups"][0], min(l, s.me), max(l, s.me), *label, pad=1) * (1 if s.me < l else -1) for l in who if l != s.me), Lin())

    @step("kind", "kid", "setups", "salts", "pre", "S", "turn", "core", "move", "senders?", "windows?", "dither?", "dealers?", "Z?")
    def request(s, **q):
        kid, setups, salt = s.salt or held({}, 0)
        key = s.keys.get(q["kid"]) or dict(p=held(s.profs, q["kid"]), w={})
        p, S, su = key["p"], q["S"], [held(s.setups, x) for x in q["setups"]]
        if q["salts"].get(s.me) != salt or q["kid"] != kid or set(q["salts"]) != set(q["pre"]) or (q["kind"] == "key") != (q["kid"] in s.profs):
            raise Refused("base")
        wants = ["U"] + ["plus"] * (q["kind"] == "key" and p.plus is not None) + ["V"] * (q["kind"] != "key" and p.low)
        s.need(origin_of_the_key=q["kind"] != "key" or p.origin == "run", setups_of_the_salt=q["setups"] == setups, roles_of_setups=[t["role"] for t in su] == wants or [t["role"] for t in su] == ["both"] and "V" not in wants,
               preparers=len(set(q["pre"])) == len(q["pre"]) == (p.N if q["kind"] == "key" else p.M), program=q["kind"] in ("key", "att") or p.low or q["kind"] == "kit" and p.form == "second",
               S_admitted=q["kind"] == "key" or p.admits(S) and set(S) <= set(q["pre"]), S_of_the_setup=not p.low or q["kind"] == "key" or su[-1]["S"] == tuple(S))
        r = roles(s, p, q)
        rounds, b = places(p, q, r), dict(p=p, q=q, r=r, key=key, setups=q["setups"], w=dict(key["w"]), mine={}, rows=[], n=0, val={}, got={}, signer=s.me in S)
        for n, row in enumerate(rounds, 1):
            Z, part = r["Z"].get(n, []), parts(r, n, row)
            s.need(U1=all(x[2][0] not in Z[part[x[0]]] for x in row if x[1] == "input" and x[0] in part), low_part=all(len(set(Z[part[x[0]]]) & set(S)) <= p.f for x in row if x[3] and Z))
        if q["core"]:
            it = held(s.items, q["core"])
            s.need(carried_setups=it["setups"] == q["setups"], carried_S=it["S"] == S, carried_openers=it["openers"] == r["openers"])
            locks = b["signer"] or p.reading == "all signers of a block lock" and s.me in it["S"]
            if it["kid"] != kid or it["state"] != "free" and locks and not s.corrupt or b["signer"] and it["core"] is None:
                raise Refused("base")
        reads = p.low and q["kind"] == "att" and not key.get("dealt")
        s.need(empty_move=reads or not q["move"])
        if reads and b["signer"]:
            m = held({k: v for k, v in s.moves.items() if "replaced" not in v}, q["move"])
            s.need(move_kid=m["kid"] == kid, move_S=m["S"] == S, move_setups=m["setups"] == q["setups"])
        if q["core"]:
            it["state"], b["w"]["top"], b["core"] = "locked" if locks else it["state"], it["top"], it.get("core")      # signers of the request test and lock, as in row B12 of proofs/serac-variants-joined.md
        b.update(rounds=rounds, name=H("name", {k: v for k, v in q.items() if k != "move" or s.net.on("name move")}))
        s.salt, s.b, b["g"] = None, b, b["name"]
        k = s.runs[su[0]["run"]]["keys"]
        b["join"] = {v: H(k[v], "join", b["name"], v, s.me) for v in q["pre"] if v != s.me}
        return {v: H(k[v], "join", b["name"], s.me, v) for v in b["join"]}

    def start(s, b):
        """Sources, at Join."""
        p, q, r, w, src = b["p"], b["q"], b["r"], b["w"], lambda *a, **k: s.source(b, "src", *a, **k)
        if q["kind"] == "key":
            w["s"], w["err"] = src("s")[0], src("err")[0]
            w["sp"] = spread(s.me, [w["s"], src("s2", slot=-1)[0]])
            for v in p.all if p.tags else ():
                for i in range(2):
                    w["K", i, v], x = src("K", i, v, owner=v, owned="plain tags" not in p.program)
                    b["val"].update({("K", i): x} if v == s.me else {})
            b["val"]["piece"] = s.net.draw(s.own, "piece", b["name"])
            for j in p.all if p.form == "packed" else ():
                w["nu", j], x = src("nu", j, owner=j, owned="plain link" not in p.program)
                b["val"].update({"nu": x} if j == s.me else {})
        if q["kind"] == "kit":
            w["a"], w["b"], b["mine"]["r"] = src("a")[0], src("b")[0], src("r", low=p.low, mine=True)[0]
        if q["kind"] == "att":
            w["y"], w["u"], w["mu"] = src("y")[0], src("u", low="low factor" in p.program)[0], src("mu")[0]
            w.update({("x", i): src("x", i)[0] for i in range(p.more)})
            for i, j in enumerate(r["dealers"]):
                fam = p.group(r["dealers"], i) if p.leaders or p.form == "run" else None
                (w["xi", i], x), w["xi2", i] = src("xi", i, owner=j, fam=fam), src("xi2", i, owner=j, slot=-1)[0]
                b["val"].update({("xi", i): x} if j == s.me else {})
            w["set"] = src("set", fam=[p.named])[0] if p.leaders else Lin()
            w["dither"] = sum((src("dither", l, owner=l)[0] for l in r["dither"]), Lin())
            for v in q["S"] if "fresh tags" in p.program else ():
                w["K", 1, v], x = src("kappa", v, owner=v)
                b["val"].update({("K", 1): x} if v == s.me else {})

    def form(s, b, name):
        """The form of a place on the points of this holder, as a pair of factors or a wire."""
        w, p, k = b["w"], b["p"], name[0]
        if k == "level":
            n = len(b["X"])
            return times(*(sum((x * node(i, n, name[1]) for i, x in enumerate(v)), Lin()) for v in (b["X"], b["Y"])))
        if k in ("mv", "open"):
            return b["X"] if k == "open" else w["top"] if name[1] == "W" and "mixed output" in p.program else w[name[1]]
        return {"gam": lambda: (w["s"], w["s"]), "sig": lambda: (w["K", 0, name[1]], w["s"]), "cell": lambda: (w["a"], w["b"]), "top": lambda: (w["core"], w["u"]),
                "use": lambda: (w["in", name[1], 1], w["s"]), "t": lambda: w["s"] * 5 + w["err"],
                "tag": lambda: (w["K", name[1], name[2]], w["W" if name[1] else "core"])}[k]()

    def send(s, b):
        p, q, w, n, out = b["p"], b["q"], b["w"], b["n"] + 1, {}
        if n > len(b["rounds"]):
            return s.verdict(b)
        b["sent"], b["mask"] = {}, {}
        for name, kind, who, low in b["rounds"][n - 1]:
            owned = name[0] == "in" and "plain masks" not in p.program and not (name[2] and "two kinds" in p.program)
            mu, known = s.source(b, "mask", name, low=low, owner=who[0] if kind == "input" else None, owned=owned) if kind in ("input", "kept", "loose") else (Lin(), 0)
            b["mask"][name] = mu
            if s.me not in who:
                continue
            if kind in ("input", "note"):
                x = b["val"]["piece"] if name[0] == "in" else b["val"]["xi", name[1]] if kind == "input" else b["val"]["piece"] * number(b["g"], "link") - b["val"]["nu"]
                out[name] = b["sent"][name] = x - known
                continue
            if kind == "sum":
                mine = [b["val"]["xi", i] for i, j in enumerate(b["r"]["dealers"]) if j == s.me] if name[0] == "gate" else [s.net.draw(s.own, "noise", b["name"])]
                term = sum(mine, Lin()) - (w["mu"] if name[0] == "gate" else b.get("core") or w["core"]) * weight(s.me, who)
            else:
                x = s.form(b, name)
                term = ((times(*x) if isinstance(x, tuple) else x) - mu) * weight(s.me, who)
            out[name] = term + s.pad(b, who, "pad", n, b["g"], name)
        return out

    @step("macs")
    def join(s, macs):
        b = s.b or held({}, 0)
        if macs != b["join"]:
            s.b = None
            raise Refused("join")
        s.start(b)
        return s.send(b)

    @step("public", "cut", "private")
    def round(s, public, cut, private):
        b = s.b or held({}, 0)
        p, q, w = b["p"], b["q"], b["w"]
        n = b["n"] = b["n"] + 1
        row, s.b = b["rounds"][n - 1], None
        Z, part = b["r"]["Z"].get(n, []), parts(b["r"], n, row)
        own, hashes, e = {k: s.net.value(v) for k, v in b["sent"].items()}, [], dict(public)
        if set(public) != {x[0] for x in row if x[1] != "loose" and x[0] not in part} or set(private) != {x[0] for x in row if x[1] == "loose" and x[0][2] == s.me} or len(cut) != len(Z):
            raise Refused("form")
        e.update({k: v for k, v in own.items() if k not in part})
        for i, x in enumerate(cut):
            s.need(no_hash_in_place=s.me in Z[i] or isinstance(x, dict))
            if isinstance(x, dict):
                if s.me in Z[i] or set(x) != {k for k in part if part[k] == i}:
                    raise Refused("form")
                x = x | {k: v for k, v in own.items() if k in x}
                e.update(x)
            hashes.append(H("part", n, b["g"], i, x) if isinstance(x, dict) else x)
        before, b["g"] = b["g"], H("chain", n, b["g"], {k: v for k, v in e.items() if k not in part}, hashes if s.net.on("chain reads hashes") else 0)
        b["got"].update(private)
        for name, kind, who, low in row:
            z = Z[part[name]] if name in part else ()
            x = e.get(name, 0)
            if kind in ("input", "kept"):
                w[name] = b["mask"][name] + x * phi(z, s.me)
            if low and b["signer"]:
                b["mine"][name[1]] = s.source(b, "mask", name, low=True, mine=True)[0] + x * phi([j for j in z if j in q["S"]], s.me) * (not getattr(s, "mask_only", False))
            if kind == "loose":
                w[name] = b["mask"][name]
            elif name[0] in ("gam", "sig", "cell", "top", "use"):
                b["rows"].append((*s.form(b, name), w[name]))
                w[name[0] if len(name) == 1 else name] = w[name]
            elif name[0] in ("mv", "B", "note", "gate", "t"):
                b["val"].update({"t": x} if name[0] == "t" else {})
                b["rows"].append({"mv": lambda: s.form(b, name) - w[name], "t": lambda: s.form(b, name) - x, "B": lambda: w[name] - w["xi", name[1]], "note": lambda: w["nu", name[1]] + x - w["in", name[1], 0] * number(before, "link"),
                                  "gate": lambda: sum((w["xi", i] for i in range(len(b["r"]["dealers"]))), Lin()) - w["mu"] - x}[name[0]]())
                w.update({"m": w["mu"] + x} if name[0] == "gate" else {})
        if q["kind"] == "att" and n == 1 and not q["core"]:
            many = range(len(b["r"]["dealers"]))
            w["core"] = s.source(b, "src", "core")[0] if p.form == "run" else sum((w["xi" if p.form == "packed" else "B", i] * p.column(i) for i in many), w["set"])
            w["corep"] = spread(s.me, [w["core"], sum((w["xi2", i] for i in many), Lin())])
        if q["kind"] == "att" and n == 2:
            w.setdefault("core", b.get("core"))
            w["W"] = w["top"] * (e.get(("top",), 0) if "scaled" in p.program else 1) + w["dither"]
        last = len(b["rounds"]) - 2 * (b["rounds"][-1][:1] == [(("open",), "open", b["r"]["narrow"], False)])
        if n == last:
            om = [number(b["g"], "weight", i) for i in range(len(b["rows"]))]
            prods = [(o, x) for o, x in zip(om, b["rows"]) if isinstance(x, tuple)]
            b["X"], b["Y"] = [x[0] * o for o, x in prods] + [s.source(b, "last")[0]], [x[1] for _, x in prods] + [Lin()]
            b["Z"] = sum((x[2] * o if isinstance(x, tuple) else -x * o for o, x in zip(om, b["rows"])), Lin())
            b["tested"] = [Lin(s.net.value(sum((times(x, y) for x, y in zip(b["X"][:-1], b["Y"])), Lin()) - b["Z"])) if prods else b["Z"]]
        elif n == last + 1:
            m, z = len(b["X"]), number(b["g"], "fold")
            G = [w["level", i] for i in range(1, 2 * m - 1)]
            G = [b["Z"] - sum(G[:m - 1], Lin())] + G
            b["X"], b["Y"] = (sum((x * node(i, m, z) for i, x in enumerate(v)), Lin()) for v in (b["X"], b["Y"]))
            b["Z"] = sum((x * node(i, 2 * m - 1, z) for i, x in enumerate(G)), Lin())
        elif n == last + 2:
            b["tested"] = [b["X"] - e["open",], b["Y"] * e["open",] - b["Z"]]
        s.b = b
        return s.send(b)

    def verdict(s, b):
        pre = b["q"]["pre"]
        m = {v: sum((times(s.source(b, "blind", v, i)[0], x) for i, x in enumerate(b["tested"])), Lin()) * weight(s.me, pre) + s.pad(b, pre, "verdict", b["g"], v) for v in pre}
        b["m"] = m.pop(s.me)
        return m

    @step("total")
    def finish(s, total):
        b, s.b = s.b or held({}, 0), None
        p, q, w, g, mine = b["p"], b["q"], b["w"], b["g"], b["mine"]
        ok = (s.net.value(b["m"]) + total) % PRIME == 0
        if q["kind"] == "move":
            s.need(own_pass=ok)
        elif not ok and not s.corrupt:
            raise Refused("verdict")
        rec = dict(kid=q["kid"], S=q["S"], setups=q["setups"], state="free", p=p)
        if q["kind"] == "key":
            kid = H("keyname", g)
            s.keys[kid] = dict(p=p, w={k: v for k, v in w.items() if k in ("s", "sp", "gam") or k[0] in ("K", "sig")}, val=b["val"])
            s.admitted[kid] = q["setups"][:1]
            return kid
        if q["kind"] == "move" and b["signer"]:
            if not s.keeps("a move stays") and not s.corrupt:      # one slot for a key and S: later requests must name the new move, and earlier attempts read its points
                for m in s.moves.values():
                    m.update(mine | dict(replaced=True) if (m["kid"], m["S"]) == (q["kid"], q["S"]) else {})
            s.moves[g] = rec | mine
        if q["kind"] == "kit" and b["signer"]:
            s.items[g, "kit"] = rec | mine
        if q["kind"] == "att":
            core = q["core"] or (g, "core")
            if b["signer"] or not q["core"]:
                s.items[core] = rec | dict(top=w["top"], openers=b["r"]["openers"], core=(mine.get("core") or b.get("core") if p.low else w["core"]) if b["signer"] or not p.low else None, state=("bound", g))
            W = mine.get("W", Lin()) + w["dither"] * ("mixed output" in p.program) if p.low else w["W"]
            if b["signer"] or p.form == "run":
                s.att[g] = rec | dict(W=W, core=core, y=w["y"], r=b["r"], move=q["move"], g=g, w=w, got=b["got"], val=b["val"], pre=q["pre"], state="ready")
        return g
