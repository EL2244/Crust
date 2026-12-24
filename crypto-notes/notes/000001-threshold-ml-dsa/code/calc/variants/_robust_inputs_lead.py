"""The coordinator and the judge of proofs/tables-large-robust.md, for tables_robust_inputs.py. An honest one makes the tests of Tables D and E that section 8 there names."""
import copy

from _robust_inputs_party import *

SEEN = ("lists", "terms", "blind", "mu", "point", "audit")


class Event(Exception):
    def __init__(s, how, who, why): s.how, s.who, s.why = how, sorted(set(who)), why


class Fail(Exception):
    """A test of the coordinator has failed."""


def differs(A, mine, sent):
    if isinstance(mine, dict):
        return not isinstance(sent, dict) or any(k not in sent or differs(A, x, sent[k]) for k, x in mine.items())
    return not A.same(mine, sent)


def replay(net, A, prof, j, took, sent, keys, points):
    """The first round in which a message of j differs from its code on these keys and replies."""
    t, rid = Holder(net, A, j, prof, shadow=True), named(took[0][1])
    t.shown, t.points = keys, points
    for i, ((name, msg), out) in enumerate(zip(took, sent)):
        mine = t.join(req=msg) if i == 0 else getattr(t, name)(rid=rid, **msg)
        if mine is None or any(mine[k] and differs(A, mine[k], out.get(k)) for k in SEEN if k in mine):
            return i


def replay_list(net, A, prof, pk, j, v, keys, pts, sent):
    """True if a message of List, Number, Release or the refusal differs."""
    t = Holder(net, A, j, prof, shadow=True)
    t.shown, v = keys, dict(v, sub={})
    pick = A.pick(pk, v["mu"], v["w"], v["star"], v["d1"])
    if 2 in sent and ((sent[2] == "none") != (pick is None) or pick and pick != v["pick"]):
        return True
    code = {1: lambda: t.m1(v, pts["coin"]), 2: lambda: t.m2(v, pts["coin"], pts["blind"], pts["point"], pts["key"]), 3: lambda: t.m3(v, pts["b"], pts["blind"], pts["z"], pts["lock"]), "refusal": lambda: t.m4(v, pts["b"], pts["short"])}
    return any(differs(A, code[u](), sent[u]) for u in keys if u in sent and sent[u] != "none")


class Lead(Party):
    def __init__(s, net, A, prof, cheats=(), corrupt=False, late=(), more=0):
        """A committee on a dealt key and one run of pair keys. With more, the record of the caller also lists corrupt parties that hold no share, and a run with them is offered."""
        super().__init__(net, "coordinator", corrupt)
        s.A, s.prof, s.N, s.f, s.T, s.Q, s.C = A, prof, prof["N"], prof["f"], prof["T"], prof["N"] - prof["f"], sorted(cheats)
        s.P = {j: Holder(net, A, j, prof, j in cheats or j > s.N) for j in range(1, s.N + more + 1)}
        s.good, s.named, s.late, s.record, s.hashes, s.runs, s.stock = [j for j in range(1, s.N + 1) if j not in cheats], set(), set(), {}, {}, [], dict(attempt=[], kit=[])
        s.pk, pts = A.keygen()
        s.vks = {}
        s.kid, s.code = H("kid", s.pk), Holder(net, A, 0, prof, shadow=True)
        for j, p in s.P.items():
            p.listed, p.links["lead"] = {l: H(o.vk) for l, o in s.P.items()}, p.fresh()
            net.tell(*[p.links["lead"]] * corrupt)
            if j in pts and j not in late:
                p.hold(s.kid, s.pk, pts[j])
                net.show(pts[j] if p.corrupt else 0)
        s.runs = [s.deal_run(list(range(1, s.N + 1)))]
        if more and all(wide in s.P[j].runs for wide in [s.deal_run(list(s.P))] for j in s.good):
            s.runs = list(s.hashes)[-1:]
        s.turns = H("turns", s.kid)

    def deal_run(s, who, origin="own", salts=None, to=None, hashes=None, admit=True, known=False):
        salts, seed, su = salts or s.net.rng.bytes(8), s.net.rng.bytes(32), None
        for j in to or who:
            keys = {l: flow(32, seed, min(j, l), max(j, l)) for l in who if l != j}
            s.net.tell(*[k for l, k in keys.items() if known or s.P[j].corrupt])
            got = s.P[j].run(who=who, hashes=(hashes or (lambda j: [H(s.P[l].vk) for l in who]))(j), origin=origin, salts=salts, keys=keys)
            if got and admit:
                s.P[j].admit(s.kid, got)
            su = su or got
        s.hashes[su] = {l: H(s.P[l].vk) for l in who}
        return su

    def live(s): return [j for j in range(1, s.N + 1) if j not in s.named | s.late]

    def ask(s, name, who, msg, x=None, need=True):
        """Sends msg(j) to each j and gives the answers by the link on which they came."""
        out = s.seen = {}
        for j in sorted(who, key=lambda j: j in s.C):      # cheaters answer last
            m = msg(j)
            m = x["alter"][name](j, m) if x and name in x["alter"] else m
            y = s.P[j].recv("lead", name, m) if m is not None else None
            y = s.P[j].lie(name, j, y, x or m) if s.P[j].lie else y
            if isinstance(y, dict) and "sender" in y:
                if s.keeps("sender from the link"):
                    y = y["body"]
                else:
                    out[y["sender"]], y = y["body"], y["own"]
            out[j] = s.net.show(y)
        if need and not s.corrupt and any(out.get(j) is None for j in who):
            raise Event("late", [j for j in who if out.get(j) is None], name)
        return {j: y for j, y in sorted(out.items()) if y is not None}

    def name_(s, who, why):
        if who and not s.corrupt:
            raise Event("named", who, why)

    # ---- record and gate
    def signed(s, su, j, sig, tag, *m): return s.net.valid(s.vks[su][j], sig, *text(s.net, tag, su, j, *m))

    def records(s):
        for su in s.runs:
            got = s.ask("prints", s.hashes[su], lambda j: dict(su=su))
            s.vks[su] = {j: x[2] for j, x in got.items()}
            if s.keeps("keys for claims against the run") and any(H(x[2]) != s.hashes[su][j] for j, x in got.items()):
                return False
            if s.keeps("signed prints") and not all(s.signed(su, j, x[1], "prints", x[0]) for j, x in got.items()) or s.keeps("equal entries") and any(x[0][l] != got[l][0][j] for j, x in got.items() for l in x[0]):
                return False
            s.record[su] = {j: x[0] for j, x in got.items()}
        return True

    def gate(s, j, l, label, shown):
        su = s.runs[0]
        said = {a: s.ask("g1", [a], lambda _: dict(su=su, l=b, label=label))[a] for a, b in ((j, l), (l, j))}
        for a, b in ((j, l), (l, j)):
            if s.keeps("signed mark") and not s.signed(su, a, said[a][1], "mark", *claim(s.net, b, label, said[a][0])):
                raise Event("late", [a], "no signed mark")
            s.name_([a] * (a in shown and s.keeps("mark of the shown subkey") and mark(s.net, su, a, b, label, shown[a]) != said[a][0]), "mark")
        if said[j][0] != said[l][0]:
            for a, b in ((j, l), (l, j)):
                k = s.ask("g2", [a], lambda _: dict(su=su, l=b, label=label, vk=s.vks[su][b], m=said[b][0], sig=said[b][1]), need=False).get(a)
                if k and (fingerprint(su, a, b, k) == s.record[su][a][b] or not s.keeps("print of a shown key")):
                    s.name_([x for x in (j, l) if said[x][0] != mark(s.net, su, j, l, label, subkey(s.net, k, su, j, l, label))], "gate")
            raise Event("late", [j, l], "no key")

    def agree(s, label, shown):
        for j, l in ((j, l) for j in shown for l in shown if j < l and shown[j].get(l) != shown[l].get(j) and s.keeps("both ends")):
            s.gate(j, l, label, {j: shown[j].get(l, b""), l: shown[l].get(j, b"")})

    def decode(s, ring, pts, why):
        """The polynomial of degree f that meets Q points. It names the points that are off."""
        sets = s.A.sets(ring, pts, s.f, s.Q if s.keeps("Q points") else s.f + 1)
        s.name_([j for j in pts if sets and j not in sets[0]], "a false point of " + why)
        return sets and {j: pts[j] for j in sets[0]}

    # ---- batches
    STAGES = ("join", "dealt", "program", "noted", "blinded", "passed", "set", "audit", "diff", "take_e", "take_eu", "take_b", "passed2", "ready", "take_w")

    def start(s, kind="attempts", L=None, alter=None, **more):
        L = L or s.live()
        salts = s.ask("salt", L, lambda j: dict(kid=more.get("kid", s.kid)))
        req = dict(dict(kid=s.kid, runs=s.runs, L=L, kap=(len(L) - 2 * s.f + 1) // 2 if PARTS[kind] == "ax" else 1, kind=kind, count=2, salts=[salts[j] for j in L]), **more)
        c = dict(req, req=req, rid=named(req), alter=alter or {}, at=0, took={j: [] for j in L}, sent={j: [] for j in L}, use=USE.get(kind), K=[0] * (PARTS[kind] == "ax"))
        c["g"], c["tag"] = c["rid"], c["rid"] if s.net.on("rid in the label") else b""
        return c

    def round(s, c, name, msg, who=None):
        """One round, with complaints."""
        out = s.ask(name, who or c["L"], lambda j: dict(msg(j), **(dict(rid=c["rid"]) if name != "join" else {})), c, False)
        for j in [j for j in who or c["L"] if j not in out and not s.corrupt]:
            if c["use"] == "shut" and s.keeps("nobody is asked under shut"):
                raise Event("late", [j] * (name not in ("dealt", "passed")), name)
            if not s.keeps("a complaint before late"):
                raise Event("late", [j], name)
            s.complaint(c, j)
        for j, y in out.items():
            c["took"][j].append((name, msg(j).get("req", msg(j)))), c["sent"][j].append(y)
        c[name] = out
        return out

    def complaint(s, c, v):
        at, keys = s.ask("complain", [v], lambda _: dict(rid=c["rid"]))[v]
        g, macs, seen = c["macs", at]
        for l in c["L"]:
            if l != v and s.code.mac(keys.get(l), dict(g=g), at, l, v, seen(l)) != macs[l].get(v):
                if s.keeps("gate before a name"):
                    s.gate(l, v, s.code.maclabel(c, at, l, v), {v: keys.get(l, b"")})
                s.name_([l], "a false MAC")
        s.name_([v], "a false complaint")

    def total(s, c, at, out, seen):
        c["macs", at] = c["g"], {l: x["macs"] for l, x in out.items()}, seen
        return lambda v: sums(x["macs"].get(v, bytes(32)) for l, x in out.items() if l != v)

    def last(s, c, at, out, e):
        pts = {j: x["point"] for j, x in out.items()}
        if s.keeps("a last list is tested") and not (s.A.fits("C", pts, s.f) and s.A.zero(s.A.add("C", [s.A.value("C", pts), e]))):
            raise Fail(at)
        total = s.total(c, at, out, lambda l: pts[l])
        return lambda j: dict(points={l: pts[l] for l in c["L"][:s.f + 1] if l in pts}, total=total(j))

    def strings(s, c, got, i, against):
        s.name_([j for j, x in got.items() if s.keeps("strings against notes") and lock(c["rid"], j, i, x) != against[j]], "a false string")
        return got

    def go(s, c, until=None):
        """Runs the stages up to and with until. A lying coordinator stops when an honest party refuses."""
        A, L, chain, rid = s.A, c["L"], lambda *x: s.code.chain(c, *x), c["rid"]
        while c["at"] < len(s.STAGES):
            name, before = s.STAGES[c["at"]], len(s.net.refused)
            c["at"] += 1
            if name == "join":
                s.round(c, name, lambda j: dict(req=c["req"]))
            if name == "dealt":
                total, sl = s.total(c, "join", c["join"], lambda l: 0), A.slices(c, {j: x["lists"] for j, x in c["join"].items()})
                c["out"] = s.round(c, name, lambda j: dict(total=total(j), slices=sl[j]))
            if name == "program":
                for n in range(1, A.places(c) + 1):
                    e = s.net.show(A.reply(c, n, {j: x["terms"] for j, x in c["out"].items()}))
                    e = c["alter"].get(("reply", n), lambda x: x)(e)
                    chain(e)
                    c["out"] = s.round(c, "placed", lambda j: dict(n=n, reply=e))
                    if len(c["out"]) < len(L):
                        return False
            if name == "noted":
                c["notes"] = c["alter"].get("notes", lambda x: x)([c["out"][j]["note"] for j in L] + [s.fresh()])
                chain(c["notes"])
                c["gn"] = c["g"]
                out = s.round(c, name, lambda j: dict(notes=c["notes"]))
                if "mu" in out.get(L[0], ()) and s.keeps("list on mu") and not A.fits("Z", {j: x["mu"] for j, x in out.items()}, A.dz):
                    raise Fail(name)
                if c["K"] and s.keeps("K after the roots"):
                    c["K"] = [int(s.net.rng.integers(c["count"]))]
            if name == "blinded":
                c["e*"] = A.flat(A.add("C", [x["blind"] for x in c["noted"].values()]))
                chain(c["e*"], c["K"] * s.net.on("K in the chain"))
                s.round(c, name, lambda j: dict(e=c["e*"], K=c["K"]))
            if name == "passed":
                s.round(c, name, s.last(c, "last", c["blinded"], c["e*"]))
                c["check"], c["live"] = c["g"], [a for a in range(c["count"]) if a not in c["K"]]
                if c["use"] == "shut":
                    c["at"] = 99
            if name == "set":
                c["s1"] = s.strings(c, {j: x["s1"] for j, x in c["passed"].items()}, 1, dict(zip(L, c["notes"])))
                c["set"] = s.ask(name, L, lambda j: dict(rid=rid, strings=c["s1"]), c)
                if c["kind"] in ("kits", "gen"):
                    s.stock["kit"] += [dict(name=(c["check"], a), L=L, c=c) for a in range(c["count"] * (c["kind"] == "kits"))]
                    c["at"] = 99
            if name == "audit" and not s.corrupt:
                s.audit(c)
            if name == "diff":
                c["asked"] = s.ask(name, [j for j in L if j not in c.get("R", ())][:s.f + 1], lambda j: dict(rid=rid), c)
                if len(c["asked"]) <= s.f:
                    return False
                c["e"] = A.flat(A.value("R", c["asked"]))
                if c["kind"] == "named repair":
                    c["at"], c["repaired"] = 99, s.ask("repaired", c["R"], lambda j: dict(rid=rid, points=c["asked"]), c)
            if name == "take_e":
                chain(c["e"])
                out = s.round(c, name, lambda j: dict(e=c["e"]))
                if c["kind"] == "named turns" and len(out) == len(L):
                    c["at"] = 99
                    s.round(c, "turned", s.last(c, "turns", out, [Lin()]))
            if name == "take_eu":
                c["eu"] = A.flat(A.add("U", [x["terms"] for x in c["take_e"].values() if x["terms"]]))
                c["eu"] = c["alter"].get("eu", lambda x: x)(c["eu"])
                chain(c["eu"])
                s.round(c, name, lambda j: dict(eu=c["eu"]))
            if name == "take_b":
                c["e2"] = c["alter"].get("e2", lambda x: x)(A.flat(A.add("C", [x["terms"] for x in c["take_eu"].values()])))
                chain(c["e2"])
                s.round(c, name, lambda j: dict(e=c["e2"]))
            if name == "passed2":
                s.round(c, name, s.last(c, "run", c["take_b"], c["e2"]))
            if name == "ready":
                got = s.strings(c, c["passed2"], 2, c["s1"])
                c["ready"] = s.ask(name, L, lambda j: dict(rid=rid, strings=got), c)
                s.name_([j for j, x in c["ready"].items() if s.keeps("Commit opens its leaf") and any(H("leaf", rid, a, j, x[a][0], A.enc(x[a][1])) != c["passed"][j]["keys"][c["K"][0]]["leaf"][a] for a in c["live"])] if c["K"] else [], "Commit")
            if name == "take_w":
                for a in c["live"]:
                    e, w = A.commitment(c, a, {j: x[a][1] for j, x in c["ready"].items() if j in A.members(c, a)})
                    s.ask(name, c["ready"], lambda j: dict(item=(c["g"], a), w=w), c)
                    s.stock["attempt"].append(dict(name=(c["g"], a), L=L, e=e, w=w, c=c))
            if len(s.net.refused) > before and s.corrupt:
                return False
            if name == until:
                break
        return True

    def audit(s, c):
        A, L = s.A, c["L"]
        for a in c["K"]:
            pts, k = {j: x["audit"][a] for j, x in c["passed"].items()}, {j: x["keys"][a] for j, x in c["passed"].items()}
            if s.keeps("audit points fit") and not (A.fits("R", {j: x["x"] for j, x in pts.items()}, s.f + c["kap"] - 1) and A.fits("Z", {j: x["mu"] for j, x in pts.items()}, A.dz)):
                s.again(c)
            s.agree(("term", c["kid"], c["rid"], a * s.net.on("attempt in a label")), {j: k[j]["term"] for j in A.members(c, a)})
            fix = lambda j: k[j]["fix"][:a] + [H("fix", c["rid"], a, j, k[j]["eta"], k[j]["term"])] + k[j]["fix"][a + 1:]
            s.name_([j for j in L if s.keeps("keys against n_j") and H(fix(j)) != c["join"][j]["fix"]], "n_j")
            leaf = lambda j: k[j]["leaf"][:a] + [H("leaf", c["rid"], a, j, k[j]["salt"], A.enc(A.commit(j, c, a, pts[j], s.code.seed(c, a, j, k[j]["eta"]), k[j]["term"])))] + k[j]["leaf"][a + 1:]
            s.name_([j for j in L if s.keeps("leaf against the root") and H(leaf(j)) != c["noted"][j]["root"]], "root")

    def again(s, c, points=None):
        """All open, and the coordinator replays."""
        keys = {j: x["sub"] for j, x in s.ask("open", c["L"], lambda j: dict(rid=c["rid"]), c).items()}
        parts = PARTS[c["kind"]][-1] if "passed" in c else PARTS[c["kind"]]
        if any(p not in x for x in keys.values() for p in parts):
            raise Event("late", [j for j, x in keys.items() if any(p not in x for p in parts)], "no keys")
        for p in parts:
            s.agree(s.code.label(c, p), {j: x[p] for j, x in keys.items()})
        at = {j: replay(s.net, s.A, s.prof, j, c["took"][j], c["sent"][j], {p: keys[j][p] for p in parts}, points and points(j)) for j in c["L"]}
        first = min([x for x in at.values() if x is not None], default=None)
        raise Event("named", [j for j, x in at.items() if x is not None and x == first], "replay")

    def views(s, c):
        """Signed views after an opening. Only the points of s - a are compared here."""
        held = s.ask("diff", c["L"], lambda j: dict(rid=c["rid"]), c, False) if s.keeps("round 1 before a view") else c.get("asked", {})
        got = s.ask("view", c["L"], lambda j: dict(name=c["rid"]), c, False)
        s.late.update(j for j in c["L"] if j not in got or not s.A.same(held.get(j), got[j]["pre"]["points"]))

    def prepare(s, kind="attempts", **more):
        """The honest coordinator. Gives the batch, or the event."""
        c = s.start(kind, **more)
        try:
            try:
                s.go(c)
            except Fail:
                if c["use"] == "shut" and s.keeps("nobody is asked under shut"):
                    raise Event("late", [], "shut")
                turns = c["kind"] == "named turns" and "take_e" in c
                if "take_b" not in c and not turns:
                    s.again(c)
                pts = s.ask("diff", c["L"], lambda j: dict(rid=c["rid"]), c)
                true = s.decode("R", pts, "s - a")
                s.name_([j for j, x in c["asked"].items() if s.keeps("points of round 1") and not s.A.same(x, s.A.at("R", true, j))], "round 1")
                if turns:
                    s.decode("C", {j: x["point"] for j, x in c["take_e"].items()}, "the sum")
                    raise Event("named", [], "nobody")
                s.again(c, lambda j: s.A.at("R", true, j))
        except Event as e:
            return s.note(e)
        return c

    def note(s, e):
        (s.named if e.how == "named" else s.late).update(e.who)
        return e

    # ---- lists
    def item(s, kind, bit=None):
        while True:
            have = [x for x in s.stock[kind] if len(set(x["L"]) & set(s.live())) >= s.T and (bit is None or x["c"]["bits"][x["name"][1]] == bit)]
            if have:
                s.stock[kind].remove(have[0])
                return have[0]
            more = dict(kind="kits", bits=[0, 1]) if kind == "kit" else {}
            if s.corrupt:
                s.go(s.start(**more))
            elif isinstance(e := s.prepare(**more), Event):
                s.events.append(e)

    def view(s, a, kit, S, msg, **more):
        v = dict(dict(kid=s.kid, S=sorted(S), mu=s.A.mu(s.pk, msg), att=a["name"], kit=kit["name"], runs=s.runs, turns=s.turns), **more)
        d1 = H("list", v["kid"], v["S"], v["mu"], H("attempt", v["att"], s.A.enc(a["w"])), v["kit"], v["runs"], v["turns"])
        return dict(v, d1=d1, msg=msg, w=a["w"], e=a["e"], alter={}, around=[j for j in s.live() if j in a["L"] and j in kit["L"]])

    def coin(s, v, star): return dict(v, star=star, pick=s.A.pick(s.pk, v["mu"], v["w"], star, v["d1"]))
    def given(s, v, *more): return {k: v[k] for k in ("kid", "S", "mu", "att", "kit", "runs", "turns", "star", "pick") + more}

    def listing(s, v, approve=True, who=None):
        for j in v["S"]:
            s.P[j].approved |= {(v["kid"], v["msg"], v["att"])} if approve else set()
        return s.ask("list", who or v["S"], lambda j: {k: v[k] for k in ("kid", "S", "msg", "att", "kit", "runs", "turns")}, v)

    def keys(s, out, S): return {l: s.A.flat(s.A.add("K", [x["sums"][i] for x in out.values()])) for i, l in enumerate(S)}
    def votes(s, got): return lambda j: [(l, m[j]) for l, m in got.items() if j in m]
    def unlock(s, v, use, d, out, keys): return {j: s.A.wrap("NZ"[use == "lock"], x[use], keys[j], use, d, j, sign=-1) for j, x in out.items()}

    def run(s, v):
        A, S, code = s.A, v["S"], s.code
        one = s.listing(v)
        s.name_([j for j, x in one.items() if s.keeps("form of an answer") and not A.star(x)], "a malformed term")
        v.update(s.coin(v, A.flat(A.add("K", one.values()))))
        two = s.ask("number", S, lambda j: dict(d1=v["d1"], star=v["star"]), v)
        s.name_([j for j, x in two.items() if isinstance(x, str) and not s.keeps("none is an answer")], "a malformed answer")
        if v["pick"] is None or "none" in [x for x in two.values() if isinstance(x, str)]:
            return s.dispute2(v, one, two)
        d, keys = code.d2(v), s.keys(two, S)
        pts = s.unlock(v, "wrap", d, two, keys)
        if s.keeps("tags in Number") and any(code.tag(d, j, keys[j]) != two[j]["tag"] for j in S) or s.keeps("points of the number fit") and not A.fits("N", pts, s.f):
            return s.dispute2(v, one, two)
        v["P"] = A.poly("N", S, pts)
        three = s.ask("release", S, lambda j: dict(d1=v["d1"], key=keys[j], P=v["P"]), v, False)
        d = code.d3(v)
        for j, x in three.items():
            x["refusal"] = A.link(x["refusal"], s.P[j].links["lead"], d, -1) if s.net.on("stream of the link") else x["refusal"]
        if len(three) < s.T:
            return s.dispute3(v, three)
        keys = s.keys(three, S)
        if any(code.tag(d, j, keys[j]) != three[j]["tag"] for j in S):
            return s.dispute3(v, three) if s.keeps("the last sum") and not A.zero(A.add("S", [x["refusal"] for x in three.values()])) else None
        Z = s.unlock(v, "lock", d, three, keys)
        v["sig"] = A.fits("Z", Z, A.dz) and A.finish(s.pk, v["msg"], v["mu"], v["w"], v["e"], v["pick"], Z)
        if not v["sig"]:
            got, rest = s.votes(s.ask("z_1", S, lambda j: dict(d1=v["d1"], key=keys[j]), v, False)), [h for h in v["around"] if h not in S]
            more = s.ask("z_2", rest, lambda h: dict(view=s.given(v), P=v["P"], votes=got(h)), v, False)
            s.late.update(h for h in rest if h not in more)
            s.long(v, {**Z, **more})

    def long(s, v, Z):
        sets = s.A.sets("Z", Z, s.A.dz, s.Q)
        good = [(x, sig) for x in sets for sig in [s.A.finish(s.pk, v["msg"], v["mu"], v["w"], v["e"], v["pick"], {j: Z[j] for j in x})] if sig]
        v["sig"] = good[0][1] if good else None
        sets = sets if s.keeps("names off all candidates") else sets[:1]
        s.name_([j for j in Z if (sets or not s.keeps("no name without a candidate")) and not any(j in x for x in sets)], "a false point of the response")

    def again_list(s, v, x, sent, uses):
        S = [j for j in v["S"] if j in x and j in sent]
        for u, d in uses:
            s.agree(s.code.steplabel(v, u, d), {j: x[j]["sub"].get(u, {}) for j in S if sent[j].get(u) != "none"})
        s.name_([j for j in S if s.keeps("replay of a list") and replay_list(s.net, s.A, s.prof, s.pk, j, v, x[j]["sub"], x[j], sent[j])], "replay of the list")

    def dispute2(s, v, one, two):
        got = s.votes(s.ask("d_1", v["around"], lambda j: dict(view=s.given(v)), v, False))
        x = s.ask("d_2", v["around"], lambda j: dict(d1=v["d1"], votes=got(j)), v)
        for ring, what in (("K", "coin"), ("K", "blind"), ("N", "point"))[:2 + bool(v["pick"])]:
            s.decode(ring, {j: y[what] for j, y in x.items() if what in y}, what)
        s.again_list(v, x, {j: {1: one[j], 2: two[j]} for j in v["S"]}, [(1, v["d1"])] + [(2, s.code.d2(v))] * bool(v["pick"]))

    def dispute3(s, v, three):
        """A name does not end this dispute."""
        found, d, A = [], s.code.d3(v), s.A
        left = lambda who: [j for j in who if not any(j in e.who for e in found)]

        def soft(fn):
            try:
                return fn()
            except Event as e:
                found.append(e)

        def ask(name, who, msg):
            out = s.ask(name, who, msg, v, False)
            found.extend([Event("late", [j for j in who if j not in out], name)] * (len(out) < len(who)))
            return out
        found += [Event("late", [j for j in v["S"] if j not in three], "release")] * (len(three) < s.T)
        one = s.ask("e_1", left(v["S"]), lambda j: dict(view=s.given(v), P=v["P"], votes=[]), v, False)
        two = s.ask("e_1", [j for j in v["around"] if j not in v["S"]], lambda j: dict(view=s.given(v), P=v["P"], votes=s.votes(one)(j)), v, False)
        x = ask("e_2", left(v["around"]), lambda j: dict(d1=v["d1"], votes=s.votes({**one, **two})(j)))
        for ring, what in (("B", "b"), ("K", "short")):
            soft(lambda: s.decode(ring, {j: x[j][what] for j in left(x)}, what))
        soft(lambda: s.again_list(v, {j: x[j] for j in left(x)}, {j: {"refusal": y["refusal"]} for j, y in three.items()}, [("refusal", d)]))
        B = A.poly("B", v["S"], {j: x[j]["b"] for j in left(x)[:s.f + 1]})
        if A.same(B[0], A.bit(1)):
            got = s.votes(s.ask("e_3", left(x), lambda j: dict(d1=v["d1"], B=B), v, False))
            y = ask("e_4", left(x), lambda j: dict(d1=v["d1"], votes=got(j)))
            soft(lambda: s.long(v, {j: t["z"] for j, t in y.items()}))
            soft(lambda: s.decode("K", {j: y[j]["blind"] for j in left(y)}, "blind"))
            soft(lambda: s.again_list(v, {j: {**x[j], **y[j]} for j in left(y)}, {j: {3: t} for j, t in three.items()}, [(3, d)]))
        for e in found[:-1]:
            s.events.append(s.note(e))
        raise found[-1] if found else Event("named", [], "nobody")

    def sign(s, msg, bits=(), most=12):
        """Lists until a signature stands."""
        for i in range(most):
            a, kit = s.item("attempt"), s.item("kit", bits[i] if i < len(bits) else None)
            can = [j for j in s.live() if j in a["L"] and j in kit["L"]]
            s.v = v = s.view(a, kit, sorted(can, key=lambda j: j not in s.C)[:s.T], msg)
            try:
                s.run(v)
            except Event as e:
                s.events.append(s.note(e))
            s.ask("spend", s.P, lambda j: dict(items=[v["att"], v["kit"]]), need=False)
            if v.get("sig"):
                return v["sig"]

    events = property(lambda s: s.__dict__.setdefault("log", []))
    def sound(s): return s.named | s.late <= set(s.C) and all(e.who for e in s.events)


class Judge(Party):
    def __init__(s, net, A, lead):
        super().__init__(net, "judge")
        s.A, s.prof, s.kid, s.pk, s.runs = A, lead.prof, lead.kid, lead.pk, {su: lead.hashes[su] for su in lead.runs}

    def signer(s, su, j, vk, sig, tag, *m):
        s.need(run_of_the_judge=su in s.runs, signer_is_a_holder=1 <= j <= s.prof["N"], key_of_a_signer=lambda: H(vk) == s.runs.get(su, {}).get(j), signature_in_a_certificate=lambda: s.net.valid(vk, sig, *text(s.net, tag, su, j, *m)))

    @step("su", "who", "other", "vks", "prints", "key", "label", "m", "sig", "peer?", "run?")
    def gate(s, su, who, other, vks, prints, key, label, m, sig, peer=None, run=None):
        s.need(two_ends=who != other)
        for j, l in ((who, other), (other, who))[not s.keeps("print of the named end"):]:
            s.signer(su, j, vks[j], prints[j][1], "prints", prints[j][0])
            s.need(key_meets_the_print=prints[j][0].get(l) == fingerprint(su, j, l, key))
        s.signer(su if run is None or s.keeps("one run in a gate") else run, who, vks[who], sig, "mark", *claim(s.net, other if peer is None or s.keeps("peer formed by the judge") else peer, label, m))
        s.need(false_mark=m != mark(s.net, su, who, other, label, subkey(s.net, key, su, who, other, label)))
        return who

    @step("su", "who", "vk", "pre", "sig", "prof?", "pk?")
    def replay(s, su, who, vk, pre, sig, prof=None, pk=None):
        s.signer(su, who, vk, sig, "view", H(s.A.enc(pre)))
        s.need(kid_of_the_judge=pre["kid"] == s.kid)
        pk = s.pk if pk is None or s.keeps("public key of the judge") else pk
        if pre["word"] == "list":
            d1 = H("list", pre["kid"], pre["S"], pre["mu"], H("attempt", pre["att"], s.A.enc(pre["w"])), pre["kit"], pre["runs"], pre["turns"])
            return who if replay_list(s.net, s.A, s.prof, pk, who, dict(pre, d1=d1), pre["keys"], pre["bare"], pre["sent"]) else None
        L = pre["took"][0][1]["L"]
        s.need(a_key_for_each_peer=all(set(k) == set(L) - {who} for k in pre["keys"].values()))
        if not s.keeps("silence names nobody") and pre["took"][-1][0] != "take_b":
            return who
        A = copy.copy(s.A)
        A.T = s.prof["T"] if prof is None or s.keeps("program of the judge") else prof["T"]
        return who if len(pre["took"]) != len(pre["sent"]) or replay(s.net, A, s.prof, who, pre["took"], pre["sent"], pre["keys"], pre["points"]) is not None else None

    @step("items", "f?")
    def point(s, items, f=None):
        """items: run, holder, key for claims, leaves, signature and the place of one leaf. The last one is named."""
        f = s.prof["f"] if f is None or s.keeps("degree of the judge") else f
        for su, j, vk, leaves, sig, i in items:
            s.signer(su, j, vk, sig, "point", root(su, j, leaves))
        who, leaf = [x[1] for x in items], [x[3][x[5]] for x in items]
        s.need(count_of_signers=len(who) == 2 * f + 2, distinct_signers=len(set(who)) == len(who), kid_in_a_leaf=all(x[4] == s.kid for x in leaf), step_at_the_judge=leaf[0][0] in SINGLE,
               one_step_and_digest=len({x[:2] for x in leaf}) == 1, one_wire=len({x[2] for x in leaf}) == 1)
        pts = {j: [Lin(y) for y in x[3]] for j, x in zip(who, leaf)}
        base = dict(list(pts.items())[:f + 1])
        on = [s.A.same(s.A.at("", base, j), pts[j]) for j in who]
        s.need(points_fit=all(on[:-1]))
        return None if on[-1] else who[-1]
