"""A holder of proofs/tables-large-robust.md, for tables_robust_inputs.py. Each step takes one message and makes the tests of Tables A to C, E and F."""
from _inputs_kit import *

PARTS = {"attempts": "ax", "loaded": "ax", "kits": "a", "turns": "a", "named turns": "a", "named repair": "a", "gen": "a"}
USE = {"turns": "shut", "gen": "gen"}      # the use in the labels of a kind; all other kinds take the name of the part
ROWS = {"a": 3, "x": 3, "mac": 6, "term": 4, "step": 4, "vote": 4, "gen": 2, "shut": 3}
SINGLE = ("diff", "D2", "E2", "E4")
REQUEST = {"kid", "runs", "L", "kap", "kind", "count", "salts", "R", "bits"}      # bits are the ideal outputs of a batch of kits
VIEW = {"kid", "S", "mu", "att", "kit", "runs", "turns", "star", "pick", "da", "c"}      # da and c are copies that a witness drops
sums = lambda xs: functools.reduce(xor, xs, bytes(32))


def fit(p): return dict(more_than_3f=p["N"] > 3 * p["f"], T_under_Q=2 * p["f"] < p["T"] <= p["N"] - p["f"], signer_sets_meet=2 * p["T"] - p["N"] > p["f"])
def runname(net, who, hashes, origin, salts): return H("run", who, hashes * net.on("hashes in the name"), origin if net.on("dealer in the name") else origin == "own", salts)
def text(net, tag, su, j, *m): return tag, su if net.on("run in the string") else 0, j if net.on("signer in the string") else 0, m
def subkey(net, k, su, j, l, label): return net.F(k, "sub", su, min(j, l), max(j, l), label)
def mark(net, su, j, l, label, k): return H("mark", su, *((min(j, l), max(j, l)) if net.on("lower number first") else (j, l)), label, k)
def claim(net, l, label, m): return l if net.on("peer in a mark") else 0, label if net.on("label in a mark") else 0, m
def fingerprint(su, j, l, k): return H("print", su, min(j, l), max(j, l), k)
def lock(rid, j, i, x): return H("lock", rid, j, i, x)
def root(su, j, leaves): return H("root", su, j, leaves)
def named(req): return H("name", req)


class Holder(Party):
    def __init__(s, net, A, j, prof, corrupt=False, shadow=False):
        super().__init__(net, j, corrupt)
        s.A, s.j, s.shadow, s.prof, s.lie, s.bend = A, j, shadow, None, None, lambda label, l, k: k
        s.runs, s.keys, s.listed, s.approved, s.links, s.via, s.out = {}, {}, None, set(), {}, "lead", set()
        s.sk, s.vk = net.pair("sig")
        if corrupt:
            net.tell(s.sk)
        s.restart(), s.profile(prof=prof)

    def restart(s):
        """The store stays, and memory goes."""
        kept = {r: dict(b, locked=0, stopped=True, sub=dict(b["made"])) for r, b in getattr(s, "batches", {}).items() if not s.keeps("memory only")}
        s.salts, s.batches, s.items, s.lists, s.gone, s.took_w = {}, kept, {}, {}, set(), set()

    def recv(s, link, name, msg):
        """A request comes on a link. The caller has named the coordinator on the link "lead"."""
        if s.keeps("request on the link") and link != "lead" and name != "prints":
            if not s.keeps("off the link nothing changes"):
                s.lists.get(msg.get("d1"), {})["closed"] = s.batches.get(msg.get("rid"), {})["stopped"] = True
            return s.net.refused.append((s.name, name, "request on the link"))
        s.via = link
        return getattr(s, name)(**msg)

    @step("prof")
    def profile(s, prof):
        s.need(**fit(prof))
        s.prof, s.N, s.f, s.T, s.Q = prof, prof["N"], prof["f"], prof["T"], prof["N"] - prof["f"]
        return True

    def need(s, **tests):
        """holds: a test that no play drops, most often on a value that the party does not hold."""
        for rule, t in tests.items():
            if rule != "holds":
                super().need(**{rule: t})
            elif not t:
                raise Refused(rule)

    def sign(s, tag, su, *m): return s.net.sign(s.sk, *text(s.net, tag, su, s.j, *m))
    def hold(s, kid, pk, pts): s.keys[kid] = dict(pts, pk=pk, own=s.fresh(), sets={H("turns", kid): pts["turns"]} if "turns" in pts else {}, runs=set())
    def key(s, b): return s.keys[b["kid"]]

    # ---- Table A
    @step("who", "hashes", "origin", "salts", "keys")
    def run(s, who, hashes, origin, salts, keys):
        """A run of pair keys. Exchange and echo, or the private link of a dealer, are ideal: the link gives origin and keys."""
        s.need(members_are_holders=set(who) <= set(range(1, s.prof["N"] + 1)) if s.prof else False, named_dealer=lambda: origin in ("own", s.prof["dealer"]), holds=len(hashes) == len(who), claims_from_the_caller=lambda: all(s.listed.get(l) == h for l, h in zip(who, hashes)), distinct_claims=len(set(hashes)) == len(who), own_claim=lambda: hashes[who.index(s.j)] == H(s.vk))
        su = runname(s.net, who, hashes, origin, salts)
        s.need(one_run_a_name=su not in s.runs)
        prints = {l: fingerprint(su, s.j, l, k) for l, k in keys.items()}
        s.runs[su] = dict(who=who, hashes=dict(zip(who, hashes)), k=keys, prints=(prints, s.sign("prints", su, prints)))
        return su

    def admit(s, kid, su): s.keys.setdefault(kid, dict(runs=set()))["runs"].add(su)

    def pair(s, su, l, label):
        s.need(stored_run=su in s.runs, peer=lambda: l != s.j and l in s.runs.get(su, dict(k=()))["k"], label_form=lambda: ROWS.get(label[0]) == len(label))
        if su not in s.runs or l not in s.runs[su]["k"]:
            raise Refused("no key")
        return mark(s.net, su, s.j, l, label, subkey(s.net, s.runs[su]["k"][l], su, s.j, l, label))

    @step("su")
    def prints(s, su): return s.runs[su]["prints"] + (s.vk,) if su in s.runs else None

    @step("su", "l", "label")
    def g1(s, su, l, label):
        m = s.pair(su, l, label)
        return m, s.sign("mark", su, *claim(s.net, l, label, m))

    @step("su", "l", "label", "vk", "m", "sig")
    def g2(s, su, l, label, vk, m, sig):
        mine = s.pair(su, l, label)
        s.need(listed_key=H(vk) == s.runs[su]["hashes"][l], signature_at_the_gate=lambda: s.net.valid(vk, sig, *text(s.net, "mark", su, l, *claim(s.net, s.j, label, m))), other_mark=m != mine)
        return s.runs[su]["k"][l]

    def choose(s, kid, runs, peers, must):
        """The first run in the list that holds the pair, among those that it has stored and admitted. A cheater takes the run that its honest peers take."""
        other = () if s.net.on("admitted for this key") else [su for k in s.keys.values() for su in k["runs"]]
        ok = [su for su in runs if su in s.runs and (su in s.keys[kid]["runs"] or su in other or not s.net.on("admitted runs"))]
        out = {l: next((su for su in ok if l in s.runs[su]["k"]), None) for l in peers if l != s.j}
        if any(out[l] is None for l in must if l != s.j):
            raise Refused("no key")
        return {l: su for l, su in out.items() if su}

    def subs(s, x, label, who): return {l: s.bend(label, l, subkey(s.net, s.runs[x["su"][l]]["k"][l], x["su"][l], s.j, l, label)) for l in who if l != s.j}

    # ---- Table B
    def batch(s, rid, n=None, rule="order", live=True, locks=False):
        b = s.batches.get(rid)
        if b is None:
            raise Refused("not held")
        if live:
            s.need(stopped=not b["stopped"])
            s.need(**{"no lock after an opening" if locks else "holds": s.corrupt or not b["dead"]})
        if n is not None:
            if s.keeps(rule) and b["at"] != n:
                b["stopped"] = True
                raise Refused(rule)
            b["at"] = max(b["at"], n + 1)      # a step that comes again frees no later step
        return b

    def stop(s, b, rule, holds, at=None):
        if s.keeps(rule) and not holds:
            b["stopped"], b["failed"] = True, at
            raise Refused(rule)

    def chain(s, b, *x): b["g"] = H("chain", b["g"], s.A.enc(list(x)))
    def label(s, b, part): return ("shut", b["rid"], "deal") if b["use"] == "shut" else ("gen", b["rid"]) if b["use"] else (part if s.net.on("part in the label") else "a", b["kid"], b["tag"])
    def maclabel(s, b, at, j, v): return ("shut", b["rid"], at) if b["use"] == "shut" else s.label(b, "a") if b["use"] else ("mac", b["kid"], b["rid"], at) + ((j, v) if s.net.on("direction of a MAC") else (0, 0))
    def mac(s, k, b, at, j, v, x): return H("mac", k, at, *((j, v) if s.net.on("direction of a MAC") else ()), b.get("rid", b["g"]) if at == "join" else b["g"], s.A.enc(x))
    def macs(s, b, at, x): return {} if s.shadow else {v: s.mac(s.mackey(b, at, s.j, v), b, at, s.j, v, x) for v in b["L"] if v != s.j}
    def toward(s, b, at): return {l: s.mackey(b, at, l, s.j) for l in b["L"] if l != s.j}

    def mackey(s, b, at, j, v):
        """The subkey of a MAC from j to v. Under gen it is the subkey of the run, which stands in memory until the lock erases it."""
        peer = j + v - s.j
        if b["use"] != "gen":
            return s.subs(b, s.maclabel(b, at, j, v), [peer])[peer]
        s.need(holds="a" in b["sub"])
        return b["sub"]["a"][peer]

    def tests(s, b, at, total, seen):
        if not s.shadow:
            keys = s.toward(b, at)
            b["mackeys", at] = keys if b["use"] != "gen" else None
            s.stop(b, "sum of MACs", total == sums(s.mac(k, b, at, l, s.j, seen(l)) for l, k in keys.items()), at)

    def listed_at(s, b, at, pts, total, own, e):
        """The last list of a check: f + 1 points, the own point, all MACs, and the value."""
        s.stop(b, "points of a list", list(pts) == b["L"][:s.f + 1] and all(s.A.size(x, len(own)) for x in pts.values()))
        s.stop(b, "own point in a list", s.A.same(s.A.at("C", pts, s.j), own))
        s.tests(b, at, total, lambda l: s.A.at("C", pts, l))
        s.stop(b, "value of a list", s.A.zero(s.A.add("C", [s.A.value("C", pts), e])))

    @step("kid")
    def salt(s, kid):
        s.salts[kid] = s.fresh()
        return s.salts[kid]

    @step("req")
    def join(s, req):
        kid, L, kind, A = req["kid"], req["L"], req["kind"], s.A
        taker = kind == "gen" or kind == "named repair" and s.j in req["R"]
        if not s.shadow:
            s.need(no_other_field=set(req) <= REQUEST, own_salt=lambda: req["salts"][L.index(s.j)] == s.salts.pop(kid, None), kind=kind.replace("loaded", "attempts") in s.prof["kinds"], no_lasting_wire=kind != "loaded",
                   preparers=set(L) <= set(range(1, s.N + 1)), holds=rising(L) and req["kap"] >= 1 and len(L) >= max(2 * (s.f + req["kap"]) - 1, s.T * (PARTS[kind] == "ax")))
        b = dict(s.named_only(req, REQUEST), rid=named(req), use=USE.get(kind), at=0, stopped=False, dead=False, locked=0, set=False, ready=False, failed=None, taker=taker, took=[("join", req)], sent=[], K=None)
        b["g"], b["tag"] = b["rid"], b["rid"] if s.net.on("rid in the label") else b""
        if s.shadow:
            b["sub"] = s.shown
        else:
            b["su"], own = s.choose(kid, req["runs"], L, L), None if taker else s.keys[kid]["own"]
            b["sub"] = {p: s.subs(b, s.label(b, p), L) for p in PARTS[kind]}
            b["own"] = {p: s.fresh() if taker or b["use"] else s.net.F(own, "part", p, b["rid"], s.fresh()) for p in PARTS[kind]}
            b["made"] = dict(b["sub"])
        s.batches[b["rid"]] = b
        out = dict(lists=A.deal(s, b), macs=s.macs(b, "join", 0))
        if PARTS[kind] == "ax" and not s.shadow:
            draw = s.fresh()      # one draw serves all noise keys of the batch
            b["eta"] = [s.net.F(own, "noise", b["rid"], a * s.net.on("attempt in a noise key"), draw) for a in range(b["count"])]
            b["term"] = [s.subs(b, ("term", kid, b["rid"], a * s.net.on("attempt in a label")), A.members(b, a)) if s.j in A.members(b, a) else {} for a in range(b["count"])]
            b["fix"] = [H("fix", b["rid"], a, s.j, b["eta"][a], b["term"][a]) for a in range(b["count"])]
            out["fix"] = H(b["fix"])
        return s.log(b, out)

    def named_only(s, msg, fields):
        """Memory takes the fields that the table names. With the rule dropped it takes the whole message, and other fields pass for marks of the party."""
        return {k: x for k, x in msg.items() if k in fields} if s.keeps("memory takes named fields") else msg

    def log(s, b, out, *took):
        b["took"] += [took] * bool(took)
        b["sent"].append(out)
        return out

    def after(s, b, n):
        """The next message of the program, or the note."""
        if n < s.A.places(b):
            return dict(terms=s.A.place(s, b, n + 1))
        b["at"] = max(b["at"], 3)
        if b["use"] == "shut" or s.shadow:
            return dict(note=bytes(32))
        b["s2"] = s.fresh() if b["taker"] else s.net.F(s.keys[b["kid"]]["own"], "lock", b["rid"], s.fresh())
        b["s1"] = lock(b["rid"], s.j, 2, b["s2"])
        s.net.rule((b["s2"],), b["s1"])
        return dict(note=lock(b["rid"], s.j, 1, b["s1"]))

    @step("rid", "total", "slices")
    def dealt(s, rid, total, slices):
        b = s.batch(rid, 0)
        s.tests(b, "join", total, lambda l: 0)
        s.A.take(s, b, slices)
        return s.log(b, s.after(b, 0), "dealt", dict(total=total, slices=slices))

    @step("rid", "n", "reply")
    def placed(s, rid, n, reply):
        b = s.batch(rid, n)
        s.stop(b, "other forms", n <= s.A.places(b) and s.A.size(reply, s.A.values(b, n)))
        s.A.absorb(s, b, n, reply), s.chain(b, reply)
        return s.log(b, s.after(b, n), "placed", dict(n=n, reply=reply))

    @step("rid", "notes")
    def noted(s, rid, notes):
        b, A = s.batch(rid, 3), s.A
        if not s.shadow and b["use"] != "shut":
            s.stop(b, "count of notes", len(notes) == len(b["L"]) + 1)
            s.stop(b, "own note", notes[b["L"].index(s.j)] == lock(rid, s.j, 1, b["s1"]))
        s.chain(b, notes)
        b["notes"], b["gn"], both = dict(zip(b["L"], notes)), b["g"], "a" in b["sub"]
        out = dict(blind=A.blind(s, b) if both else [])
        if PARTS[b["kind"]] == "ax":
            out["mu"] = A.mulist(s, b) if both else []
            if not s.shadow:
                b["seed"] = [s.seed(b, a, s.j, b["eta"][a]) for a in range(b["count"])]
                b["commit"] = [(s.fresh(), A.commit(s.j, b, a, A.bare(b, a), b["seed"][a], b["term"][a])) for a in range(b["count"])]
                b["leaf"] = [H("leaf", rid, a, s.j, x[0], A.enc(x[1])) for a, x in enumerate(b["commit"])]
                out["root"] = H(b["leaf"])
        return s.log(b, out, "noted", dict(notes=notes))

    def seed(s, b, a, j, eta): return s.net.F(eta, "seed", b["gn"], a, j)

    @step("rid", "e", "K")
    def blinded(s, rid, e, K):
        b = s.batch(rid, 4, "one K")
        s.stop(b, "length of e*", s.A.size(e, len(s.A.one)))
        s.stop(b, "K rises", rising(K))
        s.stop(b, "K inside the batch", set(K) <= set(range(b["count"] * (PARTS[b["kind"]] == "ax"))))
        s.chain(b, e, K * s.net.on("K in the chain"))
        b["estar"], b["K"], b["live"] = e, K, [a for a in range(b["count"]) if a not in K]
        x = b["w"].get(("mus", 0), [])
        return s.log(b, dict(point=x, macs=s.macs(b, "last", x)), "blinded", dict(e=e, K=K))

    @step("rid", "points", "total")
    def passed(s, rid, points, total):
        """The pass, and the first lock in the same act."""
        b = s.batch(rid, 5, "one pass", locks=True)
        if not s.shadow:
            s.listed_at(b, "last", points, total, b["w"]["mus", 0], b["estar"])
        b["check"] = b["g"]
        out = dict(audit={a: s.A.bare(b, a) for a in b["K"]})
        if b["use"] == "shut":
            s.keys[b["kid"]]["sets"][b["g"]] = b["w"]["turn", 0]
        elif not s.shadow:
            b["locked"] = max(b["locked"], 1)
            if b["kind"] == "gen" and not s.keeps("key out at the store"):
                s.out.add(H("keyname", b["g"]))
            if s.keeps("first lock erases"):
                b["sub"].pop("a", None), b["own"].pop("a", None)
            out.update(s1=b["s1"], keys={a: dict(salt=b["commit"][a][0], eta=b["eta"][a], term=b["term"][a], fix=b["fix"], leaf=b["leaf"]) for a in b["K"]})
        return s.log(b, out, "passed", dict(points=points, total=total))

    def opens(s, b, strings, i, against, rule):
        s.need(**{rule: all(lock(b["rid"], l, i, strings.get(l, b"")) == against.get(l) for l in b["L"])})
        if any(lock(b["rid"], l, i, x) != against.get(l) for l, x in strings.items()) and not s.corrupt:
            raise Refused("a false string")

    @step("rid", "strings")
    def set(s, rid, strings):
        b = s.batch(rid)
        s.need(set_after_the_lock=b["locked"] >= 1, set_once=not b["set"])
        strings = {**strings, s.j: b["s1"]}
        s.opens(b, strings, 1, b["notes"], "all first strings")
        b["set"], b["first"] = True, strings
        s.keep(b)
        return True

    def take(s, name, item):
        """A name that was spent does not come back, and an item that is listed or burnt stays as it is."""
        if name not in s.gone and not s.bound(s.items.get(name, {})):
            s.items[name] = item

    def bound(s, x): return s.keeps("a listed item is never freed") and x.get("mark") not in (None, "committed", "free")

    def keep(s, b):
        if b["kind"] == "kits":
            for a in range(b["count"]):
                s.take((b["check"], a), dict(s.A.kit(b, a), mark="free", kind="kit", kid=b["kid"], L=b["L"]))
        if b["kind"] == "gen":
            s.hold(H("keyname", b["g"]), b"made", dict(s=b["w"]["a", 0][:2], gam=b["w"]["a", 0][2:]))
            s.out.add(H("keyname", b["g"]))
            if s.keeps("the store erases"):      # as the base, it erases all else
                del s.batches[b["rid"]]

    @step("rid", "kid?")
    def diff(s, rid, kid=None):
        """Round 1 of the run, and the points of V in a repair."""
        b = s.batch(rid, live=False)
        s.need(points_once_set=b["set"], holds=not b["taker"] and ("a", 0) in b["w"])
        if not s.shadow:
            b["diff"] = s.A.diff(s, b if kid is None or s.keeps("kid of the batch") else dict(b, kid=kid))
            b["bare", "diff"] = b["check"] if "check" in b else b["g"], b["diff"]
        return b["diff"]

    @step("rid", "e", "panel?")
    def take_e(s, rid, e, panel=None):
        b = s.batch(rid)
        s.need(run_once_set=b["set"] or s.shadow)
        s.batch(rid, 6, "one e")
        s.stop(b, "other forms", s.A.size(e, len(s.A.diff(s, b)) if not s.shadow else len(e)))
        s.chain(b, e)
        b["e"], b["ge"], b["diff"] = e, b["g"], s.points if s.shadow else s.A.diff(s, b)
        if b["kind"] == "named turns":
            x = [sum(((d - y) * (i + 1 + b["g"][i]) for i, (d, y) in enumerate(zip(b["diff"], e))), Lin())]
            b["sum"] = x
            return s.log(b, dict(point=x, macs=s.macs(b, "turns", x)), "take_e", dict(e=e))
        who = s.A.turn(b, 0)[:s.f + b["kap"]] if panel is None or s.keeps("panel formed") else panel
        return s.log(b, dict(terms=s.A.round2(s, b, sorted(who)) if s.j in who else []), "take_e", dict(e=e))

    @step("rid", "points", "total")
    def turned(s, rid, points, total):
        b = s.batch(rid, 7)
        s.listed_at(b, "turns", points, total, b["sum"], [Lin()])
        s.keys[b["kid"]]["sets"][b["g"]] = s.A.shift(b["w"]["turn", 0], b["e"], s.j)
        return b["g"]

    @step("rid", "points")
    def repaired(s, rid, points):
        """A taker stores. The test of the points of V is the base's, and it is ideal here."""
        b = s.batch(rid, 6)
        s.need(store_once_set=b["set"], holds=b["taker"])
        x = s.A.add("", [s.A.at("", points, s.j), b["w"]["a", 0]])
        runs = s.keys[b["kid"]]["runs"]
        s.hold(b["kid"], b"public key", dict(s=x[:2], gam=x[2:]))
        s.keys[b["kid"]]["runs"] = runs
        return True

    @step("rid", "eu")
    def take_eu(s, rid, eu):
        b = s.batch(rid, 7, "one e_u")
        s.stop(b, "other forms", s.A.size(eu, len(b["live"])))
        s.chain(b, eu)
        b["eu"] = eu
        x = s.A.round3(s, b, b["g"] if s.net.on("weights after the replies") else b["check"], (s.net.on("row of e_u"), s.net.on("row of e")))
        return s.log(b, dict(terms=x), "take_eu", dict(eu=eu))

    @step("rid", "e")
    def take_b(s, rid, e):
        b = s.batch(rid, 8, "list after the reply")
        s.stop(b, "length of e'*", s.A.size(e, len(s.A.one)))
        s.chain(b, e)
        b["e2"] = e
        return s.log(b, dict(point=b["w"]["mu2", 0], macs=s.macs(b, "run", b["w"]["mu2", 0])), "take_b", dict(e=e))

    @step("rid", "points", "total")
    def passed2(s, rid, points, total):
        b = s.batch(rid, 9, "one second pass", locks=True)
        s.listed_at(b, "run", points, total, b["w"]["mu2", 0], b["e2"])
        b["locked"] = 2
        b["w"].pop(("a", 0), None)
        if s.keeps("second lock erases"):
            b["sub"].pop("x", None), b["own"].pop("x", None)
        return b["s2"]

    @step("rid", "strings", "first?")
    def ready(s, rid, strings, first=None):
        b = s.batch(rid)
        s.need(ready_after_the_lock=b["locked"] == 2, ready_once=not b["ready"], holds="e2" in b)
        s.opens(b, {**strings, s.j: b["s2"]}, 2, b["first"] if first is None or s.keeps("first strings kept") else first, "all second strings")
        b["ready"] = True
        for a, eu in zip(b["live"], b["eu"]):
            s.take((b["g"], a), dict(s.A.attempt(b, a, eu), mark="committed", kind="attempt", kid=b["kid"], L=b["L"]))
        return {a: b["commit"][a] for a in b["live"]}

    @step("item", "w")
    def take_w(s, item, w):
        x = s.items.get(item, {})
        s.need(one_w=x.get("mark") == "committed" and item not in s.took_w, holds=bool(x))
        s.took_w.add(item)
        x.update(mark=x["mark"] if s.bound(x) else "free", w=w, da=H("attempt", item, s.A.enc(w)))
        return True

    @step("rid")
    def open(s, rid):
        b = s.batch(rid, live=False)
        s.need(no_opening_under_shut=b["use"] != "shut")
        parts = [p for p in b["sub"] if b["locked"] <= "ax".index(p) or not s.keeps("no locked part opens")]
        b["dead"], b["shown"] = True, {**b.get("shown", {}), **{p: dict(b["sub"][p]) for p in parts}}
        return dict(sub={p: b["sub"][p] for p in parts}, own={p: b["own"][p] for p in parts if p in b["own"]}, **({} if s.keeps("the string stays") or s.corrupt else dict(s1=b.get("s1"))))

    @step("rid", "at?")
    def complain(s, rid, at=None):
        b = s.batch(rid, live=False)
        s.need(no_complaint_under_shut=b["use"] != "shut")
        at = b["failed"] if s.keeps("complaint after a stop") else at
        if at and b["use"] == "gen":      # there a complaint is an opening
            s.need(no_locked_part_opens=not b["locked"])
            b["dead"] = True
        return at and (at, b.get(("mackeys", at)) or s.toward(b, at))

    # ---- Table C
    def form(s, v):
        """The tests of List that signers and witnesses share. Gives the view with its items and d1."""
        S, att, kit, k = v["S"], s.items.get(v["att"]), s.items.get(v["kit"]), s.keys.get(v["kid"])
        if not (att and kit and k and "da" in att and v["turns"] in k["sets"]):
            raise Refused("not held")
        both = [l for l in att["L"] if l in kit["L"]]
        s.need(kinds_of_items=att["kind"] == "attempt" and kit["kind"] == "kit", holds="rho" in kit and rising(S), kid_of_items=att["kid"] == kit["kid"] == v["kid"], size_of_S=len(S) == s.T, signers_prepared=set(S) <= set(both))
        da = att["da"] if "da" not in v or s.keeps("d_a from memory") else v["da"]
        return dict(s.named_only(v, VIEW), a=att, k=kit, both=both, d1=H("list", v["kid"], S, v["mu"], da, v["kit"], v["runs"], v["turns"]), sub={}, step=0, burnt=None, out={})

    def d2(s, v): return H("number", v["d1"], s.A.enc(v["star"]), v["pick"] or "none")
    def d3(s, v): return H("release", s.d2(v), s.A.enc(v["P"]) if s.net.on("P in d3") else s.A.trace(v["P"]))
    def named_by(s, v, stage): return (s.d2, s.d3)[stage - 2](v) if s.net.on("a burn names the view") else v["d1"]
    def own(s, v, use, d): return s.A.key(s.keys[v["kid"]]["own"], "key", use, v["kid"], d, s.j)
    def tag(s, d, j, key): return H("tag", d, j, s.A.enc(key))[:16]
    def steplabel(s, v, use, d): return "step", v["kid"], 3 if use == "refusal" and not s.net.on("refusal apart") else use, d
    def stepkeys(s, v, use, d):
        v["sub"][use] = s.shown[use] if s.shadow else s.subs(v, s.steplabel(v, use, d), v["S"])
        return v["sub"][use]

    def held(s, d1, at=None):
        v = s.lists.get(d1)
        if v is None:
            raise Refused("not held")
        if at is not None:
            s.need(no_step_after_a_burn="burnt" not in (v["a"]["mark"], v["k"]["mark"]) and not v["burnt"])
            if (s.keeps("Number once") if at == 1 else not s.corrupt) and (v["step"] != at or v.get("closed")):
                v["closed"] = True
                raise Refused("Number once" if at == 1 else "Release once")
        return v

    @step("kid", "S", "msg", "att", "kit", "runs", "turns")
    def list(s, kid, S, msg, att, kit, runs, turns):
        v = s.form(dict(kid=kid, S=S, mu=s.A.mu(s.keys[kid]["pk"], msg) if kid in s.keys else 0, att=att, kit=kit, runs=runs, turns=turns))
        s.need(holds=s.j in S, approval=(kid, msg, att) in s.approved, free_items=v["a"]["mark"] == v["k"]["mark"] == "free" or not s.keeps("burnt stays burnt") and {v["a"]["mark"], v["k"]["mark"]} <= {"free", "burnt"})
        v.update(su=s.choose(kid, runs, sorted({*v["both"], *S}), S), link=s.via, step=1)
        v["a"]["mark"] = v["k"]["mark"] = v["d1"]
        s.lists[v["d1"]] = v
        v["out"][1] = s.m1(v, v["a"]["coin"])
        return v["out"][1]

    def m1(s, v, coin): return s.A.m1(s.j, v["S"], coin, s.stepkeys(v, 1, v["d1"]), 1, v["d1"])
    def m2(s, v, coin, blind, point, key):
        d = s.d2(v)
        return dict(sums=s.A.sums(s.j, v["S"], blind, s.A.gap(coin, v["star"]), key, s.stepkeys(v, 2, d), 2, d), tag=s.tag(d, s.j, key), wrap=s.A.wrap("N", point, key, "wrap", d, s.j))
    def m3(s, v, b, blind, z, key):
        d = s.d3(v)
        return dict(sums=s.A.sums(s.j, v["S"], blind, s.A.miss(b), key, s.stepkeys(v, 3, d), 3, d), tag=s.tag(d, s.j, key), lock=s.A.wrap("Z", z, key, "lock", d, s.j))
    def m4(s, v, b, short): return s.A.refusal(s.j, v["S"], short, b, s.stepkeys(v, "refusal", s.d3(v)), "refusal", s.d3(v))
    def c(s, v): return s.A.c(v["pick"][0]) if "c" not in v or s.keeps("c from the hash") else v["c"]
    def point(s, v): return s.A.number(v["a"], v["k"], s.keys[v["kid"]], s.c(v))
    def z(s, v): return s.A.response(v["a"], s.keys[v["kid"]]["sets"][v["turns"]], s.c(v))

    @step("d1", "star")
    def number(s, d1, star):
        v = s.held(d1, 1)
        v["closed"] = True
        s.need(form_of_the_coin=s.A.star(star))
        v.update(closed=False, star=star, step=2, pick=s.A.pick(s.keys[v["kid"]]["pk"], v["mu"], v["a"]["w"], star, d1))
        v["out"][2] = s.m2(v, v["a"]["coin"], v["a"]["blind"], s.point(v), s.own(v, "wrap", s.d2(v))) if v["pick"] else "none"
        return v["out"][2]

    def on(s, v, P, ring, point, size, rule):
        s.need(**{"other forms": s.A.rows(ring, P), size: len(P) == s.f + 1, rule: lambda: s.A.same(s.A.on(ring, v["S"], P, s.j), point)})

    @step("d1", "key", "P")
    def release(s, d1, key, P):
        v = s.held(d1, 2)
        v["closed"] = True
        s.need(holds=v["pick"], shown_key=lambda: s.A.same(key, s.own(v, "wrap", s.d2(v))))
        s.on(v, P, "N", s.point(v), "size of P", "own point in Release")
        v.update(P=P, step=3)
        b, d = s.A.cell(v["k"], P), s.d3(v)
        out = s.m3(v, b, v["a"]["blind"], s.z(v), s.own(v, "lock", d))
        x = s.m4(v, b, v["a"]["short"])
        v["out"].update({3: out, "refusal": x})
        return dict(out, refusal=s.A.link(x, s.links[v["link"]], d) if s.net.on("stream of the link") else x)

    def ballot(s, v, j, l, word, d):
        peer = j + l - s.j
        ends = (j, l) if s.net.on("direction of a vote") else (0, 0)
        return H("vote", s.subs(v, ("vote", v["kid"]) + ends, [peer])[peer], word if s.net.on("word of a vote") else "", d)
    def vote(s, v, word, d, to): return {l: s.ballot(v, s.j, l, word, d) for l in to if l in v["su"]}

    def count(s, v, word, d, votes, among):
        """Votes come one by one, as pairs of a sender and a MAC."""
        su = v["su"] if s.keeps("voters are preparers") else {**s.choose(v["kid"], v["runs"], range(1, 20), ()), **v["su"]}
        ok = [l for l, m in votes if l in su and (l in among or not s.keeps("voters are preparers") and l not in v["both"] or not s.keeps("voters are members")) and m == s.ballot(dict(v, su=su), l, s.j, word, d)]
        if len(ok) < len(votes) and not (s.keeps("a false vote drops alone") or s.corrupt):
            raise Refused("a false vote")
        return len(set(ok)) if s.keeps("distinct voters") else len(ok)

    def cast(s, voted): return int(voted or not s.keeps("own vote if cast"))

    def enough(s, rule, got, need):
        """With the rule dropped one vote less serves."""
        if not s.corrupt and got < need - (not s.keeps(rule)):
            raise Refused(rule)

    def witness(s, view):
        s.need(no_other_field=set(view) <= VIEW)
        v = s.form(view)
        s.need(other_forms=s.A.star(v["star"]) and (v["pick"] is None or isinstance(v["pick"], tuple) and len(v["pick"]) == 2))
        v["su"] = s.choose(v["kid"], v["runs"], sorted({*v["both"], *v["S"]}), v["S"])
        return v

    def burns(s, v, stage):
        marks = {v["a"]["mark"], v["k"]["mark"]}
        s.need(one_burn="burnt" not in marks and not v["burnt"], items_of_this_list=marks <= {"free", "burnt"} or marks <= {v["d1"], "burnt"})
        v["a"]["mark"] = v["k"]["mark"] = "burnt"
        v.update(burnt=stage, d=s.named_by(v, stage))
        s.lists[v["d1"]] = v
        return s.vote(v, "burn", v["d"], v["both"])

    def mine(s, view):
        """The list that it has joined, or the view of a witness."""
        v = s.witness(view)
        return s.lists[v["d1"]] if s.lists.get(v["d1"], v)["step"] and (s.keeps("role from memory") or s.corrupt) else v

    @step("view")
    def d_1(s, view):
        v = s.mine(view)
        s.need(burn_before_Release=3 not in v["out"])
        if v["step"] == 1 or v["step"] and not s.keeps("own digest of a signer"):
            s.need(holds=v["step"] != 1)
            v.update(star=view["star"], pick=view["pick"])
        return s.burns(v, 2)

    def bare(s, v, name, d, **pts):
        v["bare", name] = d, [x for t in pts.values() for x in t]
        v.setdefault("pts", {}).update(pts)
        return pts

    @step("d1", "votes")
    def d_2(s, d1, votes):
        v = s.held(d1)
        s.need(own_burn=v["burnt"] == 2)
        s.enough("first quorum", s.cast(v["burnt"] == 2) + s.count(v, "burn", s.named_by(v, 2), votes, v["both"]), s.Q)
        s.bare(v, "D2", s.d2(v), coin=v["a"]["coin"], blind=v["a"]["blind"], **(dict(point=s.point(v)) if v["pick"] else {}))
        v["shown"] = {u: v["sub"][u] for u in (1, 2) if u in v["sub"]}
        v["pts"].update(dict(key=s.own(v, "wrap", s.d2(v))) if 2 in v["sub"] else {})
        return dict(v["pts"], sub=v["shown"])

    @step("view", "P", "votes")
    def e_1(s, view, P, votes):
        v = s.mine(view)
        if 3 not in v["out"]:
            s.need(holds=v["step"] != 1 and v["pick"], other_forms=s.A.rows("N", P))
            w = dict(v, P=P)
            s.enough("votes before the test", s.count(w, "burn", s.named_by(w, 3), votes, v["S"]), s.f + 1)
            s.on(v, P, "N", s.point(v), "size of P", "own point in (E1)")
            s.need(one_burn=not v["burnt"])
            v["P"] = P
        return s.burns(v, 3)

    @step("d1", "votes")
    def e_2(s, d1, votes):
        v = s.held(d1)
        s.need(own_burn=v["burnt"] == 3)
        s.enough("quorum in (E2)", s.cast(v["burnt"] == 3) + s.count(v, "burn", s.named_by(v, 3), votes, v["both"]), s.Q)
        v["asked"], v["shown"] = True, {**v.get("shown", {}), **{u: k for u, k in v["sub"].items() if u == "refusal"}}
        return dict(s.bare(v, "E2", s.d3(v), b=s.A.cell(v["k"], v["P"]), short=v["a"]["short"]), sub={u: k for u, k in v["sub"].items() if u == "refusal"})

    @step("d1", "B")
    def e_3(s, d1, B):
        v = s.held(d1)
        s.need(vote_after_E2=v.get("asked"), one_vote="second" not in v, holds="P" in v)
        s.on(v, B, "B", s.A.cell(v["k"], v["P"]), "size of B", "own point on B")
        s.need(B_holds_1=s.A.same(B[0], s.A.bit(1)))
        v["second"] = H(s.d3(v), s.A.enc(B))
        return s.vote(v, "pass", v["second"], v["both"])

    @step("d1", "votes")
    def e_4(s, d1, votes):
        v = s.held(d1)
        s.need(own_vote="second" in v, holds="P" in v)
        s.need(second_quorum=lambda: s.cast("second" in v) + s.count(v, "pass", v.get("second"), votes, v["both"]) >= (s.Q if s.keeps("size of the second quorum") else s.f + 1))
        v["shown"] = {**v.get("shown", {}), **{u: k for u, k in v["sub"].items() if u == 3}}
        out = dict(s.bare(v, "E4", s.d3(v), blind=v["a"]["blind"]), z=s.z(v), sub={u: k for u, k in v["sub"].items() if u == 3})
        v["bare", "Z"] = s.d3(v), out["z"]
        out.update(dict(lock=s.own(v, "lock", s.d3(v))) if 3 in v["sub"] else {})
        v["pts"].update({k: out[k] for k in ("z", "lock") if k in out})
        return out

    def opened(s, v): return s.d3(v) if s.net.on("d3 in the votes of (Z1)") else v["att"]

    @step("d1", "key")
    def z_1(s, d1, key):
        v = s.held(d1)
        s.need(showing_after_Release=3 in v["out"], holds="P" in v)
        s.need(showing=lambda: s.A.same(key, s.own(v, "lock", s.d3(v))))
        return s.vote(v, "open", s.opened(v), [l for l in v["both"] if l not in v["S"] or not s.keeps("votes toward witnesses")])

    @step("view", "P", "votes")
    def z_2(s, view, P, votes):
        v = dict(s.witness(view), P=P)
        s.need(holds=v["pick"], other_forms=s.A.rows("N", P))
        old = s.lists.get(v["d1"], {})
        s.need(role_from_memory=not old.get("step"), free_or_burnt_on_d3=v["a"]["mark"] == "free" or old.get("burnt") == 3 and s.d3(old) == s.d3(v))
        s.enough("votes in (Z2)", s.count(v, "open", s.opened(v), votes, v["S"]), s.f + 1)
        z = s.z(v)
        if s.keeps("(Z2) spends"):
            s.spend(items=[v["att"]])
        return z

    @step("items")
    def spend(s, items):
        if s.keeps("spend ends the list"):
            items = items + [v[k] for v in s.lists.values() if {v["att"], v["kit"]} & set(items) for k in ("att", "kit")]
        for x in items:
            s.gone.update([x] * (x in s.items and s.keeps("spent is final")))
            s.items.pop(x, {})["mark"] = "spent"
        if s.keeps("spend ends the list") or s.corrupt:
            s.lists = {d: v for d, v in s.lists.items() if not {v["att"], v["kit"]} & set(items)}
        return True

    # ---- Table E
    def first(s, x): return next(su for su in x["runs"] if su in s.runs and su in s.keys[x["kid"]]["runs"])

    @step("name", "hash?")
    def view(s, name, hash=None):
        x = s.batches.get(name) or s.lists.get(name)
        s.need(view_after_an_opening=x and x.get("shown") is not None and (x["use"] != "gen" if "rid" in x else x["shown"]), holds=x)
        if "rid" in x:
            pre = dict(word="batch", kid=x["kid"], took=x["took"], sent=[{k: y for k, y in m.items() if k in ("lists", "terms", "blind", "mu", "point", "audit")} for m in x["sent"]], keys=x.get("shown", {}), points=(x.get("diff") or s.A.diff(s, x)) if x["set"] and PARTS[x["kind"]] == "ax" else None)
        else:
            pre = dict(word="list", keys=x.get("shown", {}), w=x["a"]["w"], bare=x.get("pts", {}), sent={u: y for u, y in x["out"].items() if u in x.get("shown", {}) or y == "none"},
                       **{k: x.get(k) for k in ("kid", "S", "mu", "att", "kit", "runs", "turns", "star", "pick", "P")})
        h = H(s.A.enc(pre)) if hash is None or s.keeps("view formed") else hash
        return dict(su=s.first(x), pre=pre, sig=s.sign("view", s.first(x), h))

    @step("name", "at", "root?")
    def vouch(s, name, at, root=None):
        x = s.batches.get(name) or s.lists.get(name) or {}
        s.need(steps_on_single_wires=at in SINGLE, holds=("bare", at) in x)
        d, pts = x["bare", at]
        leaves = [(at, d, i, s.A.enc([y]), x["kid"]) for i, y in enumerate(pts)]
        r = globals()["root"](s.first(x), s.j, leaves) if root is None or s.keeps("root formed") else root
        return dict(su=s.first(x), leaves=leaves, sig=s.sign("point", s.first(x), r))
