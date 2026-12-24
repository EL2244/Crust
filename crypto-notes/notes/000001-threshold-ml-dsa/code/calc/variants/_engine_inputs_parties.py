"""Holders for large_engine_inputs.py. Each step takes one message and makes the tests of Tables A, B and D in proofs/seed-engine-large.md.
A corrupt holder runs the same code and skips the tests under need(). It still refuses a message that names what it does not hold, a reply to no batch or to a round other than the current or the previous one, and fields or values of a wrong name or form. It takes a slice at any time on each wire that has a draft, and applies the lies that a play gives it.
"""
import copy
from functools import reduce

from _engine_inputs_plan import *
from _forms_parties import eq, good, total
from _inputs_kit import H, Party, Refused, step

RULES, E, MEMO = {}, RINGS["E"], {}


class Ctx:
    """What a program may read of the record. A copy in the request serves only if the rule that forms the value is dropped."""

    def __init__(s, pf, mem, lasting, body, keeps): s.pf, s.mem, s.lasting, s.body, s.keeps = pf, mem, lasting, body, keeps
    def rec(s, x): return s.mem["wires"][s.body["wires"][x]] if x in s.body["wires"] else s.lasting[x]
    def shape(s, x): return tuple(s.body["shape"][x]) if x in s.body["shape"] and not s.keeps("shape from the record") else (s.rec(x)["dom"], s.rec(x)["single"])
    def pos(s, a): return s.body["pos"][a] if a in s.body["pos"] and not s.keeps("slot from the record") else s.mem["addr"][a]["pos"]
    def panel(s, P): return tuple(s.body["panel"]) if s.body["panel"] and not s.keeps("panel from the program") else P
    def named(s, x): return {s.pos(a) for a in s.body["addrs"] if s.mem["addr"][a]["key"] == s.body["wires"][x]}


def deals(pr):
    """Each deal with its number among those of its dealer, ring and code. A lift has a second step over bits."""
    count = {}
    for label, r, kind, p, n in pr.deals:
        i = count[p, r, kind] = count.get((p, r, kind), -1) + 1
        yield label, r, ("src", "lanes", False) if kind == ("lift",) else kind, p, n, (kind, i)
        if kind == ("lift",): yield ("pool", "E", ("aimed",), label[3]), "E", ("zero", False), p, n, (("aimed",), i)


def wedged(pf, r, kind, p, at): return (r, at[0]) in pf["cols"] and len(pf.system(r, kind, p)[3]) >= 2
def stream(on, key, shape, rid, p, r, at): return RINGS[r].rnd(shape, key, "deal", rid, p if on("dealer in the position") else "", r, at if on("word in the position") else at[0])


def block(on, key, rid, p, r, at, d, a, c, shape):
    """The values for pairs of columns of the parties a <= c in deal d."""
    x = RINGS[r].rnd(shape if on("both columns in the position") else (1, 1), key, "pairs", rid, p if on("dealer in the position of a pair") else "", r, at, d if on("deal in the position") else "", a, c) + np.zeros(shape, np.int64)
    return (np.triu(x, 1) - np.triu(x, 1).T) % RINGS[r].mod if a == c else x


def mixed(pr, part):
    out = {}
    for r, kind in list(pr.pools) + [("E", ("aimed",))] * (("R", ("lift",)) in pr.pools):
        w, xs = RINGS[r].w, [part(("pool", r, kind, i)) for i in range(len(pr.pf["dealers"]))]
        out[r, kind] = np.concatenate([mm(pr.pf.mix(r), np.concatenate([x[t:t + w].reshape(w, -1) for x in xs]), RINGS[r].mod) for t in range(0, len(xs[0]), w)]).reshape((-1,) + xs[0].shape[1:])
    return out


def root(theta, e, m):
    x = e.copy()
    for i in range(1, m): x += ((x * x + x - theta) >> i & 1) << i
    return x


def coef(view, pr, c, r, n, const=False):
    if isinstance(c, tuple) and c[0] == "lift":
        pl = pr.find(c[1]); e = view.get(("e", c[1]), 0); r0 = root(view["sq", c[1]], np.zeros(n, np.int64), pl["m"]); a = (1 - 2 * e) * np.array([pow(int(-1 - 2 * x), -1, 16) for x in r0])
        return c[2] * (e - a * r0 if const else a) % 16
    return (np.zeros(n, np.int64) + (1 if c is None else c[2] + c[3] * np.ravel(view[c[1]])[:n] if isinstance(c, tuple) else np.asarray(c))) % RINGS[r].mod


def put(pr, on, pl, e, x):
    """The slots that a reply or a list adds to the wire x."""
    w = pr.w[x]; m = pr.w[w.get("mask", x)]; B = pr.pf.base(m["ring"], m["dom"], m["single"])
    if w["dom"] == "equal" and w["how"] == "pub" and not on("replies lie in the domain"): return e @ pr.pf.base(w["ring"], "plain" if w["ring"] != "F" else "whole", False) % RINGS[w["ring"]].mod
    return e @ B[pl["pos"] if "pos" in pl and (pl["panel"] or pl["kind"] != "keep") else slice(None)] % RINGS[w["ring"]].mod


def count(pr, on, pl, x): w = pr.w[x]; return pr.pf.K if w["dom"] == "equal" and w["how"] == "pub" and not on("replies lie in the domain") else len(pl["pos"])


class Holder(Party):
    def __init__(s, net, j, corrupt=False):
        super().__init__(net, j, corrupt)
        s.j, s.store, s.lie, s.peek = j, dict(profiles={}, runs={}, admitted={}, lasting={}), {}, None
        s.mem = dict(salt=None, batches={}, wires={}, addr={})

    def on(s, rule):
        """A rule that shapes messages or rows. Corrupt parties follow it too."""
        s.net.met.add(rule)
        return rule not in s.net.drop

    def do(s, name, b, x): return s.lie[name](s, b, x) if name in s.lie else x
    def restart(s, copy_): s.mem = dict(salt=None, batches={}, wires={}, addr={}) if s.keeps("restart") else copy.deepcopy(copy_)

    @step("kid", "terms")
    def take(s, kid, terms):
        pf = Profile(**terms); table_a(s, pf); s.store["profiles"][kid] = pf
        return True

    @step("kid", "run", "origin")
    def admit(s, kid, run, origin):
        pf, rec = s.store["profiles"].get(kid), s.store["runs"].get(run)
        if not pf or not rec or rec["origin"] != origin: raise Refused("held")
        s.need(holders_of_the_run=rec["ids"] == pf["ids"], dealer_of_the_profile=origin in ("own", pf["dealer"]))
        s.store["admitted"].setdefault(kid, set()).add(run)
        return True

    @step("kid", "dealer", "wires")
    def dealt(s, kid, dealer, wires):
        """Takes the lasting wires of a key, once. The dealer is read from the link, and the name of the key hashes it, by (S2) in proofs/seed-engine.md."""
        if kid not in s.store["profiles"]: raise Refused("held")
        s.need(dealer_of_the_key=dealer == s.store["profiles"][kid]["dealer"], dealer_in_the_name=kid == H("dealt", dealer), taken_once=kid not in s.store["lasting"])
        s.store["lasting"][kid] = wires
        return True

    @step("kid", "run")
    def salt(s, kid, run):
        if kid not in s.store["profiles"] or run not in s.store["runs"]: raise Refused("held")
        s.need(admitted_run=run in s.store["admitted"].get(kid, ()), holders_of_the_run=s.store["runs"][run]["ids"] == s.store["profiles"][kid]["ids"])      # Name in proofs/seed-engine.md tests the holders again
        s.mem["salt"] = kid, run, s.fresh(64)
        return s.mem["salt"][2]

    def keys(s, b, p, a, c):
        """The key of the dealer p and the owners a and c of two columns."""
        who = sorted({p, a, c})
        if len(who) < 3: return b["mine"] if len(who) == 1 else b["key"][sum(who) - s.j]
        return b["groups"][tuple(who) if s.on("names of groups") else (who[0], who[1], sum(1 << x for x in who) % 32)]

    @step("kid", "run", "salts", "body")
    def request(s, kid, run, salts, body):
        mem, pf = s.mem, s.store["profiles"].get(kid)
        if not pf or run not in s.store["runs"] or body["rule"] not in pf["rules"] or any(x not in mem["wires"] for x in body["wires"].values()) or any(a not in mem["addr"] or mem["addr"][a]["key"] not in body["wires"].values() for a in body["addrs"]):
            raise Refused("held")
        s.need(own_salt=len(salts) == pf.M and mem["salt"] == (kid, run, salts[s.j]), key_of_a_wire=all(mem["wires"][x]["kid"] == kid for x in body["wires"].values()),
               free_addresses=len(set(body["addrs"])) == len(body["addrs"]) and all(mem["addr"][a]["free"] for a in body["addrs"]),
               an_address_for_a_wire=set(body["wires"].values()) <= {mem["addr"][a]["key"] for a in body["addrs"]})
        ctx = Ctx(pf, mem, s.store["lasting"].get(kid, {}), body, s.keeps if not s.corrupt else s.on)
        try: pr = RULES[body["rule"]](ctx, **body["args"]).finish(s.on)
        except KeyError: raise Refused("held")
        if any(x not in (body["wires"] if w["how"] == "carried" else ctx.lasting.keys() - body["wires"].keys()) for x, w in pr.w.items() if w["how"] in ("carried", "lasting")): raise Refused("held")
        table_c(s, pr, ctx)
        rid, mem["salt"] = H("name", kid, run, salts, body), None
        for a in body["addrs"]: mem["addr"][a]["free"] = False
        b = mem["batches"][rid] = dict(pr=pr, rid=rid, kid=kid, body=body, g=rid, at=0, pt={}, own={"fresh": s.net.rng.integers(0, Q, 8)}, full={}, corr={}, view={}, priv={}, sent={}, st={}, loose={},
                                       key=s.store["runs"][run]["keys"], groups=s.store["runs"][run]["groups"], mine=s.fresh() if s.on("fresh own key") else H("own", rid, s.j))
        for x, w in pr.w.items():
            if w["how"] in ("carried", "lasting"): b["pt"][x], b["own"][x] = ctx.rec(x)["pt"], ctx.rec(x).get("own")
        lists, draft, true = {}, {}, None
        for label, r, kind, p, n, at in deals(pr):
            (S, piv, who, left, use, Hc), R = pf.system(r, kind, p), RINGS[r]
            st, mine = np.zeros((n, len(who)), np.int64), range(pf.M) if p == s.j else (s.j,)
            if wedged(pf, r, kind, p, at):
                size, U = len(left), []
                for d in range(-(-n // size)):
                    W = np.zeros((len(use), len(use)), np.int64)
                    for a, c in {(min(a, c), max(a, c)) for a in mine for c in range(pf.M)}:
                        A, C = who[use] == a, who[use] == c
                        if A.any() and C.any(): x = block(s.on, s.keys(b, p, a, c), rid, p, r, at, d, a, c, (A.sum(), C.sum())); W[np.ix_(C, A)] = -x.T % R.mod; W[np.ix_(A, C)] = x
                    U.append(mm(W, Hc.T, R.mod).T)
                st[:, use] = np.concatenate(U)[:n]; pairs = [mm(Hc, u.T, R.mod)[np.triu_indices(size, 1)] for u in U]
            else:
                for l in mine: st[:, who == l] = stream(s.on, s.keys(b, p, l, l), (n, int((who == l).sum())), rid, p, r, at)
            if p != s.j:
                draft[label] = st[:, who == s.j].reshape(n, -1, R.w)
                continue
            aim = pf.In("E", (pf.G("R").values(true.reshape(n, pf.M, 8)) & 1) @ pf.G("E").inn).reshape(n, -1) if at[0] == ("aimed",) else 0
            true = (mm(((st - aim) % R.mod)[:, piv], S, R.mod) + aim) % R.mod; st[:, who == p] = true[:, who == p]
            lists[label], draft[label] = pairs if wedged(pf, r, kind, p, at) else (st - true)[:, left] % R.mod, true[:, who == p].reshape(n, -1, R.w)
            b["full"][label], b["corr"][label] = true.reshape(n, -1, R.w), ((st - true) % R.mod).reshape(n, -1, R.w)
            if label in pr.w: b["own"][label] = pf.vals(r, pr.w[label]["dom"], pr.w[label]["single"], b["full"][label])
        b["pool"], b["draft"] = mixed(pr, draft.get), {x: draft[x][:, 0] for x in pr.w if x in draft}
        for x, w in pr.w.items():
            m = RINGS[w["ring"]].mod
            if "at" in w: b["draft"][x] = b["pool"][w["at"][:2]][w["at"][2]:w["at"][2] + w["n"], w.get("part", 0)]
            if w["how"] in ("late", "back") or w["how"] == "kept" and "mask" in w: b["draft"][x] = b["draft"][w["mask"]] if "mask" in w else np.zeros((1, 8), np.int64)
            if w["how"] == "mixed": b["draft"][x] = sum(int(e) * b["draft"][y] for e, y in w["row"]) % m
            if w["owner"] == s.j and w["how"] in ("owned", "chosen", "col"):
                n = 1 if w["single"] else pf.K; add = np.zeros((w["n"], n * RINGS[w["ring"]].w), np.int64)
                if w.get("fn"):
                    b["own"][x] = np.atleast_2d(s.do(x, b, w["fn"](s.env(b, w["reads"]))))
                    add = lists["slots", x] = s.do(("slots", x), b, (b["own"][x] @ pf.base(w["ring"], w["dom"], w["single"]) - pf.G(w["ring"]).slots(b["full"][x])[:, :add.shape[1]]) % m)
                if w.get("unsliced"): b["add", x] = add
                elif w["how"] != "col": s.mine(b, x, x, add)
        return dict(macs=s.macs(b, "join"), lists=lists)

    def mine(s, b, x, mask, add):
        """The owner forms the polynomial of its wire."""
        w = b["pr"].w[x]; g = b["pr"].pf.G(w["ring"])
        b["full"][x] = (b["full"][mask] + g.poly(add, b["corr"][mask][:, list(w["turn"])].reshape(w["n"], -1), w["single"], w["turn"])) % g.R.mod
        b["pt"][x] = b["full"][x][:, s.j]

    def env(s, b, reads): return dict({x: b["view"][x[1]] if x[0] == "view" else b["priv"][x[1]] if x[0] == "priv" else b["own"].get(x) for x in reads}, fresh=b["own"]["fresh"], j=s.j)

    def pt(s, b, x):
        pr = b["pr"]; w = pr.w[x]
        if w["how"] == "parity":
            a = w["lift"]
            return (b["pt"]["rho", a] + (pr.pf.In("E", b["view"].get(("e", a), np.zeros(8, np.int64)) @ pr.pf.G("E").inn)[:, s.j] if pr.find(a)["public"] else b["pt"]["root", a])) % 2
        return sum(c * s.pt(b, y) for c, y in w["parts"]) % RINGS[w["ring"]].mod if w["how"] == "sum" else RINGS[w["ring"]].one[None] if w["how"] == "one" else b["pt"][x]

    def words(s, b, use, j, v):
        hows = {"echo 1": ("owned", "chosen") if s.on("words of the first echo") else (), "echo 2": ("late",) if s.on("words of the second echo") else ()}.get(use, ())
        xs = [x for x, w in b["pr"].w.items() if w["owner"] == j and w["how"] in hows and not w.get("unsliced") and (s.on("words on masks") or not any(u.get("mask") == x for u in b["pr"].w.values()))]
        return [b["pt"][x] if v == s.j else s.peek(v, b["rid"], x) if s.corrupt else b["full"][x][:, v] for x in xs]

    def mac(s, b, use, j, v, more): return H(b["key"][j if v == s.j else v], "mac", use, b["g"], (j, v) if s.on("ends of a MAC") else (), s.words(b, use, j, v), more)
    def macs(s, b, use, more=None): return {v: s.mac(b, use, s.j, v, more) for v in range(b["pr"].pf.M) if v != s.j}
    def summed(s, b, use, x, more=lambda j: None): return x == total(s.mac(b, use, j, s.j, more(j)) for j in range(b["pr"].pf.M) if j != s.j)
    def pads(s, b, r, shape, name, panel=None): return sum((1 if s.j < l else -1) * RINGS[r].rnd(shape, b["key"][l], "pad", b["at"], b["g"], r, name if s.on("place in a pad") else "") for l in panel or range(b["pr"].pf.M) if l != s.j) % RINGS[r].mod
