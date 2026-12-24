"""Machines and places of proofs/tables-large-absent.md. Each step takes one message and makes the tests of Tables A to D and of moves between places.
A place has a disk and a memory. The field say holds what a coordinator says of values that a place forms, and an honest place reads it only if the rule is dropped. Its entry crash is no such value: it stands for a machine that stops between storing a trigger and Erase, and the play adds the restart.
Tests with no name of a rule have no play."""
from ast import literal_eval
from collections import defaultdict

from _absent_forms import *

ZERO, pair = bytes(32), lambda a, b: (min(a, b), max(a, b))
xors = lambda xs: functools.reduce(xor, xs, ZERO)


def must(ok, why="form"):
    if not ok: raise Refused(why)


def fits(p):
    """The conditions on a profile, but for 2T - N > f."""
    return p["T"] >= 2 * p["f"] + 1 and p["T"] <= p["N"] and all(z & (z - 1) == 0 and z <= p["kmax"] for zs in p["kz"].values() for z in zs)


def panels(p, k): return p.get("panel") or max([k] + list(p["kz"].get(k, ()))) + p["f"]
def report(dsc, order, kid, rho, t): return b"R" + repr((dsc, order, kid, rho, t)).encode()


class Machine(Party):
    def __init__(s, net, name, corrupt=False):
        super().__init__(net, name, corrupt)
        s.places, s.triggers, s.lasting = [], [], net.pair("sig")

    def draw(s, num, order=None, rank=1, caps=(9, 3)):
        p = Holder(s, num, order, rank, caps)
        s.places.append(p)
        return p

    def live(s): return [p for p in s.places if not p.gone]
    def above(s, t, order): return any(t == u and o > order for u, o in s.triggers)
    def read(s): s.net.tell(s.lasting[0]), [p.read() for p in s.places]

    @step("msg", "sig", "say?")
    def trigger(s, msg, sig, say={}):
        _, order, _, rho, t = literal_eval(msg[1:].decode())
        key = t if s.keeps("trigger key") else say.get("key", t)
        s.need(trigger_domain=msg[:1] == b"R")
        must(any((rho, t) in p.serves() for p in s.live()) and s.net.S.verify(key, msg, sig), "verify")
        s.triggers.append((t, order if s.keeps("signed order") else say.get("order", order)))
        if not say.get("crash"):
            s.erase()
        return True

    def erase(s):
        for p in s.live():
            if any(o > p.order and (t in dict(map(reversed, p.serves())) or not s.keeps("own key only")) for t, o in s.triggers):
                p.erase()

    def restart(s):
        for p in s.places:
            p.mem = defaultdict(dict)
        if s.keeps("start erases"):
            s.erase()


class Place(Party):
    def __init__(s, machine, num, order, rank, caps):
        super().__init__(machine.net, (machine.name, num, order, rank), machine.corrupt)
        s.machine, s.num, s.order, s.S, s.gone, s.lie = machine, num, order, machine.net.S, False, {}
        s.dk, s.ek = s.net.pair("kem")
        s.tk, s.vk = s.net.pair("sig") if order is not None and s.keeps("report key") else machine.lasting      # the key of the link for reports
        s.disk, s.mem = defaultdict(dict, label=(order, num, rank, caps), born=[H(p.ek) for p in machine.live()], echoed=False, link=s.fresh()), defaultdict(dict)
        s.net.places.append(s)

    def on(s, rule):
        """A rule on how a value is formed, which cheaters follow too."""
        s.net.met.add(rule)
        return rule not in s.net.drop

    def read(s):
        n = s.net
        if not s.gone: n.tell(s.dk, s.tk)
        n.show([s.disk, s.mem])

    def erase(s):
        runs = {} if s.machine.keeps("erase runs") else s.disk["runs"]
        for side, rule in (("out", "erase moves"), ("in", "erase arrivals")):      # moves that leave this place, and moves that come to it
            for mv in s.mem[side].values():
                if s.machine.keeps(rule): mv.get("old", {}).clear(), mv.clear()
        s.gone, s.disk, s.mem = True, defaultdict(dict, runs=runs), defaultdict(dict)

    @property
    def p(s): return s.disk["desc"]["profile"]
    def serves(s):
        """The keys that the description, the store or the note of a repair names."""
        return {(x["rho"], x["t"]) for x in [s.disk["desc"], s.disk["noted"], *s.disk["store"].values()] if x and x["t"]}

    def holders(s, L): return s.num in L and set(L) <= set(s.disk["keys"])
    def count(s, what, rule): return (s.disk if s.keeps(rule) else s.mem)["count"].get(what, 0)
    def raise_(s, what, rule, by): (s.disk if s.keeps(rule) else s.mem)["count"][what] = s.count(what, rule) + by

    # Table A
    @step("desc")
    def take(s, desc):
        p, (order, num, rank, caps) = desc["profile"], s.disk["label"]
        must(not s.gone and not s.disk["desc"] and fits(p) and sorted(desc["keys"]) == list(range(p["N"])) and desc["order"] == order and desc["caps"] == caps and (rank > 1 or (desc["keys"][num], desc["tell"][num]) == (s.ek, s.vk)))
        s.need(slots_at_T=any(z <= k and p["T"] > 2 * (p["f"] + k - 1) for k, zs in p["kz"].items() for z in zs), rank_cap=rank <= caps[1], meet=2 * p["T"] - p["N"] > p["f"], order_cap=order is None or order <= p["nc"], late_place=order is None or not s.machine.above(desc["t"], order))
        s.disk.update(desc=desc, dsc=H("dsc", desc), keys={j: (1, ek) for j, ek in desc["keys"].items()} | {num: (rank, s.ek)})
        return s.disk["dsc"]

    @step("label", "ek")
    def seat(s, label, ek):
        """The label is the authentic one of the key."""
        order, num, rank, caps = label
        must(caps == s.disk["label"][3])
        s.need(rank_rises=rank > s.disk["keys"][num][0], seat_order=order == s.order, rank_cap=rank <= caps[1])
        s.disk["keys"][num] = (rank, ek)
        return True

    @step("members", "star")
    def run0(s, members, star):
        must(not s.gone and rising(members) and s.holders(members) and rising(star) and set(star) <= set(members))
        s.need(run_cap=s.count("runs", "runs on disk") < s.disk["label"][3][0])
        s.raise_("runs", "runs on disk", 1)
        s.mem["run"] = dict(members=members, star=star, salt=s.fresh(), at=0)
        return s.mem["run"]["salt"]

    @step("salts", "say?")
    def run1(s, salts, say={}):
        r = s.mem["run"]
        must(r and r["at"] == 0 and len(salts) == len(r["members"]) and salts[r["members"].index(s.num)] == r["salt"])
        keys = {j: s.disk["keys"][j] for j in r["members"]} | ({} if s.keeps("peer keys") else say.get("keys", {}))
        r.update(at=1, keys=keys, name=H("run", s.disk["dsc"], keys, r["star"], salts), peers=[l for l in r["members"] if l != s.num and {l, s.num} & set(r["star"])])
        r["out"] = {l: s.net.encaps(keys[l][1], s.fresh()) for l in r["peers"]}
        for l in r["peers"]:
            s.net.made[keys[l][1]] = s.net.made.get(keys[l][1], 0) + (not s.corrupt)
        return {l: ct for l, (ct, _) in r["out"].items()}

    @step("cts")
    def run2(s, cts):
        r = s.mem["run"]
        must(r and r["at"] == 1 and sorted(cts) == r["peers"])
        r.update(at=2, pair={})
        for l, ct in cts.items():
            both = (r["out"][l][1], s.net.decaps(s.dk, ct))[::1 if s.num < l else -1]
            r["pair"][l] = H("pair", r["name"], pair(s.num, l), both)
            s.net.rule(both, r["pair"][l])
        return {l: H(k, "echo", r["name"], s.num, l) for l, k in r["pair"].items()}

    @step("macs")
    def run3(s, macs):
        r = s.mem.pop("run", None)
        must(r and r["at"] == 2 and macs == {l: H(k, "echo", r["name"], l, s.num) for l, k in r["pair"].items()})
        s.disk["runs"][r["name"]] = dict(pair=r["pair"], rank={j: x[0] for j, x in r["keys"].items()})
        return r["name"]

    @step("dealer", "salt", "keys", "ranks")
    def dealt_run(s, dealer, salt, keys, ranks):
        name = H("dealt run", dealer, salt, s.disk["dsc"], ranks)
        must(name not in s.disk["runs"] and s.linked(dealer) and (dealer == s.p["dealer"] or not s.keeps("named dealer")))
        s.disk["runs"][name] = dict(pair=keys, rank=ranks)
        return name

    @step("name", "use")
    def admit(s, name, use):
        must(name in s.disk["runs"])
        s.disk["admit"][name, use] = True
        return True

    def choose(s, names, peers, use):
        """For each peer the first run of the list that may serve."""
        shelf = s.disk["runs"] if s.keeps("own runs") else {k: v for p in s.machine.live() for k, v in p.disk["runs"].items()}
        out, have = {}, s.disk["keys"]
        uses = ("gen", "deal") if use in ("gen", "deal") and not s.keeps("kind admitted") else (use,)
        for l in set(peers) - {s.num}:
            for x in names:
                r = shelf.get(x)
                if r and l in r["pair"] and (any((x, u) in s.disk["admit"] for u in uses) or not s.keeps("admitted")) and (all(r["rank"][y] >= have[y][0] for y in (l, s.num)) or not s.keeps("rank read")):
                    out[l] = (x, r["pair"][l])
                    break
            else:
                s.need(no_run=False)
                out[l] = (ZERO, ZERO)
                s.net.tell(ZERO)
        return out

    def seed(s): return s.disk["seed"] or s.mem["seed"]

    def linked(s, dealer): return dealer != s.p["dealer"] or s.disk["link"]
    def unlink(s):
        if s.order is not None and s.keeps("link goes"): s.disk["link"] = None

    def first(s, rho, t, new=True):
        """The tests before a first key is written, or the key of a repair is noted."""
        s.need(one_key=s.order is None or s.serves() <= {(rho, t)} and not (new and s.disk["store"]), noted_seed=s.seed() in ({}, rho))
        if new and s.order is not None and s.keeps("late store") and s.machine.above(t, s.order):
            s.erase()
            raise Refused("late store")

    def write(s, kid, **x):
        s.disk["store"][kid] = dict(x, own=s.fresh())
        s.disk["admit"].update({(r, kid): True for r in x["runs"]})
        return kid

    @step("dealer", "salt", "rho", "t", "L", "runs", "pts", "turns")
    def deal(s, dealer, salt, rho, t, L, runs, pts, turns):
        kid = H("dealt", dealer, salt, s.disk["dsc"], L, runs, rho, t)
        must(not s.gone and kid not in s.disk["store"] and s.holders(L) and rising(L) and s.linked(dealer))
        s.need(named_dealer=dealer == s.p["dealer"], empty_at_deal=not s.disk["desc"]["t"])      # dealer stands for the far end of the link
        s.first(rho, t)
        mine = {x for x, _ in s.choose(runs, L, "deal").values()}
        s.disk["turns"].update({H("turns", kid, len(x)): dict(kid=kid, pts=x) for x in turns})
        s.unlink()
        return s.write(kid, pts=pts, rho=rho, t=t, L=L, runs=[r for r in runs if r in mine], origin="dealt")

    @step("dealer", "kid", "pts")
    def late_turns(s, dealer, kid, pts):
        s.need(turns_with_deal=False)
        must(not s.gone and kid in s.disk["store"] and s.linked(dealer) and H("turns", kid, len(pts)) not in s.disk["turns"])
        s.need(named_dealer=dealer == s.p["dealer"])
        s.disk["turns"][H("turns", kid, len(pts))] = dict(kid=kid, pts=pts)
        return True

    @step("kid")
    def tell_key(s, kid):
        """The report to whoever publishes the key, on an authentic link."""
        must(s.disk["store"].get(kid, {}).get("origin"))
        s.need(report_marked=kid in s.disk["marks"])
        st = s.disk["store"][kid]
        x = (s.disk["dsc"], kid, st["rho"], st["t"], st["origin"], tuple(st["L"]))
        s.net.links.add((s.vk, x))
        return x

    @step()
    def abandon(s):
        s.need(abandon=not s.disk["echoed"], keep_repair=all(x["L"] for x in s.disk["store"].values()))
        s.erase()
        return True


class Outsider(Party):
    def __init__(s, net, desc, origin, least):
        super().__init__(net, "outsider")
        s.desc, s.origin, s.least = desc, origin, least

    @step("key", "by", "msg", "sig")
    def publish(s, key, by, msg, sig):
        must(key[0] == H("dsc", s.desc) and key[4] == s.origin and all((s.desc["tell"][j], key) in s.net.links for j in by))
        must(s.desc["order"] is None or msg[:1] == b"R" and literal_eval(msg[1:].decode())[3:] == key[2:4] and s.net.S.verify(key[3], msg, sig), "trigger")
        s.need(reports=len(set(by) if s.keeps("distinct reports") else by) > s.desc["profile"]["f"], size_of_L=len(key[5]) >= s.least)
        return key


FIELDS = dict(attempts="kz load count", kits="count", turns="kz", gen1="", gen2="", repair="O R rho t profile", new="O old olds", old="O old olds")


class Preparer(Place):
    # Table B
    @step("use")
    def salt(s, use):
        must(not s.gone and s.disk["desc"] and (use[0] != "kid" or use[1] in s.disk["store"]) and (use[0] != "move" or use[1] in s.disk["approved"]))
        s.mem["salt"] = dict(use=use, salt=s.fresh())
        return s.mem["salt"]["salt"]

    @step("req", "say?")
    def join(s, req, say={}):
        kind, p, mine = req["kind"], s.p, s.mem.pop("salt", None)
        must(not s.gone and req.keys() == {"kind", "use", "L", "k", "runs", "salts", *FIELDS[kind].split()})
        use, f, k, old = req["use"], p["f"], req["k"], kind == "old"
        L, salts = (req["O"], req["olds"]) if old else (req["L"], req["salts"])
        must(s.holders(L) and len(salts) == len(L) and use[0] == dict(gen1="gen", gen2="gen", repair="repair", new="move", old="move").get(kind, "kid"))
        s.need(own_salt=mine == dict(use=use, salt=salts[L.index(s.num)]), set_once=rising(L))
        b = dict(kind=kind, L=L, k=k, f=f, at=1, src=[], test=[], kid=use[1], serves=use[1], req=req)
        getattr(s, "ask_" + kind.rstrip("12"))(b, req, say)
        f, d = b["f"], b["f"] + k - 1
        must(1 <= k <= p["kmax"])
        s.need(size=len(L) >= 2 * d + 1)
        b["keys"] = b.get("keys") or s.choose(req["old" if old else "runs"], L, b["serves"])
        b["g"] = b["rid"] = H("name", {**req, "kind": "move" if use[0] == "move" else kind}, old)
        b["src"] += [("by%d" % i, r, s.S.rings[r].deg, e, False) for i, (r, e) in enumerate(b["test"])]
        s.mem["batch"][b["rid"]] = b
        return dict(macs=s.macs(b, "join", L), lists=s.dealing(b))

    def held(s, b):
        must(b["kid"] in s.disk["store"], "not held")
        return s.disk["store"][b["kid"]]

    def ask_attempts(s, b, req, say):
        p, k, kz, M, d = s.p, b["k"], req["kz"], len(b["L"]), b["f"] + b["k"] - 1
        b["s"], b["T"] = s.held(b)["pts"], panels(p, k)
        must(1 <= req["count"] <= k and b["T"] <= M and kz & (kz - 1) == 0 and 1 <= kz <= p["kmax"])
        s.need(T_preparers=M >= p["T"], kz=kz in p["kz"].get(k, ()), kz_degree=b["f"] + kz - 1 < min(p["T"], b["T"]), cap=s.count(s.held(b)["t"], "count on disk") + req["count"] <= p["cap"])
        s.raise_(s.held(b)["t"], "count on disk", req["count"])
        if req["load"]:
            x = s.mem["loads"].get(req["load"])
            must(x, "not held")
            s.need(load_kid=x["kid"] == b["kid"], load_slots=x["k"] == k, load_holders=set(b["L"]) <= set(x["L"]))
            b["K"] = x["pts"]
        else:
            b["src"].append(("mask", 0, s.S.size[0], d, True)), b["test"].append((0, d))
        b["src"].append(("mu", 2, req["count"] * s.S.n // kz, b["f"] + kz - 1, False))

    def ask_kits(s, b, req, say): s.held(b)

    def ask_turns(s, b, req, say):
        kz = req["kz"]
        must(kz & (kz - 1) == 0 and kz <= s.p["kmax"])
        s.need(turn_slots=kz <= b["k"], turn_degree=b["f"] + kz - 1 < s.p["T"])
        b["s"], b["wide"] = s.held(b)["pts"], kz if s.on("low turns") else b["k"]
        b["src"].append(("mask", 2, s.S.n, b["f"] + b["wide"] - 1, False)), b["test"].append((2, b["f"] + b["wide"] - 1))

    def ask_gen(s, b, req, say):
        d, b["serves"] = b["f"] + b["k"] - 1, "gen"
        must(b["k"] >= 2)
        if b["kind"] == "gen1":
            s.need(empty_at_gen=not s.disk["desc"]["t"], one_key=s.order is None or not s.disk["store"])
            b["src"].append(("m", 2, 1, d, True)), b["test"].append((2, d))
        else:
            one = b["one"] = s.mem.pop("gen", None)
            must(one, "order")
            s.need(one_L=one["L"] == b["L"], one_k=one["k"] == b["k"], one_list=one["req"]["runs"] == req["runs"])

    def macs(s, b, label, to, *body): return {l: s.mac(b, label, s.num, l, *body) for l in to if l != s.num}

    def mac(s, b, label, a, z, *body):
        l, both = a + z - s.num, b["kind"] == "old" and label != "join"
        keys = [b["keys"][l][1]] + ([b["other"][l][1]] if both and s.on("both macs") else [])
        ends = (a, z) if not both or s.on("mac ends") else pair(a, z)
        return xors([H(x, label, b["g"], ends, b["req"]["use"] if both else 0, s.net.raw(body)) for x in keys])

    def heard(s, b, label, who, total, body=lambda l: ()): return total == xors([s.mac(b, label, l, s.num, *body(l)) for l in who if l != s.num])

    def pads(s, R, n, keys, who, *label):
        out = R.zero(n)
        for l in who:
            if l != s.num:
                x = R.draw(keys[l][1], n, "pad", pair(s.num, l), *label)
                out = R.add(out, x if s.num < l else R.neg(x))
        return out

    def dealing(s, b):
        L, rows, own, lists = b["L"], len(b["L"]) - b["f"], s.fresh(), {}
        b["own"], b["pts"], rest = own, {}, [l for l in L if l != s.num]
        for name, r, n, d, equal in b["src"]:
            R, each = s.S.rings[r], -(-n // rows)
            flows = lambda a, z: R.draw(b["keys"][a + z - s.num][1] if a != z else own, each, "deal", b["rid"], a, z, name)
            st = {l: flows(s.num, l) for l in rest + [s.num]}
            word = R.line({l: st[l] for l in (rest + [s.num])[:d + 1]}, L + slots(b["k"]))
            lists[name] = dict(off={l: R.sub(st[l], word[l]) for l in rest}, gap=[R.sub(word[-1], word[t]) for t in slots(b["k"])] if equal else [])
            b["pts"][name] = mix(R, [word[a] if a == s.num else flows(a, s.num) for a in L], rows, n)
        return lists

    def batch(s, rid, at):
        b = s.mem["batch"].get(rid)
        must(b and b["at"] == at, "order")
        b["at"] = None      # a refusal from here on ends the batch
        return b

    @step("rid", "total", "slices")
    def dealt(s, rid, total, slices):
        b = s.batch(rid, 1)
        s.need(join=lambda: s.heard(b, "join", b["L"], total))
        if b["kind"] == "repair" and "s" not in b and s.order is not None:
            s.need(late_repair=not s.machine.above(b["req"]["t"], s.order))
            s.first(b["req"]["rho"], b["req"]["t"], False)
            if s.keeps("note key"): s.disk["noted"] = dict(rho=b["req"]["rho"], t=b["req"]["t"])
            s.unlink()
        must(slices.keys() == b["pts"].keys() and all(s.S.rings[r].ok(slices[x], n) for x, r, n, _, _ in b["src"]))
        for x, r, *_ in b["src"]:
            b["pts"][x] = s.S.rings[r].add(b["pts"][x], slices[x])
        b["at"], out = 2, None
        if "mask" in b["pts"]:
            _, r, n, d, equal = b["src"][0]
            R, panel = s.S.rings[r], b["L"][:d + 1]
            if s.num in panel:
                w = [row[panel.index(s.num)] for row in R.w(panel, slots(b["k"] if equal else b["wide"]))]
                if equal:
                    out = [R.scale(w[0], R.sub(b["s"][0], b["pts"]["mask"]))]
                else:
                    kz = b["req"]["kz"]
                    turns = np.concatenate([s.S.turn(b["s"][2], t).reshape(-1, kz) for t in range(kz)])
                    out = [R.sub(R.scale(w[0] * (t < kz), turns[:, min(t, kz - 1)]), R.scale(x, b["pts"]["mask"])) for t, x in enumerate(w)]
                out = [R.add(x, s.pads(R, n, b["keys"], panel, "place", rid, t)) for t, x in enumerate(out)]
        return dict(terms=out)

    @step("rid", "cut")
    def placed(s, rid, cut):
        b = s.batch(rid, 2)
        if "mask" in b["pts"]:
            R = s.S.rings[b["src"][0][1]]
            must(R.ok(cut, b["src"][0][2]))
            b["K"] = R.add(b["pts"]["mask"], cut)
        b.update(at=3, note=s.fresh())
        return b["note"]

    @step("rid", "notes")
    def noted(s, rid, notes):
        b = s.batch(rid, 3)
        must(len(notes) == len(b["L"]))
        s.need(own_note=notes[b["L"].index(s.num)] == b["note"])
        b.update(at=4, g=H("chain", rid, notes))
        return s.macs(b, "echo", b["L"])

    def wires(s, b):
        x = b["pts"]
        if b["kind"] == "old": return b["s"] if s.on("F0 sums") else [y[:0] for y in b["s"]]
        return [b["K"]] if "mask" in x else [x["m"]] if "m" in x else [x[y] for y in ("m0", "m1", "m2") if y in x]

    @step("rid", "total")
    def echoed(s, rid, total):
        b = s.batch(rid, 4)
        s.need(echo=lambda: s.heard(b, "echo", b["L"], total))
        R = s.S.rings
        b.update(at=5, y=[R[r].add(b["pts"]["by%d" % i], R[r].comb(R[r].alpha(len(x), "form", b["g"], i), x)) for i, ((r, _), x) in enumerate(zip(b["test"], s.wires(b)))])
        return dict(pts=b["y"], macs=s.macs(b, "form", b["L"], b["y"]))

    def listed(s, b, label, who, shape, own, pts, total, rules):
        """All points from those of the first d + 1 members. Tests the own point and the sum of the MACs of all others."""
        R = s.S.rings
        must(len(pts) == len(shape) and all(len(x) == len(who[:d + 1]) and all(R[r].ok(y, R[r].deg) for y in x) for (r, d), x in zip(shape, pts)))
        at = sorted(set(who) | {s.num}) + [-1]
        seen = [R[r].line(dict(zip(who, x)), at) for (r, _), x in zip(shape, pts)]
        s.need(**{rules[0]: lambda: all(R[r].same(x[s.num], y) for (r, _), x, y in zip(shape, seen, own)), rules[1]: lambda: s.heard(b, label, who, total, lambda l: [[x[l] for x in seen]])})
        return [x[-1] for x in seen]

    @step("rid", "pts", "total")
    def formed(s, rid, pts, total):
        b = s.batch(rid, 5)
        s.listed(b, "form", b["L"], b["test"], b["y"], pts, total, ("form_point", "form_macs"))
        b["at"] = 6 if b["kind"] in ("attempts", "kits", "turns", "gen1", "gen2") else "passed"
        if b["at"] == 6:
            s.net.ideal.give(s, b)
        return True

    @step("rid", "out")
    def passed(s, rid, out):
        """The verdict on rows, and all values that the toy does not compute on points, come from the ideal part."""
        b = s.batch(rid, 6)
        kind, g, req = b["kind"], b["g"], b["req"]
        s.net.show(out) if s.corrupt else None
        if kind == "attempts":
            m = s.S.n // req["kz"]
            for i, x in enumerate(out):
                s.mem["items"][g, i] = dict(x, kind="attempt", kid=b["kid"], kz=req["kz"], mu=b["pts"]["mu"][m * i:m * i + m], mark="held")
                s.mem["items"][g, "coin", i] = dict(kind="coin", kid=b["kid"], coin=x["coin"], mark="free")
            s.mem["loads"].setdefault(req["load"] or g, dict(kid=b["kid"], k=b["k"], L=b["L"], pts=b["K"]))
            b["at"] = 7
        if kind == "kits":
            s.mem["items"].update({(g, i): dict(x, kind="kit", kid=b["kid"], mark="free") for i, x in enumerate(out)})
        if kind == "turns":
            s.disk["turns"][g] = dict(kid=b["kid"], pts=list(b["K"].reshape(req["kz"], -1)))
        if kind == "gen1":
            s.mem["gen"] = b
        if kind == "gen2":      # the third list has given rho, and the last one follows
            if s.order is not None:
                s.need(seed_once=not s.disk["store"] and not s.disk["noted"] and not s.seed())
                if s.keeps("note seed"): (s.disk if s.keeps("seed on disk") else s.mem)["seed"] = out["rho"]
                s.unlink()
            R = s.S.K
            b.update(at=8, out=out, v=[R.add(b["one"]["pts"]["m"], R.comb(R.alpha(4, "list", g), out["equal"]))])
            return dict(pts=b["v"], macs=s.macs(b, "list", b["L"], b["v"]))
        return g

    @step("rid", "pts", "total")
    def generated(s, rid, pts, total):
        b = s.batch(rid, 8)
        s.listed(b, "list", b["L"], [(2, b["f"] + b["k"] - 1)], b["v"], pts, total, ("form_point", "form_macs"))
        s.first(b["out"]["rho"], b["out"]["t"])
        return s.write(H("keyname", b["g"]), pts=b["out"]["pts"], rho=b["out"]["rho"], t=b["out"]["t"], L=b["L"], runs=chosen(b), origin="made")

    def layer(s, keys, kid): return {l: (r, s.net.F(x, "layer", r, kid, pair(s.num, l))) for l, (r, x) in keys.items()}

    @step("rid", "say?")
    def commit(s, rid, say={}):
        b = s.batch(rid, 7)
        S, L, keys, out = s.S, b["L"], s.layer(b["keys"], b["kid"]), {}
        for i in range(b["req"]["count"]):
            a, noise = s.mem["items"][b["g"], i], s.fresh()
            for part in range(S.parts):
                who = panel(L, b["T"], i, part) if s.on("panels") else say.get("panel") or panel(L, b["T"], i, part)
                if s.num in who:
                    v = S.commit(part, S.rings[0].w(who, slots(b["k"]))[i][who.index(s.num)], a["x"], S.bar(who, s.num, a["mu"], a["kz"]), noise, len(who) - b["f"])
                    out[i, part] = S.digits(part, S.rings[2].add(v, s.pads(S.rings[2], len(v), keys, who, "commit", b["kid"], b["g"], i, part)))
            a.update(x=None, mark="committed")
        del s.mem["batch"][rid]
        return out

    @step("item", "w")
    def take_w(s, item, w):
        a = s.mem["items"].get(item)
        must(a and a["mark"] == "committed" and s.S.formed(w))
        a.update(mark="free", w=w)
        return True


def chosen(b): return [r for r in b["req"]["runs"] if r in {x for x, _ in b["keys"].values()}]
def panel(L, T, i, part): return sorted(L[(7 * part + 3 * i + x) % len(L)] for x in range(T))


def mix(R, words, rows, n):
    """The rows of [I | V] on the words of all dealers."""
    out = [R.total([words[i]] + [R.scale(R.cauchy(i, J), words[J]) for J in range(rows, len(words))]) for i in range(rows)]
    return np.concatenate(out)[:n]


class Signing(Preparer):
    # Table C
    @step("kid", "msg")
    def approve(s, kid, msg):
        s.need(report_domain=msg[:1] != b"R")
        s.mem["approvals"][kid, msg] = True
        return True

    @step("kid", "S", "msg", "coin", "pos", "runs", "turns")
    def list(s, kid, S, msg, coin, pos, runs, turns):
        p, items, st, x = s.p, s.mem["items"], s.disk["store"].get(kid), s.disk["turns"].get(turns)
        names = [coin] + [y for z in pos for y in z]
        must(not s.gone and st and x and s.holders(S) and rising(S) and len(S) == p["T"] and 1 <= len(pos) <= p["chain"] and len(set(names)) == len(names) and all(y in items for y in names))
        must([items[y]["kind"] for y in names] == ["coin"] + ["attempt", "kit"] * len(pos) and (p["chain"] > 1 or coin == (pos[0][0][0], "coin", pos[0][0][1])))
        kz = [items[a]["kz"] == len(x["pts"]) for a, _ in pos]
        s.need(approval=(kid, msg) in s.mem["approvals"], free=all(items[y]["mark"] == "free" for y in names), item_kid=all(items[y]["kid"] == kid for y in names),
               turns_kid=x["kid"] == kid, turns_kz=kz[0], kz_at_each=all(kz[1:]))
        keys = s.layer(s.choose(runs, S, kid), kid)
        s.mem["approvals"].pop((kid, msg), None)
        for y in names:
            items[y]["mark"] = "listed"
        mu, K = s.S.mu(st["t"], msg), s.S.K
        d = H("list", kid, S, mu, coin, [(a, s.net.raw(items[a]["w"]), k) for a, k in pos], runs if s.on("runs in d1") else 0, turns if s.on("turns in d1") else 0)
        l = s.mem["lists"][coin] = dict(kid=kid, S=S, pos=pos, mu=mu, d=d, keys=keys, turns=x["pts"], at=1, done=0, sent={}, L=K.w(S, [-1])[0][S.index(s.num)])
        return K.add(K.scale(l["L"], items[coin]["coin"]), s.pads(K, K.deg, keys, S, "coin", kid, d))

    def open(s, name, *at):
        l = s.mem["lists"].get(name)
        must(l, "order")
        if l["at"] not in at:
            s.shut(name)
            raise Refused("order")
        l["was"], l["at"] = l["at"], None
        return l

    def shut(s, name, free=()):
        l = s.mem["lists"].pop(name)
        for y in [name] + [y for z in l["pos"] for y in z]:
            s.mem["items"][y]["mark"] = "free" if y in free else "spent"

    def terms(s, l, use, i, value):
        """For each owner a blind times the value, the own key in the own term, and a pad."""
        K, blinds = s.S.K, s.mem["items"][l["pos"][i][0]]["blinds"]
        key = K.draw(s.disk["store"][l["kid"]]["own"], K.deg, "key", use, l["kid"], l["d"], i, s.num)
        out = [K.add(K.scale(l["L"], K.mul(blinds[r], value)), s.pads(K, K.deg, l["keys"], l["S"], use, l["kid"], l["d"], i, o)) for r, o in enumerate(l["S"])]
        return [K.add(x, key) if o == s.num else x for x, o in zip(out, l["S"])], key

    @step("name", "coin")
    def number(s, name, coin):
        l, S, items = s.open(name, 1), s.S, s.mem["items"]
        st = s.disk["store"][l["kid"]]
        must(S.K.ok(coin, S.K.deg))
        l["picks"] = [S.pick(st["t"], l["mu"], items[a]["w"], H("shift", s.net.raw(coin), l["d"], i)) for i, (a, _) in enumerate(l["pos"])]
        must(all(l["picks"]), "none")
        l["d"] = H("number", l["d"], s.net.raw(coin), [x.ct for x in l["picks"]])
        l["pts"] = [S.number(x, items[a]["u"], st["pts"][1], items[k]) for x, (a, k) in zip(l["picks"], l["pos"])]
        out, l["xi"] = s.terms(l, "wrap", 0, S.K.sub(items[name]["coin"], coin) if s.on("coin blind") else S.K.zero(S.K.deg))
        key, l["ch"], l["at"] = s.net.seal(l["xi"], "wrap", l["d"], s.num), s.net.seal(l["xi"], "chain", l["d"], s.num), 2
        return dict(terms=out, wrap=[S.rings[1].add(x, S.rings[1].draw(key, 1, i)) for i, x in enumerate(l["pts"])])

    @step("name", "xi", "P", "count")
    def release(s, name, xi, P, count):
        l, R, f = s.open(name, 2), s.S.rings[1], s.p["f"]
        must(len(P) == len(l["pos"]) and all(R.ok(y, 1) for x in P for y in x) and s.S.K.ok(xi, s.S.K.deg))
        meets = [R.same(R.line(dict(zip([-1] + l["S"], x)), [s.num])[s.num], y) for x, y in zip(P, l["pts"])]
        s.need(P_count=all(len(x) == f + 1 for x in P), showing=s.S.K.same(xi, l["xi"]), own_point=meets[0], each_position=all(meets[1:]))
        l["cells"] = [s.S.cell(x[0]) for x in P]
        l["d"] = H("release", l["d"], s.net.raw(P if s.on("P in d3") else [x[0] for x in P]))
        return s.bodies(name, l, count)

    @step("name", "count")
    def next(s, name, count): return s.bodies(name, s.open(name, 3), count)

    def bodies(s, name, l, count):
        S, K, out, chain = s.S, s.S.K, [], s.p["chain"] > 1
        must(1 <= count <= len(l["pos"]) - l["done"])
        l["d"] = H("more", l["d"], count)
        for i in range(l["done"], l["done"] + count):
            a, kit = (s.mem["items"][y] for y in l["pos"][i])
            b = S.bit(kit, l["cells"][i])
            lock, l["sent"][i] = s.terms(l, "lock", i, K.sub(S.one(), b))
            z = S.response(l["picks"][i].c, a["mu"], l["turns"])
            z = S.rings[2].add(z, S.rings[2].draw(s.net.seal(l["sent"][i], "lock", l["d"], i, s.num), len(z)))
            more, key = s.terms(l, "next", i, b) if chain else ([], None)
            body = dict(lock=lock, next=more, z=z)
            if chain:
                body = cover(S, body, s.net.F(l["ch"], "body", l["d"], i), 1)
                last = s.net.seal(key, "next", l["d"], i, s.num)
                s.net.rule((l["ch"], last), H(l["ch"], last))
                l["ch"] = H(l["ch"], last)
            out.append(body)
        l.update(done=l["done"] + count, at=3)
        if not chain: s.shut(name)
        return out

    @step("name", "i", "key")
    def show(s, name, i, key):
        l = s.open(name, 1, 2, 3, None)
        s.shut(name, [a for a, _ in l["pos"][i + 1:]] if i in l["sent"] and s.S.K.same(l["sent"][i], key) else ())
        return True

    @step("names")
    def spend(s, names):
        for y in [y for y, l in s.mem["lists"].items() if set(names) & {y, *(z for x in l["pos"] for z in x)}]:
            s.shut(y)
        for y in set(names) & s.mem["items"].keys():
            s.mem["items"][y]["mark"] = "spent"
        return True


def cover(S, body, key, sign):
    K, R = S.K, S.rings[2]
    move = lambda R, x, *at: (R.add if sign > 0 else R.sub)(x, R.draw(key, len(x), *at))
    return dict(lock=[move(K, x, "lock", i) for i, x in enumerate(body["lock"])], next=[move(K, x, "next", i) for i, x in enumerate(body["next"])], z=move(R, body["z"], "z"))


class Holder(Signing):
    def each(s, op, *xs): return [getattr(R, op)(*y) for R, *y in zip(s.S.rings, *xs)]
    def sized(s, x, size): return len(x) == 3 and all(R.ok(y, n) for R, y, n in zip(s.S.rings, x, size))
    def weigh(s, g, x): return [R.comb(R.alpha(len(y), "weigh", g, i), y) for i, (R, y) in enumerate(zip(s.S.rings, x))]

    def masks(s, b, more=0):
        b["src"] += [("m%d" % i, i, n + more * R.deg, b["f"], False) for i, (R, n) in enumerate(zip(s.S.rings, s.S.size))]
        b["test"] += [(i, b["f"]) for i in range(3)]

    # Table D
    def ask_repair(s, b, req, say):
        O, R, kid = req["O"], req["R"], b["kid"]
        b["f"] = b["f"] if s.keeps("own profile") else req["profile"]["f"]
        must(b["k"] == 1 and b["L"] == sorted(set(O) | set(R)) and rising(R))
        s.need(own_profile=req["profile"] == s.p, givers=len(O) >= 2 * b["f"] + 1, givers_once=rising(O), disjoint=not set(O) & set(R))
        if s.num in R:
            b["serves"] = req["use"]
        else:
            st = s.held(b)
            s.need(repair_key=(st["rho"], st["t"]) == (req["rho"], req["t"]))
            b["s"] = st["pts"]
        s.masks(b)

    def after(s, rid, rule, at="passed"):
        """A step behind the batch. It follows the own pass, and comes once."""
        b = s.mem["batch"].get(rid)
        must(b and b["at"] not in (1, None), "order")      # after Deal, and not after a refusal
        was, b["at"] = b["at"], None
        s.need(**{rule: was == at})
        return b

    @step("rid")
    def give(s, rid):
        b = s.after(rid, "giver_pass")
        must("s" in b)
        b.update(at="gave", V=s.each("sub", b["s"], s.wires(b)))
        return b["V"]

    def weights(s, b, hashes):
        must(len(hashes) == len(b["req"]["R"]))
        b["g"] = H("repair", b["g"], hashes if s.on("late weights") else 0)

    @step("rid", "hashes")
    def vouch(s, rid, hashes):
        b = s.batch(rid, "gave")
        s.weights(b, hashes)
        W = s.weigh(b["g"], b["V"])
        del s.mem["batch"][rid]
        return dict(pts=W, macs=s.macs(b, "W", b["req"]["R"], W))

    @step("rid", "V", "hashes")
    def given(s, rid, V, hashes):
        b = s.mem["batch"].get(rid)
        if b and b["at"] == "given" and not s.keeps("V once"):
            b.update(at="passed", g=b["g0"])
        b = s.after(rid, "taker_pass")
        must("s" not in b and s.sized(V, s.S.size) and len(hashes) == len(b["req"]["R"]))
        s.need(own_hash=lambda: hashes[b["req"]["R"].index(s.num)] == H("taken", b["g"], s.net.raw(V)))
        b["g0"] = b["g"]
        s.weights(b, hashes)
        b.update(at="given", V=V)
        return True

    @step("rid", "pts", "total")
    def tested(s, rid, pts, total):
        b = s.batch(rid, "given")
        req = b["req"]
        s.listed(b, "W", req["O"], b["test"], s.weigh(b["g"], b["V"]), pts, total, ("W_test", "giver_macs"))
        del s.mem["batch"][rid]
        s.need(not_stored=b["kid"] not in s.disk["store"])
        return s.write(b["kid"], pts=s.each("add", b["V"], s.wires(b)), rho=req["rho"], t=req["t"], L=None, runs=chosen(b))

    # Moves between places
    @step("kid", "dsc", "new")
    def move_out(s, kid, dsc, new):
        """The approval at an old place. new is the description whose hash the approval holds."""
        must(not s.gone and kid in s.disk["store"])
        s.need(source=dsc == s.disk["dsc"], order_rises=new["order"] > s.order, same_profile=new["profile"] == s.p, same_key=all(new[x] == s.disk["store"][kid][x] for x in ("rho", "t")))
        pi = H("move", kid, dsc, H("dsc", new))
        s.disk["approved"][pi] = dict(kid=kid, new=H("dsc", new))
        return pi

    @step("kid", "dsc")
    def move_in(s, kid, dsc):
        must(not s.gone)
        pi = H("move", kid, dsc, s.disk["dsc"])
        s.disk["approved"][pi] = dict(kid=None, new=s.disk["dsc"])
        return pi

    def twin(s, pi, old):
        """The other place of a bridge."""
        both = [x for x in s.machine.live() if x.num == s.num and pi in x.disk["approved"]]
        a, z = (next((x for x in both if bool(x.disk["approved"][pi]["kid"]) == side), None) for side in (True, False))
        must(a and z and z.disk["dsc"] == a.disk["approved"][pi]["new"], "no bridge")
        s.need(birth=H(a.ek) in z.disk["born"])
        return z if old else a

    def ask_new(s, b, req, say):
        O, pi = req["O"], b["kid"]
        must(b["k"] == 1 and set(O) <= set(b["L"]) and not s.disk["approved"][pi]["kid"])
        s.need(bridges=len(O) >= 2 * b["f"] + 1, bridges_once=rising(O))
        if s.num in O: s.twin(pi, False)
        b["serves"] = req["use"]
        s.masks(b, 2)
        s.mem["in"][H(req)] = b

    def ask_old(s, b, req, say):
        """The new place has joined. Both places hold the memory of the move."""
        z = s.twin(b["kid"], True)
        new = z.mem["in"].get(H({**req, "kind": "new"}))
        b["serves"] = b["kid"] = s.disk["approved"][b["kid"]]["kid"]
        must(new and "old" not in new, "order")
        s.need(bridges=len(b["L"]) >= 2 * b["f"] + 1)
        b.update(s=s.held(b)["pts"], other=new["keys"], test=[(i, b["f"]) for i in range(3)])
        b["src"], new["old"] = [], b
        s.mem["out"][H(req)] = new

    def cut(s, b):
        x, n = s.wires(b), s.S.size
        return ([y[a:z] for y, a, z in zip(x, lo, hi)] for lo, hi in (([0] * 3, n), (n, [a + R.deg for a, R in zip(n, s.S.rings)]), ([a + R.deg for a, R in zip(n, s.S.rings)], [None] * 3)))

    def double(s, b, what, x):
        """Weighted terms under pads from the old and the new pair keys. With no ring in the label the two parts modulo powers of 2 share their pads. The residues keep pads of their own, since pads modulo q do not cancel against the others."""
        O, out = b["req"]["O"], []
        for i, (R, y) in enumerate(zip(s.S.rings, x)):
            y = R.scale(R.w(sorted(set(O)), [-1])[0][sorted(set(O)).index(s.num)], y)
            for keys, rule in ((b["old"]["keys"], "old pads"), (b["keys"], "new pads")):
                if s.on(rule): y = R.add(y, s.pads(R, len(y), keys, set(O), what, b["req"]["use"], b["g"], i if s.on("ring in a pad") else i // 2))
            out.append(y)
        return out

    @step("rid", "old?")
    def shift(s, rid, old=None):
        """The first step of a move. A place outside O is given the last digest of the old batch."""
        bridge = s.num in s.mem["batch"].get(rid, dict(req=dict(O=())))["req"]["O"]
        b = s.after(rid, "bridge_pass" if bridge else "new_pass")
        b["rho"], b["beta"], b["mu"] = s.cut(b)
        if bridge:
            must(b.get("old") and b["old"]["at"] not in (1, None))
            s.need(old_pass=b["old"]["at"] == "passed")
        b.update(at="F1", g=H("both", b["old"]["g"] if bridge else old, b["g"]))
        return s.double(b, "shift", s.each("sub", b["old"]["s"], b["rho"])) if bridge else True

    @step("rid", "delta")
    def shifted(s, rid, delta):
        b = s.mem["batch"].get(rid)
        if b and b["at"] == "F2" and not s.keeps("shift once"):
            b.update(at="F1", g=b["g0"])
        b = s.batch(rid, "F1")
        must(s.sized(delta, s.S.size))
        b.update(at="F2", delta=delta, g0=b["g"], g=H("shift", b["g"], s.net.raw(delta)))
        if "old" not in b: return True
        W = s.weigh(b["g"], s.each("sub", s.each("sub", b["old"]["s"], b["rho"]), delta))
        return s.double(b, "blind", s.each("sub", s.each("mul", b["beta"], W) if s.on("blind") else W, b["mu"]))

    @step("rid", "e")
    def blinded(s, rid, e):
        b = s.mem["batch"].get(rid)
        if b and b["at"] == "F3" and not s.keeps("e once"):
            b.update(at="F2", g=b["g1"])
        b = s.batch(rid, "F2")
        must(s.sized(e, [R.deg for R in s.S.rings]))
        b.update(at="F3", e=e, g1=b["g"], g=H("blind", b["g"], s.net.raw(e) if s.on("e in g2") else 0))
        return dict(pts=b["mu"], macs=s.macs(b, "last", b["L"], b["mu"]))

    @step("rid", "pts", "total")
    def last(s, rid, pts, total):
        if rid in s.mem["made"] and not s.keeps("store stays"): s.disk["store"].pop(s.mem["made"][rid], None)
        b = s.batch(rid, "F3")
        value = s.listed(b, "last", b["L"], b["test"], b["mu"], pts, total, ("last_point", "last_macs"))
        s.need(zero=lambda: all(R.same(R.add(x, y), R.zero(R.deg)) for R, x, y in zip(s.S.rings, value, b["e"])))
        d, kid = s.disk["desc"], H("keyname", "moved", b["kid"], b["g"])
        x = dict(pts=s.each("add", b["rho"], b["delta"]), rho=d["rho"], t=d["t"], L=b["L"], runs=chosen(b))
        s.mem["made"][rid] = kid
        if s.on("write first"): s.write(kid, **x)
        else: s.mem["later"][kid], _ = dict(x, own=s.fresh()), s.disk["admit"].update({(r, kid): True for r in x["runs"]})
        if s.keeps("erase run"):
            b.get("old", {}).clear(), b.clear()
        return kid

    def stored(s, kid): return s.disk["store"].get(kid) or s.mem["later"].get(kid)

    @step("kid")
    def echo(s, kid):
        st = s.stored(kid)
        must(st and st["L"])
        s.disk["echoed"] = True
        return {l: H(x, "stored", kid, s.num, l) for l, (_, x) in s.choose(st["runs"], st["L"], kid).items()}

    @step("kid", "total", "say?")
    def mark(s, kid, total, say={}):
        st = s.disk["store"].get(kid)
        must(st and st["L"] and s.disk["echoed"])
        L = st["L"] if s.keeps("mark L") else say.get("L", st["L"])
        s.need(mark_macs=lambda: total == xors([H(x, "stored", kid, l, s.num) for l, (_, x) in s.choose(st["runs"], L, kid).items()]))
        s.disk["marks"][kid] = True
        return True

    @step("kid")
    def report(s, kid):
        st = s.disk["store"].get(kid)
        must(st)
        s.need(marked=kid in s.disk["marks"], T_stored=len(st["L"] or ()) >= s.p["T"])
        msg = report(s.disk["dsc"], s.order, kid, st["rho"], st["t"])
        s.mem["approvals"][kid, msg] = True
        return msg
