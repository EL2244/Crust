"""Signers for tested_bits_inputs.py: two signers on single leaky ANDs.

Tags, pads, corrections, shifts, strings, digests, commitments, the coin, the dealing, the buckets and the adder are real, at small lengths.
The source of correlated transfers is ideal. It admits a test on bits of the holder's key in the check of a call, and affine tests on the choices, whose verdict enters the digest. It lets the cheater name its own bits and tags.
The index bits below the top place are public sums of the bits of a lasting key, so a known mask or carry gives an equation on this key. The top bit is fresh, and only the top bit of the sum opens.
"""
import copy
import functools
import hashlib
import operator
import random

from _inputs_kit import Net, Party, Refused, step

KAPPA, BITS, CALLS = 30, 12, 2**19  # bits of a key of tags, bits of the lasting key, hash calls of the cheater in one play
MARKS = dict(form="marks", ell=12, cap=1, N=20, B=1)
BUCKETS = dict(form="buckets", ell=20, cap=0, N=8, B=4)


def h(*a): return hashlib.sha256(repr(a).encode()).digest()
def num(x, bits): return int.from_bytes(x, "big") & (1 << bits) - 1
def par(x): return bin(x).count("1") & 1
def wire_mask(name, who, g): return num(h("wire", name, who, g), BITS) or 1
def X(*ts): return tuple(functools.reduce(operator.xor, w) for w in zip((0, 0, 0), *ts))  # a shared bit is (own share, own tag, key on the other share)
def pad(name, i, k, ell): return num(h("pad", name, i, k), 1 + ell)
def pack(S, ell): return sum(s << ell * i for i, s in enumerate(S))
def digest(name, packed, taint): return hashlib.sha256(b"digest" + name + taint.to_bytes(8, "big") + packed.to_bytes(128, "big")).digest()
def com(name, use, owner, salt, value): return h("com", name, use, owner, salt, value)
def bits(xs, n): return isinstance(xs, list) and len(xs) == n and all(x in (0, 1) for x in xs)


def dealing(coin, n, fixed=0):
    order = list(range(n - fixed))
    random.Random(coin).shuffle(order)
    return order + list(range(n - fixed, n))


class World(Net):
    """The ideal source, and the count of the cheater's hash calls."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.r, n.asked, n.dealt, n.forms2, n.calls, n.names = random.Random(seed), {}, {}, {}, 0, None

    def ask(n, name, who, key, count, x, sides): n.asked.setdefault(name, {})[who] = (key, count, x, sides)

    def take(n, name, who):
        a = n.asked.get(name, {})
        if len(a) != 2 or len({v[1] for v in a.values()}) != 1:
            return None
        if name not in n.dealt:
            out = {j: dict(K={}, M={}) for j in a}
            for j, o in zip(a, reversed(list(a))):
                for kind in "xyrt":
                    v = [a[j][2].get(i, n.r.getrandbits(1)) if kind == "x" else n.r.getrandbits(1) for i in range(a[j][1] if kind != "t" else 1)]
                    K = [n.r.getrandbits(KAPPA) for _ in v]
                    if kind == "x" and j == n.names:  # the cheater names its outputs
                        v, K = [0] * len(v), [77] * len(v)
                    out[j][kind], out[o]["K"][kind], out[j]["M"][kind] = v, K, [k ^ b * a[o][0] for k, b in zip(K, v)]
            n.dealt[name] = out
        return copy.deepcopy(n.dealt[name][who])

    def test(n, name, who, side, items, value):
        """The cheater names a sum of choices of an honest signer. It counts only on a side by which this signer chooses."""
        n.met.add("narrow source")
        if side in n.asked[name][who][3] or "narrow source" in n.drop:
            n.forms2.setdefault((name, who), []).append((side, items, value))
            return True

    def taint(n, name, who):
        own = n.dealt[name][who]
        return sum((sum(own[s][i] for i in items) + v & 1) << k for k, (s, items, v) in enumerate(n.forms2.get((name, who), [])))

    def call(n, times=1):
        n.calls += times
        return n.calls <= CALLS


class Signer(Party):
    def __init__(s, net, name, prof, names, corrupt=False):
        super().__init__(net, name, corrupt)
        s.disk = dict(pk=b"pk", kid=0, prof=dict(prof), key=net.r.getrandbits(BITS), marks={}, names=set(names))
        s.mem, s.hi, s.cut, s.lie, s.left, s.last = {}, {}, False, {}, {}, {}

    def both(s, rule):
        """A rule that both signers must read alike. The cheater knows the code of its partner."""
        return rule not in s.net.drop if s.corrupt else s.keeps(rule)

    def restart(s):
        """A reset. The disk stays."""
        s.mem, s.hi, s.left, s.last = {} if s.keeps("nothing stored") else copy.deepcopy(s.disk.get("mem", {})), {}, {}, {}
        if not s.keeps("marks stay"):
            s.disk["marks"] = {}

    def reshare(s, names=None):
        """A new record of the same key. The operator keeps the names."""
        s.disk["kid"] += 1
        if names and not s.keeps("one name"):
            s.disk["names"] = set(names)
        for sid in list(s.mem):
            s.close(sid)

    def open(s, bt): return bt["marks"] and bt["stage"] in ("committed", "shown")

    def close(s, sid):
        """The end of a session. Open checks run to their end."""
        ses = s.mem[sid]
        ses.update(dead=True, batches={b: bt for b, bt in ses["batches"].items() if s.open(bt) and s.keeps("open checks end")})
        if not ses["batches"]:
            del s.mem[sid]

    def file(s, ses): return s.disk["marks"].setdefault((s.disk["pk"], ses["peer"]) + (() if s.keeps("filed") else (s.disk["kid"],)), {})

    def add(s, ses, bt, check, state="open"):
        f, name = s.file(ses), (bt["name"], check)
        if sum(1 for v in f.values() if s.keeps("room") or v == "failed") >= bt["cap"] and state == "open":
            raise Refused("room")
        f[name] = state

    def clear(s, ses, bt, check):
        f = s.file(ses)
        f.pop((bt["name"], check), None)
        if not s.keeps("clear by name"):
            f.clear()

    def fail(s, ses, bt, check, test, write):
        """The verdict shows. A reset may come before the next write."""
        if s.cut:
            s.restart()
            raise Refused(test)
        if write:
            s.add(ses, bt, check, "failed")
        if check in ("piece", "d", "wire"):
            s.close(next(k for k, v in s.mem.items() if v is ses))
        elif s.keeps("failure ends"):
            for sid in [k for k, v in s.mem.items() if v is ses or bt["marks"] and s.keeps("other sessions end") and v["peer"] == ses["peer"]]:
                del s.mem[sid]
        raise Refused(test)

    def under(s, ses, bt, check, rule, test, ok, late=True):
        """A check under a mark. With the rule dropped the mark is written once the failure is seen, or never."""
        if s.corrupt:
            return
        early = bt["marks"] and s.keeps(rule)
        if early:
            s.add(ses, bt, check)
        elif bt["marks"] and late and len(s.file(ses)) >= bt["cap"]:
            raise Refused("room")
        if not s.keeps("nothing stored"):
            s.disk["mem"] = copy.deepcopy(s.mem)
        if test in ("call",) or s.keeps(test):
            if not ok():
                s.fail(ses, bt, check, test, bt["marks"] and (early or late))
        if early:
            s.clear(ses, bt, check)

    def at(s, sid, b, *stages):
        ses = s.mem.get(sid)
        bt = ses and ses["batches"].get(b)
        if not bt or bt["stage"] not in stages:
            raise Refused("order")
        return ses, bt

    @step("peer")
    def hello(s, peer):
        s.hi[peer] = s.fresh(16)
        return dict(fresh=s.hi[peer])

    @step("peer", "fresh", "role?")
    def start(s, peer, fresh, role=None):
        if peer not in s.hi or peer not in s.disk["names"] and not s.corrupt:
            raise Refused("order")
        sid = h("sid", s.disk["pk"], s.disk["kid"], sorted([(s.name, s.hi.pop(peer)), (peer, fresh)]))
        first = s.name < peer if s.keeps("role") or role is None else role == s.name
        s.mem[sid] = dict(peer=peer, first=first, batches={}, used=set(), key=s.net.r.getrandbits(KAPPA), piece=s.fresh(16))
        return dict(sid=sid)

    @step("sid", "b", "request?", "form?", "ell?", "cap?", "N?", "B?", "own?", "sides?")
    def join(s, sid, b, request=0, own=False, sides="x", **told):
        ses = s.mem.get(sid)
        if not ses or ses.get("dead") or b in ses["used"]:
            raise Refused("order")
        ses["used"].add(b)
        p = {k: told[k] if not s.both(k) and k in told else v for k, v in s.disk["prof"].items()}
        name, buckets = h("batch", sid, b, request), p["B"] > 1 or s.disk["prof"]["form"] == "buckets"
        call = h("call", name) if s.both("call named") else h("call", sid, b)  # the source serves two ends under one name only
        n = p["N"] * p["B"] + (p["B"] - 1 if s.both("unread count") else 0)
        key = s.net.r.getrandbits(KAPPA) if s.keeps("fresh key") or s.corrupt else ses["key"] if s.keeps("key not stored") else s.disk.setdefault("D", ses["key"])
        x = {} if s.keeps("fresh items") or not own or s.corrupt else dict(enumerate(s.last.get(ses["peer"], [])))  # own: the index bits of the batch before
        x.update({} if s.keeps("fresh items") else dict(enumerate(s.left.pop(ses["peer"], []))))
        s.net.ask(call, s.name, key, n, x, "x" if s.keeps("chooses by x") else sides)
        bt = ses["batches"][b] = dict(p, name=name, call=call, n=n, D=key, marks=p["form"] == "marks", buckets=buckets, stage="joined", salt=s.fresh(16), psalt=s.fresh(16),
                                      piece=s.fresh(16) if s.keeps("fresh piece") or s.corrupt else ses["piece"])
        out = dict(name=name, proof=s.lie.get("proof", (0, 0)), com=com(name, "piece", s.name, bt["psalt"], bt["piece"]))
        return out if s.keeps("piece after the pass") or s.corrupt else dict(out, piece=bt["piece"])

    @step("sid", "b", "name", "proof", "com")
    def call(s, sid, b, name, proof, com):
        ses, bt = s.at(sid, b, "joined")
        s.need(one_batch=name == bt["name"])
        it = s.net.take(bt["call"], s.name)
        if it is None:
            raise Refused("order")
        s.under(ses, bt, "call", "mark at the call", "call", lambda: bt["D"] & proof[0] == proof[1], late=False)
        low, D, ell = (1 << bt["ell"]) - 1, bt["D"], bt["ell"]
        bt.update(it, pcom=com, stage="called")
        bt["phi"] = [(y * D ^ k ^ m) & low for y, k, m in zip(it["y"], it["K"]["y"], it["M"]["y"])]
        tw = lambda i: (s.name, i if s.both("pads name the item") else 0)
        bt["p0"] = [pad(bt["name"], tw(i), k, ell) for i, k in enumerate(it["K"]["x"])]
        err = s.lie.get("err", {})
        return dict(corr=[p ^ pad(bt["name"], tw(i), k ^ D, ell) ^ (f << 1 | y) ^ err.get(i, 0) << 1 for i, (p, k, f, y) in enumerate(zip(bt["p0"], it["K"]["x"], bt["phi"], it["y"]))])

    @step("sid", "b", "corr")
    def shift(s, sid, b, corr):
        ses, bt = s.at(sid, b, "called")
        if len(corr) != bt["n"] or any(c >> 1 + bt["ell"] for c in corr):
            raise Refused("form")
        got = [pad(bt["name"], (ses["peer"], i if s.both("pads name the item") else 0), m, bt["ell"]) ^ x * c for i, (m, x, c) in enumerate(zip(bt["M"]["x"], bt["x"], corr))]
        flip = s.lie.get("flip", {})
        bt["z"] = [x & y ^ (p ^ g) & 1 ^ (i in flip) for i, (x, y, p, g) in enumerate(zip(bt["x"], bt["y"], bt["p0"], got))]
        bt.update(cross=[(p ^ g) >> 1 for p, g in zip(bt["p0"], got)], corr=corr, stage="shifted")
        out = dict(shifts=[z ^ r for z, r in zip(bt["z"], bt["r"])])
        return out if s.keeps("inputs after the pass") or s.corrupt else dict(out, u=[a ^ x for a, x in zip(s.index(bt, bt["N"]), bt["x"])])

    def strings(s, bt, shifts):
        if not bits(shifts, bt["n"]):
            raise Refused("form")
        low, D = (1 << bt["ell"]) - 1, bt["D"]
        bt["K"]["z"], bt["M"]["z"] = [k ^ e * D for k, e in zip(bt["K"]["r"], shifts)], bt["M"]["r"]
        S = [(x * f ^ z * D ^ k ^ m ^ c) & low for x, f, z, k, m, c in zip(bt["x"], bt["phi"], bt["z"], bt["K"]["z"], bt["M"]["z"], bt["cross"])]
        for i, e in s.lie.get("err", {}).items():
            S[i] ^= e * s.lie["guess"][i]
        for i, g in s.lie.get("flip", {}).items():
            S[i] ^= (D ^ g) & low
        bt["S"], bt["dg"] = S, digest(bt["name"], pack(S, bt["ell"]), 0 if s.corrupt else s.net.taint(bt["call"], s.name))

    @step("sid", "b", "shifts")
    def commit(s, sid, b, shifts):
        ses, bt = s.at(sid, b, "shifted")
        if not ses["first"]:
            raise Refused("order")
        s.strings(bt, shifts)
        bt["stage"] = "committed"
        out = dict(com=com(bt["name"], "digest", s.name, bt["salt"], bt["dg"]))
        return out if s.keeps("salt after the pass") or s.corrupt else dict(out, salt=bt["salt"])

    @step("sid", "b", "shifts", "com")
    def show(s, sid, b, shifts, com):
        ses, bt = s.at(sid, b, "shifted")
        if ses["first"]:
            raise Refused("order")
        s.need(commitment_first=isinstance(com, bytes) and len(com) == 32)
        s.strings(bt, shifts)
        if bt["marks"] and not s.corrupt:
            if s.keeps("mark at show"):
                s.add(ses, bt, "items")
            elif len(s.file(ses)) >= bt["cap"]:
                raise Refused("room")
        bt.update(dcom=com, stage="shown")
        return dict(digest=bt["dg"])

    def tags(s, bt, xs): return [x & (1 << (KAPPA if s.both("whole tags") else bt["ell"])) - 1 for x in xs]
    def tagged(s, bt, k, i): return bt[k][i], bt["M"][k][i], bt["K"][k][i]

    def passed(s, bt, sid=None):
        if sid and s.mem[sid].get("dead"):
            bt["stage"] = "dropped"
            s.close(sid)
            return {}
        bt["stage"] = "checked" if bt["buckets"] else "ready"
        bt["kept"] = bt.get("kept", list(range(bt["n"])))
        if not bt["buckets"]:
            bt["final"] = [tuple(s.tagged(bt, k, i) for k in "xyz") for i in range(bt["n"])]
        return dict(piece=bt["piece"], psalt=bt["psalt"]) if bt["buckets"] else {}

    @step("sid", "b", "digest")
    def test_first(s, sid, b, digest):
        ses, bt = s.at(sid, b, "committed")
        if isinstance(digest, list) and not s.keeps("one verdict"):
            bt["kept"] = [i for i, (d, x) in enumerate(zip(digest, bt["S"])) if d == h("item", bt["name"], i, x)]
            return dict(s.passed(bt), salt=bt["salt"], kept=bt["kept"])
        if not isinstance(digest, bytes):
            raise Refused("one verdict")
        s.under(ses, bt, "items", "mark at test", "digest", lambda: digest == bt["dg"])
        return dict(s.passed(bt, sid), salt=bt["salt"])

    @step("sid", "b", "salt", "com?")
    def test_second(s, sid, b, salt, **late):
        ses, bt = s.at(sid, b, "shown")
        if s.keeps("opening") and (bt["dcom"] or late.get("com")) != com(bt["name"], "digest", ses["peer"], salt, bt["dg"]):
            s.fail(ses, bt, "items", "opening", bt["marks"])
        if bt["marks"] and not s.corrupt:
            s.clear(ses, bt, "items")
        return s.passed(bt, sid)

    @step("sid", "b", "com")
    def toss_again(s, sid, b, com):
        ses, bt = s.at(sid, b, "checked")
        s.need(one_toss=False)
        bt.update(piece=s.fresh(16), pcom=com)
        return dict(piece=bt["piece"])

    def order(s, ses, bt, piece):
        coin = h("coin", bt["name"], *((bt["piece"], piece) if ses["first"] else (piece, bt["piece"])))
        kept = bt["kept"]
        return [kept[i] for i in dealing(coin, len(kept), 0 if s.both("unread by the coin") else bt["B"] - 1)]

    @step("sid", "b", "piece", "psalt", "order?")
    def deal(s, sid, b, piece, psalt, order=None):
        ses, bt = s.at(sid, b, "checked")
        if s.keeps("piece opens") and bt["pcom"] != com(bt["name"], "piece", ses["peer"], psalt, piece):
            s.fail(ses, bt, "piece", "piece opens", False)
        o, B = s.order(ses, bt, piece) if s.both("dealing") or order is None else order, bt["B"]
        N = min(bt["N"], len(o) // B)
        bt.update(bk=[o[g * B:g * B + B] for g in range(N)], stage="dealt")
        unread = [bt["x"][i] for i in o[N * B:]]
        if not s.keeps("unread end") and not s.corrupt:
            s.left[ses["peer"]] = unread
        pairs, lie = [(k[0], i) for k in bt["bk"] for i in k[1:]], s.lie.get("d", ())
        bt["d"] = [bt["y"][a] ^ bt["y"][i] ^ (t in lie) for t, (a, i) in enumerate(pairs)]
        out = dict(d=bt["d"], tag=h("d", bt["name"], s.name, s.tags(bt, [bt["M"]["y"][a] ^ bt["M"]["y"][i] for a, i in pairs])))
        return out if s.keeps("unread never open") or s.corrupt else dict(out, x=unread)

    @step("sid", "b", "d", "tag")
    def merge(s, sid, b, d, tag):
        ses, bt = s.at(sid, b, "dealt")
        pairs = [(k[0], i) for k in bt["bk"] for i in k[1:]]
        if not bits(d, len(pairs)):
            raise Refused("form")
        if s.keeps("tags on d") and tag != h("d", bt["name"], ses["peer"], s.tags(bt, [bt["K"]["y"][a] ^ bt["K"]["y"][i] ^ e * bt["D"] for e, (a, i) in zip(d, pairs)])):
            s.fail(ses, bt, "d", "tags on d", False)
        dd = dict(zip(pairs, (a ^ e for a, e in zip(bt["d"], d))))
        t = lambda k, i: s.tagged(bt, k, i)
        bt["final"] = [(X(*[t("x", i) for i in k]), t("y", k[0]), X(*[t("z", i) for i in k], *[t("x", i) for i in k[1:] if dd[k[0], i]])) for k in bt["bk"]]
        bt["stage"] = "ready"
        return {}

    def index(s, bt, n):
        bt["idx"] = s.lie.get("index") or bt.get("idx") or [par(wire_mask(bt["name"], s.name, g) & s.disk["key"]) for g in range(n)] + [s.net.r.getrandbits(1)]
        return bt["idx"]

    @step("sid", "b", "places?")
    def enter(s, sid, b, places=None):
        ses, bt = s.at(sid, b, "ready", *(() if s.keeps("serves once") else ("entered", "layers", "passed")))  # no second run on the masks of a batch
        use = bt["use"] = bt["final"] if s.keeps("one gate") or places is None else [bt["final"][g] for g in places]
        bt["side"] = (0, 0) if s.both("form of the carry") else (0, 1)  # x or y under the index of the first and of the second
        masks = [m[bt["side"][not ses["first"]]][0] for m in use] + bt["t"]
        bt.update(stage="entered", u=[a ^ m for a, m in zip(s.index(bt, len(use)), masks)])
        s.last[ses["peer"]] = bt["idx"]
        return dict(u=bt["u"])

    def opening(s, ses, bt):
        """The shares that open at this place, with a hash of their tags."""
        i, g = bt["place"], bt["carry"][-1]
        A, B = bt["A"][i], bt["Bw"][i]
        if i == len(bt["use"]):
            o = [X(A, B, g)]
        elif bt["side"] == (0, 0):
            o = [X(A, g, bt["use"][i][1])]
        else:  # the carry of the base: the masks under the index bits are spent
            (x, y, _), mine = bt["use"][i], ses["first"]
            o = [X(g, (0, 0, x[2]) if mine else x[:2] + (0,)), X(g, y[:2] + (0,) if mine else (0, 0, y[2]))]
        bt["o"], bt["sent"] = o, [t[0] ^ (s.lie.get("wire") == i) for t in o]
        return dict(bits=bt["sent"], tag=h("wire", bt["name"], s.name, i, s.tags(bt, [t[1] ^ (s.lie.get("wire") == i) * s.lie.get("tag", 0) for t in o])))

    @step("sid", "b", "u")
    def begin(s, sid, b, u):
        ses, bt = s.at(sid, b, "entered")
        if not bits(u, len(bt["u"])):
            raise Refused("form")
        me, src = not ses["first"], lambda j: [m[bt["side"][j]] for m in bt["use"]] + [s.tagged(bt, "t", 0)]
        A, B = ([(a, m[1], 0) if j == me else (0, 0, m[2] ^ e * bt["D"]) for a, m, e in zip(bt["idx"], src(j), u)] for j in (0, 1))
        bt.update(A=A, Bw=B, e=(bt["u"], u) if ses["first"] else (u, bt["u"]), place=0, carry=[(0, 0, 0)], stage="layers")
        return s.opening(ses, bt)

    @step("sid", "b", "bits", "tag")
    def layer(s, sid, b, tag, **m):
        ses, bt = s.at(sid, b, "layers")
        i, got, D = bt["place"], m["bits"], bt["D"]
        if not bits(got, len(bt["o"])):
            raise Refused("form")
        if s.keeps("tags on openings") and tag != h("wire", bt["name"], ses["peer"], i, s.tags(bt, [t[2] ^ e * D for t, e in zip(bt["o"], got)])):
            s.fail(ses, bt, "wire", "tags on openings", False)
        pub = [a ^ c for a, c in zip(bt["sent"], got)]
        if i == len(bt["use"]):
            bt.update(out=pub[0], stage="passed")
            if bt["marks"] and not s.corrupt:
                s.clear(ses, bt, "batch")
            return {}
        (x, y, z), (ea, eb), plain = bt["use"][i], (bt["e"][0][i], bt["e"][1][i]), bt["side"] == (0, 0)
        U, V = (ea ^ eb, pub[0]) if plain else (ea ^ pub[0], eb ^ pub[1])
        w = X(z, *[y] * U, *[x] * V, (U & V, 0, 0) if ses["first"] else (0, 0, (U & V) * D))
        bt["carry"].append(X(w, bt["A"][i] if plain else bt["carry"][-1]))
        bt["place"] += 1
        return s.opening(ses, bt)

    @step("sid", "b", "peer?")
    def leave(s, sid, b, peer=False):  # peer: the word came on the link of the pair
        ses, bt = s.at(sid, b, "joined", "called", "shifted", "committed", "shown", "checked", "dealt", "ready", "entered", "layers")
        s.need(leave_waits=not s.open(bt) or peer and ses["first"])
        if bt["marks"] and not s.keeps("leave keeps the mark"):
            s.clear(ses, bt, "items")
        del ses["batches"][b]
        return {}

    @step("sid")
    def end(s, sid):
        if sid not in s.mem:
            raise Refused("order")
        s.close(sid)
        return {}
