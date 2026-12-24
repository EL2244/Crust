"""Places, machines and the view for renewal_inputs.py (proofs/glaze-renewal.md).

Values are linear forms with rational weights, kept modulo a large prime. A variable is uniform (points, covers, masks) or normal (copies, the noise of a part).
A release is the mean of many responses: weighted share less rest, under masks. left() is the variance that the key keeps given the view, in units of rho^2: the lesser over its two values, with the greater in most.
"""
from fractions import Fraction as Fr
from itertools import combinations
from math import comb, isqrt

import _inputs_kit as kit

kit.PRIME = PRIME = 2 ** 521 - 1
from _group_keys import Key
from _inputs_kit import H, Lin, Net, Party, Refused, flow, np, step, wire, xor

WIDE, FAILED, TOP = 2, b"failed", 2 ** 64 - 1  # an order takes 8 bytes
CODE = {"%d%dw%d" % (t, n, w): (t, n, 2, w) for t, n in ((3, 5), (4, 6), (2, 4)) for w in (1, 2, 3)}
KEY = {c: Key(t, n, h, 1) for c, (t, n, h, w) in CODE.items()}
WEIGHT = {c: k.weights(k.t) for c, k in KEY.items()}
mod = lambda x: Fr(x).numerator * pow(Fr(x).denominator, -1, PRIME) % PRIME
const = lambda *x: np.array([Lin(y) for y in x], object)
same = lambda a, b: all(x == y for x, y in zip(a, b, strict=True))


def ratio(v, top=isqrt(PRIME // 2)):
    a, b, c, d = PRIME, v, 0, 1
    while b > top:
        a, b, c, d = b, a % b, d, c - a // b * d
    return Fr(b, d)


def basis(xs, a, x):
    w = Fr(1)
    for b in xs:
        w *= 1 if a == b else Fr(x - b, a - b)
    return w


def through(points, x): return sum((y * mod(basis(points, a, x)) for a, y in points.items()), const(*[0] * len(next(iter(points.values())))))
def cost(c, r): k = KEY[c]; return float(sum(comb(k.m, z) * k.omega[z] / k.alpha[z] * Fr(comb(k.m, z), comb(k.n - r, z)) for z in k.alpha) / CODE[c][3])


class World(Net):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.normal, n.all, n.key, n.cut, n.crash = {}, [], None, (), False
        n.ledger = Machine(n, "operators")

    def has(n, rule):
        n.met.add(rule)
        return rule not in n.drop

    def joint(n, label, *a):
        out = H(label, *a)
        n.rule(tuple(a[-1]), out)
        return out

    def gauss(n, key, variance, *label):
        x = n.stream(key, WIDE, *label)
        n.normal.update({next(iter(f.c)): float(variance) for f in x})
        return x

    def left(n):
        known = n.close()
        hidden = sorted(v for (k, _, _), v in n.var.items() if k not in known)
        flat, bell = [v for v in hidden if v not in n.normal], [v for v in hidden if v in n.normal]
        row = lambda f, vs: [float(ratio(f.c[v])) * n.normal.get(v, 1) ** 0.5 if v in f.c else 0.0 for v in vs]
        forms = [f for f in dict.fromkeys(n.forms) if f.c.keys() & set(hidden)]
        U, G = (np.array([row(f, vs) for f in forms]).reshape(len(forms), len(vs)) for vs in (flat, bell))
        size = np.sqrt((U ** 2).sum(1) + (G ** 2).sum(1))[:, None]
        if len(forms) and len(flat):
            u, s, _ = np.linalg.svd(U / size)
            G = u[:, (s > 1e-9).sum():].T @ (G / size)
        _, s, vt = np.linalg.svd(G, full_matrices=False) if len(G) else (0, np.zeros(0), np.zeros((0, len(bell))))
        seen, out = vt[s > 1e-8], []
        for f in n.key:
            w = np.array(row(f, bell))
            out.append(float(((w - seen.T @ (seen @ w)) ** 2).sum()))
        n.most = max(out)
        return min(out)

    def release(n, msg=b"m"):
        """Each honest place answers for each set on each key that it has loaded."""
        for p in n.all:
            for kid in list(p.loaded) if not p.corrupt and p.live else ():
                p.machine.allow(p, kid, msg)
                [p.answer(kid=kid, S=S, msg=msg) for S in combinations(range(p.N), p.T) if p.i in S and p.keys(kid=kid, S=S)]
        return n.left()

    def alive(n):
        """Some T honest live places hold true points under one name, and can load it on what honest live places and their machines still show."""
        held, up = {}, [p for p in n.all if not p.corrupt and p.live and p.desc]
        for p in up:
            for kid, x in p.strings.items():
                files = [q.show(kid=kid) or {} for q in up] + [a for q in up for k, a in q.machine.news.values() if k == kid]
                files.append({q.i: q.again(kid=kid) for q in up if q.did == p.did})
                if p.desc["slot"] == 0 or any(p.whole(kid, a) for a in files):
                    held.setdefault((kid, p.T), {})[p.i + 1] = x["share"]
        return any(same(through({a: xs[a] for a in S}, 0), n.key) for (_, t), xs in held.items() for S in combinations(xs, t))

    def acked(n, did, order, kid, key, source, i): return ("stored", did, order, kid if n.has("name in an acknowledgement") else 0, key, source, i)
    def kept(n, *a): return ("kept" if n.has("label of kept") else "stored",) + n.acked(*a)[1:]
    def given(n, did, new, order, key, kid, i, digest):
        return ("give", did, new if n.has("target in the signature") else 0, order, key, kid if n.has("kid in the signature") else 0, i, digest)

    def link(n, kind, new, kid, i, j, ct, ss): return n.stream(ss, WIDE, kind, new, kid, i if n.has("dealer in the stream") else 0, j, ct)

    def follows_on(n, who, side, new, old):
        """The tests of a child against its parent, at a new place and at a dealer."""
        if not 0 <= new["order"] <= TOP:
            raise Refused("form")
        who.need(**{side + "_plan": new["plan"] == old["plan"], side + "_key": new["key"] == old["key"], side + "_slot": old["slot"] < new["slot"] < len(new["plan"]),
                    side + "_factor": lambda: CODE[new["class"]][3] >= new["plan"][min(new["slot"], len(new["plan"]) - 1)], side + "_order": new["order"] > old["order"],
                    side + "_keys": not set(new["ek"] + new["vk"]) & set(old["ek"] + old["vk"]), side + "_a": sum(CODE[old["class"]][:1]) + new["a"] <= CODE[old["class"]][1]})
        if new["parent"] != H(old):
            raise Refused("parent")


def derives(i, j, t, n): return (j - i) % n < t - 1


def ends(f):
    """A refusal in a round ends the run of an honest place."""
    def run(s, **msg):
        out = f(s, **msg)
        out is None and s.live and s.end()
        return out
    return run


class Machine(Party):
    def __init__(s, n, name):
        super().__init__(n, name)
        s.places, s.held, s.record, s.words, s.news, s.spare = [], {}, {}, set(), {}, []

    def allow(s, p, kid, msg):
        """An approval of a message, for a string that the place stores."""
        if kid in p.strings:
            s.words.add((s.slot(p, kid), msg)), s.after()

    def after(s): s.keeps("step 4 at an approval and a store") and s.sweep()
    def slot(s, p, kid): return (kid, p.i) if s.keeps("approval by kid") else p.desc["key"]
    def read(s): [p.reveal() for p in s.places], s.net.show(s.spare)
    def note(s, *descs): s.record.update({(x["key"], H(x)): x for x in descs if x})

    @step("desc", "source", "kid", "acks", "kept", "gives", "dealers?", "order?")
    def trigger(s, desc, source, kid, acks, kept, gives, dealers=None, order=None):
        n, key, did = s.net, desc["key"], H(desc)
        old = s.record.get((key, source)) if s.keeps("dealers on record") or dealers is None else dealers
        if old is None or H(old) != source:
            raise Refused("dealers on record")
        name = lambda j: kid
        s.need(signers_inside_the_parent=all(0 <= g["i"] < len(old["vk"]) for g in gives))
        good = {g["i"] for g in gives if n.valid(old["vk"][g["i"]], g["sig"], *n.given(source, did, desc["order"], key, g["kid"], g["i"], g["digest"]))}
        s.need(T_signatures=len(good) >= CODE[old["class"]][0],
               all_acknowledgements=all(n.valid(vk, acks.get(j), *n.acked(did, desc["order"], name(j), key, source, j)) for j, vk in enumerate(desc["vk"])),
               kept_in_the_trigger=sum(n.valid(vk, kept.get(j), *n.kept(did, desc["order"], name(j), key, source, j)) for j, vk in enumerate(desc["vk"])) > len(desc["vk"]) - CODE[desc["class"]][0])
        s.record[key, did], s.news[key, did] = desc, (kid, acks)
        s.held[key] = max(s.held.get(key, -1), desc["order"] if s.keeps("signed order") or order is None else order)
        n.crash or s.sweep()
        return True

    def sweep(s): [p.erase() for p in s.places if p.live and p.desc and p.desc["order"] < s.held.get(p.desc["key"], -1)]

    def start(s):
        for p in s.places:
            p.round, p.loaded, p.entries = 0, set(), {}
            p.forget()
            p.births = {a: x for a, x in p.births.items() if x["kept"]}
            if s.keeps("approvals end at a start"):
                p.takes, p.gives, s.words = set(), {}, set()
        s.keeps("a start sweeps") and s.sweep()


class Place(Party):
    def __init__(s, n, machine, corrupt=False):
        super().__init__(n, len(n.all), corrupt)
        s.machine, s.live, s.desc, s.round = machine, True, None, 0
        (s.dk, s.ek), (s.sk, s.vk) = n.pair("kem"), n.pair("sig")
        s.births, s.strings, s.loaded, s.entries, s.note, s.takes, s.gives, s.echoed, s.certs = {}, {}, set(), {}, None, set(), {}, False, {}
        s.vault = s.sk  # what a reader has copied
        s.forget()
        machine.places.append(s), n.all.append(s)
        corrupt and s.reveal()

    def forget(s):
        """The memory of a run ends."""
        s.coin, s.b, s.out, s.ss, s.run = None, None, None, None, None

    def end(s):
        if not s.corrupt:
            s.round = -1
            s.forget()

    def anew(s):
        """A new approval to take ends the pass in hand."""
        s.run is None or s.end()

    def reveal(s):
        s.net.show([s.dk, s.sk, [[x["own"], x["seeds"]] for x in [*s.births.values(), *s.strings.values()]], [[x["share"], x["pair"]] for x in s.strings.values()], s.entries])
        s.net.show([s.coin, s.b, s.out, s.ss, s.run])

    def erase(s):
        s.live, s.loaded, s.round = False, set(), -1
        s.machine.keeps("erase runs") and s.forget()
        for rule, field, empty in (("erase strings", "strings", {}), ("erase births", "births", {}), ("erase entries", "entries", {}), ("erase the KEM key", "dk", None), ("erase the identity key", "sk", None)):
            s.machine.keeps(rule) and setattr(s, field, empty)

    def give_up(s):
        noted, stored = s.keeps("give up reads the note") and s.echoed, s.keeps("give up reads strings") and s.strings
        noted or stored or s.erase()

    def named(s, kid):
        """A row that wipes other strings on a word."""
        if not s.keeps("no wipe") and kid in s.loaded:
            s.strings = {kid: s.strings[kid]}

    def backup(s):
        """The row of the base that takes a copy. It stays under the slot, or it lies beside it."""
        s.keeps("a copy under the slot") or s.machine.spare.extend([x["share"], x["own"], x["seeds"]] for x in s.strings.values())

    def admit(s, sid, kid, misled=False):
        """An approval to take. Operators give it for a source that is a first committee or has a kept trigger."""
        try:
            misled or Party(s.net, "operator").need(source_row=(s.desc["key"], H(s.source)) in s.net.ledger.record)
        except Refused as e:
            return s.net.refused.append((s.name, "admit", e.args[0]))
        s.takes.add((sid, kid)), s.machine.note(s.desc, s.source), s.anew(), s.machine.after()

    def bind(s, desc, source):
        """A word of the operator."""
        try:
            if s.desc is not None or (s.ek, s.vk) not in list(zip(desc["ek"], desc["vk"])) or not 0 <= desc["order"] <= TOP:
                raise Refused("bind")
            s.need(first_factor=source is not None or CODE[desc["class"]][3] >= desc["plan"][0], order_0=source is not None or desc["order"] == 0)
            source is None or s.net.follows_on(s, "new", desc, source)
        except Refused as e:
            return s.net.refused.append((s.name, "bind", e.args[0]))
        s.desc, s.did, s.source, s.i = desc, H(desc), source, desc["ek"].index(s.ek)
        s.T, s.N, s.h, s.w = CODE[desc["class"]]
        s.w = s.w if s.keeps("numbers from the code") else desc.get("w", s.w)
        if source is None or not s.machine.keeps("a bind puts nothing on record"):
            s.machine.note(desc, source)
        s.machine.keeps("step 4 at a bind") and s.machine.sweep()
        return True

    def turn(s, r):
        if s.round != r - 1 or not s.live:
            raise Refused("order")
        s.round = -1

    def dealt(s, i, j): return [G for x, G in enumerate(combinations(range(s.N), s.h)) if G[x % s.h] == i and j in G]
    def root(s, b, G): return s.net.joint("root", b["sid"], G, [b["own"]] if len(G) == 1 else [x for g, x in sorted(b["seeds"].items()) if set(G) <= set(g)])
    def pair(s, b, j): return s.root(b, tuple(sorted((s.i, j))))
    def copy(s, b, z, x): return s.net.gauss(s.root(b, x), KEY[s.desc["class"]].alpha[len(z)] * Fr(s.w), "copy", b["salt"], z, x)
    def others(s): return [j for j in range(s.N) if j != s.i]

    @step("start")
    def one(s, start):
        n, s.round = s.net, 0 if s.live else -1
        s.turn(1)
        s.need(no_birth_after_the_note=s.note is None)
        s.forget()
        s.coin, s.b, s.out, to = s.fresh(), dict(own=s.fresh(), seeds={G: s.fresh() for G in s.dealt(s.i, s.i)}, kept=False, born=False), {}, {}
        s.cm = H("coin", s.did, s.i, s.coin)
        for j in s.others():
            ct, s.out[j] = n.encaps(s.desc["ek"][j], s.fresh())
            mine = [s.b["seeds"][G] for G in s.dealt(s.i, j)]
            pad = n.F(s.out[j], "pad", s.did, s.i, j, s.cm, ct, size=32 * len(mine))
            [n.rule((pad,), x) for x in mine]
            to[j] = dict(ct=ct, box=(box := xor(b"".join(mine), pad)), tag=H("tag", s.out[j], s.did, s.i, j, s.cm, ct, box))
        s.round = 1
        return n.show(dict(all=s.cm, to=to))

    @ends
    @step("all", "boxes")
    def two(s, all, boxes):
        n = s.net
        s.turn(2)
        if len(all) != s.N or all[s.i] != s.cm or sorted(boxes) != s.others():
            raise Refused("form")
        s.first, s.ss = all, {j: n.decaps(s.dk, x["ct"]) for j, x in boxes.items()}
        for j, x in boxes.items():
            sets = s.dealt(j, s.i)
            if len(x["box"]) != 32 * len(sets) or x["tag"] != H("tag", s.ss[j], s.did, j, s.i, all[j], x["ct"], x["box"]):
                raise Refused("box")
            body = xor(x["box"], n.F(s.ss[j], "pad", s.did, j, s.i, all[j], x["ct"], size=len(x["box"])))
            s.b["seeds"].update({G: body[32 * a:32 * a + 32] for a, G in enumerate(sets)})
        s.b["sid"], s.round = H("view", s.did, all), 2
        s.corrupt and n.show([s.b["seeds"]])
        return n.show(dict(all=s.coin, to={j: H("same", s.b["sid"], s.i, j, s.ss[j], s.pair(s.b, j)) for j in boxes}))

    def agree(s, b, i, j): return s.net.F(s.pair(b, i + j - s.i), "agree", b["salt"], i, j)

    @ends
    @step("all", "same")
    def three(s, all, same):
        b = s.b
        s.turn(3)
        if any(H("coin", s.did, j, c) != x for j, (c, x) in enumerate(zip(all, s.first, strict=True))) or any(same.get(j) != H("same", b["sid"], j, s.i, s.out[j], s.pair(b, j)) for j in s.others()):
            raise Refused("coins")
        b["salt"], b["kept"] = H("toss", b["sid"], all), s.keeps("birth stored")
        s.births[b["sid"]] = b
        s.forget()
        return s.net.show(dict(sid=b["sid"], to={j: s.agree(b, s.i, j) for j in s.others()}))

    def current(s):
        """The machine keeps no trigger above the parent."""
        return s.machine.held.get(s.desc["key"], -1) <= s.source["order"]

    @step("sid", "kid", "agree", "parcels", "source?", "weights?")
    def four(s, sid, kid, agree, parcels, source=None, weights=None):
        n, b, s.round = s.net, s.births.get(sid), -1
        s.forget()
        if not s.live or b is None or s.dk is None:
            raise Refused("birth")
        s.need(approval_to_take=(sid, kid) in s.takes, live_parent_in_round_4=s.current, agree=all(agree.get(j) == s.agree(b, j, s.i) for j in s.others()), one_birth=s.note in (None, sid, FAILED),
               a_failed_note_refuses=s.note != FAILED)
        s.note = sid
        s.keeps("an approval is spent") and s.takes.discard((sid, kid))
        old = s.source if s.keeps("source formed") or source is None else source
        t, a, D = CODE[old["class"]][0], s.desc["a"], [x["i"] for x in parcels]
        s.need(inside_the_parent=all(0 <= i < len(old["vk"]) for i in D), distinct_dealers=len(set(D)) == len(D), T_dealers=len(D) >= t, a_more=len(D) >= t + a or len(D) < t and not n.has("T dealers"))
        point = {}
        for x in parcels:
            i, covered = x["i"], not derives(x["i"], s.i, s.T - (not n.has("degree")), s.N)
            if len(x["list"]) != s.N or (x["e"] is None) == covered:
                raise Refused("form")
            s.need(signature=n.valid(old["vk"][i], x["sig"], *n.given(H(old), s.did, s.desc["order"], s.desc["key"], kid, i, x["digest"])),
                   list=H("list", x["list"]) == x["digest"], own_hash=x["list"][s.i] == H("parcel", x["ct"], x["e"]))
            y = n.link("cover" if covered else "point", s.did, kid, i, s.i, x["ct"], n.decaps(s.dk, x["ct"]))
            point[i + 1] = x["e"] - y if covered and n.has("covers") else x["e"] if covered else y
        on = point if s.keeps("weights formed") or weights is None else {a + 1: point[a + 1] for a in weights}
        dv = H("deal", s.did, sid if n.has("sid in dv") else 0, kid, sorted(set(D)), [x["digest"] for x in parcels] if n.has("digests in dv") else 0)
        under = t if n.has("degree of the source") else s.T
        s.need(lambda_tested=all(sum(basis(on, x, 0) * x ** k for x in on) == (k == 0) for k in range(t)),
               eta_tested=all(sum(y * x ** k for x, y in word(dv, sorted(point), under)[0].items()) == 0 for k in range(t)))
        s.run, s.round = dict(sid=sid, share=through(on, 0), dv=dv, v=test(n, dv, point, under)), 4
        s.corrupt and n.show(list(point.values()))
        return n.show(dict(v=s.run["v"]))

    def last(s, r):
        """The last round takes the run out of memory."""
        run = s.run
        s.turn(r)
        s.keeps("a run ends with its last round") and s.forget()
        return run

    @ends
    @step("all")
    def five(s, all):
        n, r = s.net, s.last(5)
        if len(all) != s.N or any(len(v) != len(r["v"]) for v in all):
            raise Refused("form")
        if len(r["v"]):
            points = {j + 1: v for j, v in enumerate(all)}
            first = {x: points[x] for x in list(points)[:s.T]}
            s.need(own_value=same(all[s.i], r["v"]), degree_test=lambda: not any(not same(through(first, x), v) for x, v in points.items()), zero=lambda: same(through(first, 0), const(0)))
        return s.store(r, H("lst", r["dv"] if n.has("dv in the record") else 0, all if n.has("values in the record") else 0))

    def store(s, r, lst):
        """Record, name, write and acknowledgement."""
        n, b = s.net, s.births[r["sid"]]
        record = dict(did=s.did, sid=r["sid"], salt=b["salt"], key=s.desc["key"], lst=lst)
        kid = H("id", record)
        s.need(live_parent_at_the_write=s.current)
        s.machine.after()
        if not s.live:
            raise Refused("step 4 at an approval and a store")
        s.echoed = True
        if s.keeps("write before the echo") or s.i not in n.cut:
            s.write(kid, record, b, r["share"])
        return dict(record=record, sig=n.sign(s.sk, *n.acked(*s.fields(kid))))

    def fields(s, kid, j=None): return s.did, s.desc["order"], kid, s.desc["key"], H(s.source), s.i if j is None else j
    def whole(s, kid, acks): return all(s.net.valid(vk, acks.get(j), *s.net.acked(*s.fields(kid, j))) for j, vk in enumerate(s.desc["vk"]))

    @step("kid")
    def again(s, kid):
        if not s.live or kid not in s.strings:
            raise Refused("string")
        return s.net.sign(s.sk, *s.net.acked(*s.fields(kid)))

    @step("kid")
    def keep(s, kid):
        if not s.live:
            raise Refused("string")
        s.need(kept_after_load=kid in s.loaded)
        if s.keeps("certificate on disk") and kid in s.loaded:
            s.certs[kid] = s.cert[kid]
        if s.keeps("kept ends round 4"):
            s.dk, s.births, s.takes, s.round = None, {}, set(), -1
            s.forget()
        return s.net.sign(s.sk, *s.net.kept(*s.fields(kid)))

    @step("kid")
    def show(s, kid):
        if not s.live or kid not in s.certs or not s.keeps("the certificate is shown"):
            raise Refused("none")
        return s.certs[kid]

    def write(s, kid, record, b, share):
        name = kid if s.net.has("kid in pair keys") else 0
        s.strings[kid] = dict(record=record, sid=b["sid"], salt=b["salt"], own=b["own"], seeds=b["seeds"], share=share, pair={j: s.net.F(s.pair(b, j), "pair", name) for j in s.others()})
        s.corrupt and s.reveal()

    @step("kid", "acks")
    def load(s, kid, acks):
        n, d = s.net, s.desc
        if not s.live or kid not in s.strings:
            raise Refused("string")
        s.need(certificate=d["slot"] == 0 or s.whole(kid, acks))
        s.loaded.add(kid)
        s.cert = {**getattr(s, "cert", {}), kid: acks}
        return True

    @step("kid", "S")
    def keys(s, kid, S):
        if kid not in s.loaded or len(S) != s.T or len(set(S)) != s.T or s.i not in S:
            raise Refused("set")
        x, c = s.strings[kid], s.desc["class"]
        rest = sum((s.copy(x, z, g) * mod(w) for (z, g), w in KEY[c].rest(s.i, tuple(S), WEIGHT[c]).items()), const(*[0] * WIDE))
        s.entries[kid, S] = dict(share=x["share"] * mod(basis([j + 1 for j in S], s.i + 1, 0)), rest=rest, pair=x["pair"])
        return True

    @step("kid", "S", "msg")
    def answer(s, kid, S, msg):
        x = s.entries.get((kid, S))
        if x is None or not s.live or (s.machine.slot(s, kid), msg) not in s.machine.words:
            raise Refused("approval by kid")
        name = kid if s.net.has("kid in pair keys") else 0
        return s.net.show(dict(z=x["share"] - x["rest"] + sum(s.net.stream(x["pair"][j], WIDE, "mask", name, S, msg) * (1 if j > s.i else -1) for j in S if j != s.i)))

    def approve(s, kid, desc):
        """An approval to give, for a string that the place stores."""
        if kid in s.strings:
            s.gives[kid, H(desc)] = desc
            s.machine.note(desc), s.machine.after()

    @step("kid", "did", "desc?", "coins?")
    def parcel(s, kid, did, desc=None, coins=None):
        n = s.net
        new = s.gives.get((kid, did)) if s.keeps("approval to give") else desc
        if not s.keeps("kid approved"):
            new = new or next((x for (_, d), x in s.gives.items() if d == did), None)
        if not s.keeps("keys from the approval") and desc and new:
            new = desc
        if kid not in s.loaded or new is None:
            raise Refused("approval to give")
        n.follows_on(s, "old", new, s.desc)
        return n.show(s.deal(kid, new, did, s.strings[kid]["share"], coins if not s.keeps("coins formed") else None))

    def deal(s, kid, new, did, value, coins=None, bend={}, copied={}):
        n, (t, size, _, _) = s.net, CODE[new["class"]]
        t -= not n.has("degree")
        named = lambda j, ek: ((did, ek) if n.has("target in the coins") else 0, j if n.has("receiver in the coins") else 0, value if n.has("body in the coins") else 0)
        drawn = {j: s.fresh() if s.corrupt else H(coins, j) if coins else n.F(s.strings[kid]["own"], "coins", kid, s.i, named(j, ek if n.has("receiver in the coins") else 0)) for j, ek in enumerate(new["ek"])}
        link = {j: n.encaps(new["ek"][j], x) for j, x in drawn.items()}
        [n.rule((n.sks[new["ek"][j]], link[j][0]), x) for j, x in drawn.items()]
        coins and n.tell(*drawn.values())
        g = {0: value, **{j + 1: n.link("point", did, kid, s.i, j, *link[j]) for j in link if derives(s.i, j, t, size)}}
        e = {j: None if j + 1 in g else through(g, j + 1) + bend.get(j, 0) + (n.link("cover", did, kid, s.i, j, *link[j]) if n.has("covers") else 0) for j in link}
        sent = {j: copied.get(j, (link[j][0], e[j])) for j in link}
        hashes = [H("parcel", *sent[j]) for j in range(size)]
        digest = H("list", hashes)
        sig = n.sign(s.sk, *n.given(s.did, did, new["order"], s.desc["key"], kid, s.i, digest))
        return {j: dict(i=s.i, ct=sent[j][0], e=sent[j][1], list=hashes, digest=digest, sig=sig) for j in link}


def coins(dv, count): return [1 + int.from_bytes(flow(3, "test", dv, k), "big") % 2 ** 16 for k in range(count)]


def word(dv, xs, t):
    """The weights of the test: a word of the dual of degree under t on the points xs, and gamma."""
    c = coins(dv, WIDE + len(xs))
    eta = {x: sum(c[WIDE + k] * x ** k for k in range(len(xs) - t)) * Fr(1, int(np.prod([x - y for y in xs if y != x]))) for x in xs}
    return eta, c[:WIDE]


def test(n, dv, point, t):
    if len(point) <= t:
        return const()
    eta, gamma = word(dv, sorted(point), t)
    return np.array([sum((f * mod(eta[x] * g) for x, y in point.items() for f, g in zip(y, gamma)), Lin())], object)


def verifier(n, trusted, kid, desc, record, acks):
    """It trusts a description of slot 0 and the name of its deal, and reads the key from a record. With the rule dropped it also takes a child that names this description, on a whole certificate."""
    did, name = H(desc), H("id", record)
    try:
        Party(n, "verifier").need(slot_0_only=desc["slot"] == 0)
        if record["did"] != did or ((desc, name) != (trusted, kid) if desc["slot"] == 0 else desc["parent"] != H(trusted) or record["key"] != desc["key"]):
            raise Refused("record")
        if desc["slot"] and not all(n.valid(vk, acks.get(j), *n.acked(did, desc["order"], name, record["key"], desc["parent"], j)) for j, vk in enumerate(desc["vk"])):
            raise Refused("whole certificate")
    except Refused as e:
        return n.refused.append(("verifier", "take", e.args[0]))
    return record["key"]
