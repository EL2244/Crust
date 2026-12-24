"""Channels and draws on messages: plays for Tables C1 and C2 of proofs/lasting-transfers.md and for the limits there, and the terms of Theorem C.

Run: python3 channels_inputs.py
Hashes and the KEM are ideal. A judge keeps the kinds of unused starts, the queues and the names of the functionality, and a play works if an honest end takes a string or a name that the functionality would not give,
if a body or a draw shows, or if a draw repeats. A caller stores its record at the join, and does not wait for a frame from each partner.
"""
import math
import sys

from _inputs_kit import Net, Party, Refused, controls, flow, rising, step, xor

BITS = 8  # bits of a decapsulation key in the model of a KEM with no test


class Chan(Net):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.holder, n.queue, n.taken, n.bad, n.drawn, n.source, n.frames, n.names, n.unused = {}, {}, {}, [], {}, "good", [], {}, {}

    def on(n, rule):
        n.met.add(rule)
        return rule not in n.drop

    def O(n, use, size, secrets, *x):
        """A hash. The adversary knows its value once it knows all secrets among the inputs."""
        out = flow(size, "O", use, secrets, x)
        n.rule(secrets, out)
        return out

    def enc(n, ek, m):
        ct, K = n.encaps(ek, m)
        if ek in n.sks:
            n.rule((n.sks[ek], ct), m)  # whoever decapsulates learns the seed
        return ct, K

    def dec(n, dk, ct):
        if not n.on("whole decapsulation") and ct[:5] == b"probe":
            return flow(32, "bit", ct, dk[ct[5]] & 1)  # a probe reads one bit of the key
        return n.decaps(dk, ct)

    def name(n, kind, rid, desc, values):
        rest = {f: x for f, x in desc.items() if f != "list" or kind == "run"}  # the name of the run fixes the list of a session
        return flow(64, kind, rid if n.on("run in name") else None, rest if n.on("description in name") else None, values)

    def key(n, rid, l, h, El, Eh, a, Ka, b, Kb):
        ends = (l, h, El, Eh) if n.on("key names ends") else ()
        both = n.O("pair", 64, (Ka, Kb) if n.on("both secrets") else (Ka,), rid if n.on("run in key") else None, ends, (a, b if n.on("both secrets") else None) if n.on("capsules in key") else None)
        n.rule((both,), both[:32]), n.rule((both,), both[32:])
        return both[:32], both[32:] if n.on("key of the run apart") else both[:32]  # the key of the run, and the pair key

    def ad(n, rid, nm, a, b, c):
        way = ((a, b) if n.on("frame names places") else a < b) if n.on("direction") else None
        return (rid if n.on("run in frames") else None, nm if n.on("name in frames") else None, way, c if n.on("count in frames") else None)

    def pad(n, k, ad, tg, size): return n.O("pad", size, (k,), ad, tg if n.on("pad reads tag") else None)
    def frame(n, k, ad, x):
        tg = flow(32, "tag", k, ad, x)
        p = n.pad(k, ad, tg, len(x))
        n.rule((p,), x)
        n.rule((x,), p)
        return tg, xor(x, p)

    def shown(n):
        """A body that the adversary can read, between honest places or for a place outside its meeting."""
        known = n.close()
        return any(x in known for q in n.queue.values() for x in q)

    def won(n): return bool(n.bad) or n.shown()


class P(Party):
    def __init__(s, net, name, corrupt=False, ek=None):
        super().__init__(net, name, corrupt)
        s.ls = s.fresh(64)
        s.dk = net.O("entry", 32, (s.ls,), "dk")
        s.E = (net.O("entry", 32, (s.ls,), "en"), ek or flow(32, "kem", s.dk))
        net.sks.setdefault(flow(32, "kem", s.dk), s.dk)
        net.tell(*s.E)
        if not corrupt:
            net.holder[s.E] = s
        s.waiting, s.behind, s.ends, s.records, s.disk, s.starts = {}, {}, {}, {}, {}, 0

    def value(s, kind):
        s.starts += 1
        s.net.unused.setdefault(s, []).append(kind)  # the judge
        x = s.raw(64, "value")
        v = s.net.O("value", 64, (x,)) if not s.corrupt and s.net.on("value is hashed") else x
        s.behind[v] = x
        s.net.rule((x,), x[:32])
        return v

    def raw(s, size, what):
        if s.net.source == "old" and what == "value" and s.starts == 1 and not s.corrupt:
            return s.ls  # a source that gives old bytes once
        if s.corrupt or s.net.source != "known" and (s.net.source, what) != ("known values", "value"):
            return s.fresh(size)
        x = flow(size, "known", s.name, what, s.starts if what == "value" else 0)  # values never repeat, seeds always do
        s.net.tell(x)
        return x

    def capsule(s, E): return s.net.enc(E[1], s.net.O("coin", 32, (s.ls,), E if s.net.on("coins read entry") else None))

    def start_run(s, desc, at=None):
        """From the caller. desc holds the list and the threshold."""
        try:
            L = desc["list"]
            s.need(distinct_entries=len(set(L)) == len(L), own_entry=L.count(s.E) == 1, own_place=at is None or 0 <= at < len(L) and L[at] == s.E, form_of_key=all(len(E[1]) == 32 for E in L))
        except Refused as e:
            s.net.refused.append((s.name, "start", e.args[0]))
            return None
        me = L.index(s.E) if at is None else at
        v = s.value("run")
        s.waiting[v] = ("run", desc, me)
        return s.net.show({"v": v, "ct": {b: s.capsule(E)[0] for b, E in enumerate(L) if b != me}})

    def start_session(s):
        v = s.value("session")
        s.waiting[v] = ("session",)
        return s.net.show(v)

    def spend(s, v, kind):
        s.need(own_value=v in s.waiting, kind_of_value=lambda: s.waiting.get(v, (kind,))[0] == kind)
        if s.keeps("value is spent"):
            s.waiting.pop(v, None)

    def open(s, nm, rid, desc, me, keys, hk, v, kept=None):
        seed = s.raw(32, "seed") if s.keeps("seed apart") or s.corrupt else s.behind[v][:32]
        s.net.tell(nm, rid)
        if not s.corrupt:  # the judge
            what, kind, unused = (nm == rid, repr(desc), rid), "run" if nm == rid else "session", s.net.unused.get(s, [])
            if kind in unused:
                unused.remove(kind)
            else:
                s.net.bad.append("no start")
            if any(p is s or w != what for p, w in s.net.names.get(nm, [])):
                s.net.bad.append("a name")
            s.net.names.setdefault(nm, []).append((s, what))
        s.ends[nm] = dict(kept=kept, rid=rid, desc=desc, me=me, keys=keys, hk=hk, seed=seed, sent={}, got={}, labels=set())
        if not s.keeps("only records return") and not s.corrupt:
            s.disk[nm] = dict(s.ends[nm], sent={}, got={}, labels=set())
        return nm

    @step("values", "ct")
    def join_run(s, values, ct):
        mine = [(v, w) for v, w in s.waiting.items() if w[0] == "run" and len(values) > w[2] and values[w[2]] == v]
        s.need(own_value=bool(mine))
        v, (_, desc, me) = mine[0] if mine else [(v, w) for v, w in s.waiting.items() if w[0] == "run"][-1]
        L = desc["list"]
        s.need(one_for_each_place=len(values) == len(L) and set(ct) == set(range(len(L))) - {me})
        s.spend(v, "run")
        rid, keys, kept = s.net.name("run", None, desc, values), {}, {}
        for b in ct:
            out, inn = s.capsule(L[b]), (ct[b], s.net.dec(s.dk, ct[b]))
            lo, hi = (out, inn) if me < b else (inn, out)
            keys[b], kept[b] = s.net.key(rid, min(me, b), max(me, b), L[min(me, b)], L[max(me, b)], *lo, *hi)
        return s.open(rid, rid, dict(desc, members=tuple(range(len(L)))), me, keys, s.net.O("hedge", 32, (s.ls,), rid), v, kept)

    def store(s, rid):
        e = s.ends[rid]
        s.records[rid] = dict({f: e[f] for f in ("rid", "desc", "me", "hk")}, keys=e["kept"])
        if not s.keeps("keys show nowhere") and not s.corrupt:  # a caller that shows what its record holds
            s.net.tell(e["hk"], *e["kept"].values())

    @step("rid", "members", "values", "keys?")
    def join_session(s, rid, members, values, keys=None):
        r = s.records[rid]
        s.need(places=rising(members) and r["me"] in members and set(members) <= set(range(len(r["desc"]["list"]))), one_for_each_place=len(values) == len(members))
        mine = [v for a, v in zip(members, values) if a == r["me"]]
        v = ([v for v in mine if v in s.waiting] + mine)[0]
        s.spend(v, "session")
        desc = dict(list=r["desc"]["list"], T=r["desc"]["T"], members=tuple(members))
        k = {**r["keys"], **({} if s.keeps("keys from the record") or not keys else keys)}
        return s.open(s.net.name("session", rid, desc, values), rid, desc, r["me"], k, r["hk"], v)

    def send(s, nm, b, x=None):
        e, n = s.ends[nm], s.net
        if s.keeps("receiver takes part") and b not in e["desc"]["members"]:
            n.refused.append((s.name, "send", "receiver takes part"))
            return None
        x = x or n.rng.bytes(24)
        c = e["sent"].get(b, 0)
        if s.keeps("count rises at a send") or s.corrupt:
            e["sent"][b] = c + 1
        if s.corrupt or b in e["desc"]["members"] and e["desc"]["list"][b] not in n.holder:
            n.tell(x)
        else:
            n.queue.setdefault((nm, s.E, e["me"], b, repr(e["desc"]), e["rid"]), []).append(x)
        tg, y = n.frame(e["keys"][b], n.ad(e["rid"], nm, e["me"], b, c), x)
        n.frames.append((x, y))
        return dict(nm=nm, a=e["me"], tag=tg, body=y, count=c)

    @step("nm", "a", "tag", "body", "count?")
    def take(s, nm, a, tag, body, count=None):
        n = s.net
        if nm not in s.ends:
            raise Refused("no end")
        e = s.ends[nm]
        s.need(member=a in e["desc"]["members"] and a != e["me"])
        c = e["got"].get(a, 0) if s.keeps("own count") or count is None else count
        ad = n.ad(e["rid"], nm, a, e["me"], c)
        x = xor(body, n.pad(e["keys"][a], ad, tag, len(body)))
        if not s.keeps("only a pass raises the count"):
            e["got"][a] = c + 1
        s.need(tag=tag == flow(32, "tag", e["keys"][a], ad, x))
        e["got"][a] = c + 1
        if not s.corrupt:  # the judge
            E = e["desc"]["list"][a]
            if a not in e["desc"]["members"]:
                n.bad.append("outsider")
            elif E in n.holder:
                key = (nm, E, a, e["me"], repr(e["desc"]), e["rid"])
                i = n.taken.get(key, 0)
                n.taken[key] = i + 1
                if n.queue.get(key, [])[i:i + 1] != [x]:
                    n.bad.append("not as sent")
            elif x not in n.close():
                n.bad.append("a string that the sender lacks")
        return x

    def draw(s, nm, label):
        e, n = s.ends[nm], s.net
        try:
            s.need(label_once=label not in e["labels"])
        except Refused as r:
            n.refused.append((s.name, "draw", r.args[0]))
            return None
        e["labels"].add(label)
        keys = (e["hk"], e["seed"]) if n.on("hedge") else (e["seed"],)
        x = n.O("draw", 32, keys, e["rid"], nm if n.on("name in draws") else None, e["me"] if n.on("place in draws") else None, label)
        if x in n.drawn or x in n.close():
            n.bad.append("a draw repeats or shows")
        n.drawn[x] = 1
        return x

    def end(s, nm):
        if s.keeps("an end is final"):
            del s.ends[nm]
        else:
            s.ends[nm]["got"] = {}  # a caller that opens the name again

    def restart(s):
        s.waiting, s.behind, s.ends = {}, {}, {nm: dict(e, sent={}, got={}, labels=set()) for nm, e in s.disk.items()}
        s.net.unused.pop(s, None)  # the judge

    def other_service(s, ct):
        """A protocol beside this one that shows what the key decapsulates."""
        if not s.keeps("secrets show nowhere"):
            s.net.tell(s.net.dec(s.dk, ct))


def group(n, kinds): return [P(n, "p%d" % i, k == "c") for i, k in enumerate(kinds)]
def run(n, ps, T=2, bend=None, descs=None, store=True):
    """A run among ps. bend(b, ct) may change the capsules that place b gets."""
    L = tuple(p.E for p in ps)
    st = [p.start_run((descs or {}).get(i, dict(list=L, T=T))) for i, p in enumerate(ps)]
    if None in st:
        return None
    out = []
    for b, p in enumerate(ps):
        ct = {a: m["ct"][b] for a, m in enumerate(st) if a != b}
        out.append(p.join_run(values=[m["v"] for m in st], ct=bend(b, ct, st) if bend else ct))
        if out[-1] and store:
            p.store(out[-1])
    return out
def session(ps, rids, S, values=None, **more):
    values = values or [ps[i].start_session() for i in S]
    return [ps[i].join_session(rid=rids[i], members=list(S), values=values, **more) for i in S], values
def hand(p, f, **change): return f and p.take(**dict(f, **change))
def forge(n, victim, nm, a):
    """The adversary sends as place a if it knows the key that the victim holds for a."""
    e = victim.ends[nm]
    k = e["keys"][a]
    if k in n.close():
        x = n.rng.bytes(24)
        n.tell(x)
        tg, y = n.frame(k, n.ad(e["rid"], nm, a, e["me"], e["got"].get(a, 0)), x)
        victim.take(nm=nm, a=a, tag=tg, body=y)


def ready(n, kinds="hhc", S=(0, 1)):
    ps = group(n, kinds)
    rids = run(n, ps)
    nms, values = session(ps, rids, S)
    return ps, rids, nms[0], values


def honest(kinds, source="good"):
    def play(n):
        n.source = source
        ps = group(n, kinds)
        for _ in range(2):  # two keys on one list
            rids = run(n, ps)
            meets = [(rids[0], range(len(ps)))] + [(session(ps, rids, S)[0][0], S) for S in ((0, 1), (0, 1, 2), (0, 1))]
            fly = {(nm, a, b): [ps[a].send(nm, b) for _ in range(3)] for nm, S in meets for a in S for b in S if a != b}
            while any(fly.values()):
                nm, a, b = list(fly)[n.rng.integers(len(fly))]
                if fly[nm, a, b] and hand(ps[b], fly[nm, a, b].pop(0)) is None:
                    return False
            for nm, S in meets:
                [ps[a].draw(nm, u) for a in S for u in ("x", "y") if not ps[a].corrupt]
            [p.restart() for p in ps]
            nm = session(ps, rids, (0, 1))[0][0]  # on the record, after the restart
            if hand(ps[1], ps[0].send(nm, 1)) is None:
                return False
        return not n.won() and not n.refused
    return play


def crossed(n): return "not as sent" in n.bad if n.drop else n.won()  # with a rule dropped, a false name alone does not count
def old_bytes(n):
    n.source = "old"
    return talk(n)
def stands_in(listed):  # a party acts at the place of a cheater whose entry copies its key
    def play(n):
        ps = group(n, "hh")
        L = (P(n, "c", True, ek=ps[0].E[1]).E, ps[1].E) + (ps[0].E,) * listed
        st = [p.start_run(dict(list=L, T=2), at=b) for b, p in enumerate(ps)]
        if None in st:
            return False
        rids = [p.join_run(values=[m["v"] for m in st] + [bytes(64)] * listed, ct={1 - b: st[1 - b]["ct"][b], **({2: bytes(32)} if listed else {})}) for b, p in enumerate(ps)]
        hand(ps[1], ps[0].send(rids[0], 1))
        return n.won()
    return play
def both_places(n):  # two starts of one party, at its own place and at another
    ps = group(n, "hc")
    L = (ps[0].E, ps[1].E)
    st = [ps[0].start_run(dict(list=L, T=2), at=a) for a in (0, 1)]
    if None in st:
        return False
    [ps[0].join_run(values=[m["v"] for m in st], ct={1 - b: st[1 - b]["ct"][b]}) for b in (0, 1)]
    return n.won()
def talk(n):  # a recorded session
    ps, rids, nm, _ = ready(n)
    hand(ps[1], ps[0].send(nm, 1))
    return n.won()
def service(n):
    ps, rids, nm, _ = ready(n)
    ps[1].other_service(ps[0].capsule(ps[1].E)[0]), ps[0].other_service(ps[1].capsule(ps[0].E)[0])
    ps[0].send(nm, 1)
    return n.won()
def own_capsule(place):
    def play(n):
        ps = group(n, "hhc")
        m = ps[2].fresh()
        rids = run(n, ps, bend=lambda b, ct, st: {**ct, 1 - b: n.show(n.enc(ps[b].E[1], m)[0])} if b == place else ct)
        forge(n, ps[place], rids[place], 1 - place)
        return n.won()
    return play
def probes(n):
    ps = group(n, "hhc")
    for who in (0, 1):
        got = 0
        for t in range(BITS):
            ct = b"probe" + bytes([t]) + bytes(26)
            rids = run(n, ps, bend=lambda b, c, st: {**c, 2: ct} if b == who else c)
            f, out = ps[who].send(rids[who], 2, b"x" * 24), ps[who].capsule(ps[2].E)
            keys = [n.key(rids[who], who, 2, ps[who].E, ps[2].E, *out, ct, flow(32, "bit", ct, b))[0] for b in (0, 1)]
            got += any(f["tag"] == flow(32, "tag", k, n.ad(rids[who], rids[who], who, 2, 0), b"x" * 24) for k in keys)
        if got == BITS:
            n.tell(ps[who].dk)
    ps[0].send(run(n, ps)[0], 1)
    return n.won()
def copied_key(way):
    def play(n):
        ps = group(n, "hh")
        ps.append(P(n, "c", True, ek=ps[1].E[1]))
        rids = run(n, ps, bend=lambda b, ct, st: {**ct, 2: st[1]["ct"][0]} if b == 0 else {**ct, 0: st[0]["ct"][2]} if b == 1 else ct)
        if way == "out":
            hand(ps[1], ps[0].send(rids[0], 2))
        else:
            hand(ps[0], ps[1].send(rids[1], 0), a=2)
        return n.won()
    return play
def second_list(n):  # the whole entry of an honest party stands in a list that it never took
    ps, qs = group(n, "hhc"), group(n, "cc")
    rids = run(n, ps)
    L = (ps[0].E, ps[1].E, qs[0].E)
    st = ps[0].start_run(dict(list=L, T=2))
    rid = ps[0].join_run(values=[st["v"], qs[0].fresh(64), qs[1].fresh(64)], ct={1: ps[1].capsule(ps[0].E)[0], 2: qs[0].capsule(ps[0].E)[0]})
    hand(ps[1], ps[0].send(rid, 1), nm=rids[1]), hand(ps[0], ps[1].send(rids[1], 0), nm=rid), forge(n, ps[0], rid, 1)
    return n.won()
def reflect(n):
    ps, rids, nm, _ = ready(n)
    hand(ps[0], ps[0].send(nm, 1), a=1)
    return n.won()
def other_session(n):
    ps, rids, nm, _ = ready(n)
    hand(ps[1], ps[0].send(nm, 1), nm=session(ps, rids, (0, 1))[0][1])
    return n.won()
def from_the_run(n):
    ps, rids, nm, _ = ready(n)
    hand(ps[1], ps[0].send(rids[0], 1), nm=nm)
    return n.won()
def again(how):
    def play(n):
        ps, rids, nm, values = ready(n)
        f = ps[0].send(nm, 1)
        hand(ps[1], f)
        if how == "join":
            ps[1].join_session(rid=rids[1], members=[0, 1], values=values)
        elif how == "restart":
            ps[1].restart()
        elif how == "end":
            ps[1].end(nm)
        hand(ps[1], f)
        return crossed(n)
    return play
def old_run(n):
    ps = group(n, "hhc")
    L = tuple(p.E for p in ps)
    st = [p.start_run(dict(list=L, T=2)) for p in ps]
    msg = lambda b: dict(values=[m["v"] for m in st], ct={a: m["ct"][b] for a, m in enumerate(st) if a != b})
    rid = [p.join_run(**msg(b)) for b, p in enumerate(ps)][0]
    f = ps[0].send(rid, 1)
    hand(ps[1], f), ps[1].start_run(dict(list=L, T=2)), ps[1].join_run(**msg(1)), hand(ps[1], f)
    return crossed(n)
def split_threshold(n):
    ps = group(n, "hhc")
    rids = run(n, ps, descs={1: dict(list=tuple(p.E for p in ps), T=3)})
    hand(ps[1], ps[0].send(rids[0], 1), nm=rids[1])
    return crossed(n)
def split_set(n):
    ps = group(n, "hhcc")
    rids = run(n, ps)
    values = [p.start_session() for p in ps[:3]]
    nms = [ps[i].join_session(rid=rids[i], members=[0, 1, 2 + i], values=values) for i in (0, 1)]
    hand(ps[1], ps[0].send(nms[0], 1), nm=nms[1])
    return crossed(n)
def two_records(n):
    ps = group(n, "hhc")
    one, two = run(n, ps), run(n, ps)
    nms, _ = session(ps, [one[0], two[1]], (0, 1))
    hand(ps[1], ps[0].send(nms[0], 1), nm=nms[1])
    return n.won()
def order(how):
    def play(n):
        ps, rids, nm, _ = ready(n)
        f, g = ps[0].send(nm, 1), ps[0].send(nm, 1)
        if how == "junk":
            hand(ps[1], f, tag=bytes(32))
        hand(ps[1], g)
        return n.won()
    return play
def flip(n):
    ps, rids, nm, _ = ready(n)
    f = ps[0].send(nm, 1)
    hand(ps[1], f, body=xor(f["body"], b"\1" + bytes(23))), hand(ps[1], f, body=f["body"][:16])
    return n.won()
def two_bodies(n):
    ps, rids, nm, _ = ready(n)
    ps[0].send(nm, 1), ps[0].send(nm, 1)
    (x, y), (u, w) = n.frames[-2:]
    return xor(x, u) == xor(y, w)
def named_keys(n):
    ps = group(n, "hhc")
    rids, k = run(n, ps), ps[2].fresh()
    values = [ps[0].start_session(), ps[1].start_session()]
    ps[0].send(ps[0].join_session(rid=rids[0], members=[0, 1], values=values, keys={1: k}), 1)
    return n.won()
def outsider(n):
    ps, rids, nm, _ = ready(n)
    forge(n, ps[0], nm, 2)
    return n.won()
def draws(source, twice=False):
    def play(n):
        n.source = source
        ps, rids, nm, _ = ready(n)
        two = session(ps, rids, (0, 1))[0][0]
        [p.draw(m, "x") for p in ps[:2] for m in (nm, two)]
        if twice:
            ps[0].draw(nm, "x")
        return n.won()
    return play
def odd_list(how):
    def play(n):
        ps = group(n, "hhc")
        L = {"twice": (ps[0].E, ps[1].E, ps[1].E), "absent": (ps[2].E, ps[1].E), "form": (ps[0].E, ps[1].E, (ps[2].E[0], b"short"))}[how]
        st = [p.start_run(dict(list=L, T=2), at=b) for b, p in enumerate(ps[:2])]
        if None in st:
            return False
        values = [m["v"] for m in st] + [ps[2].fresh(64)] * (len(L) - 2)
        rids = [p.join_run(values=values, ct={a: st[min(a, 1)]["ct"].get(b, bytes(32)) for a in range(len(L)) if a != b}) for b, p in enumerate(ps[:2])]
        for a, b in ((0, 1), (1, 0)):
            hand(ps[b], ps[a].send(rids[a], b))
        if how == "twice":
            hand(ps[1], ps[0].send(rids[0], 2)), hand(ps[0], ps[1].send(rids[1], 0), a=2)
        return n.won()
    return play
def two_places(what):  # the own entry stands twice in the list
    def play(n):
        n.source = "known"
        ps = group(n, "hc")
        L = (ps[0].E, ps[0].E, ps[1].E)
        st = [ps[0].start_run(dict(list=L, T=2), at=a) for a in (0, 1)]
        if None in st:
            return False
        for b in (0, 1):
            ps[0].draw(ps[0].join_run(values=[st[0]["v"], st[1]["v"], bytes(64)], ct={1 - b: st[1 - b]["ct"][b], 2: ps[1].capsule(ps[0].E)[0]}), "x")
        return what in n.bad
    return play
def place_twice(n):
    ps = group(n, "hhc")
    rids = run(n, ps)
    values = [ps[0].start_session(), ps[0].start_session(), ps[1].start_session()]
    [ps[0].join_session(rid=rids[0], members=[0, 0, 1], values=values) for _ in range(2)]
    return n.won()
def outside(n):  # a caller names the place of a cheater that holds a pair key and takes no part in the session
    ps, rids, nm, _ = ready(n)
    ps[0].send(nm, 2)
    return n.shown() if n.drop else n.won()
def read_later(what, source="good"):  # outside the theorem: a record is read after the run and a session have ended
    def play(n):
        n.source = source
        ps = group(n, "hhc")
        rids = run(n, ps)
        hand(ps[1], ps[0].send(rids[0], 1))
        x = ps[1].draw(session(ps, rids, (0, 1))[0][1], "x")
        n.tell(ps[1].records[rids[1]]["hk"], *ps[1].records[rids[1]]["keys"].values())
        return n.shown() if what == "run" else x in n.close()
    return play
def copies(n):  # outside the theorem: two copies of a process send at one count
    ps, rids, nm, _ = ready(n)
    ps[0].send(nm, 1)
    ps[0].ends[nm]["sent"] = {}
    ps[0].send(nm, 1)
    (x, y), (u, w) = n.frames[-2:]
    return xor(x, u) == xor(y, w)
def limit(what, move):
    """The limits that the text states. move is False for the same run with no read, copy, repeat or false capsule."""
    n = Chan(5)
    ps = group(n, "hhc")
    false = lambda b, ct, st: {**ct, 0: n.show(n.enc(ps[1].E[1], ps[2].fresh())[0])} if b == 1 else ct
    rids = run(n, ps, bend=false if what == "capsule" and move else None)
    (nm, other), values = session(ps, rids, (0, 1))
    f, g, x = ps[0].send(rids[0], 1), ps[0].send(nm, 1), ps[0].draw(nm, "x")
    took = hand(ps[1], f), hand(ps[1], g)
    (first, _), (second, _) = n.frames[-2:]
    if what == "capsule":
        return None not in (*rids, nm, other) and took == (None, None)
    if what in ("seed", "record"):
        n.tell(*([ps[0].ls] if what == "seed" else [ps[0].records[rids[0]]["hk"], *ps[0].records[rids[0]]["keys"].values()]) * move)
        forge(n, ps[0], nm, 1)
        return (first in n.close(), second in n.close(), x in n.close(), "not as sent" in n.bad) == (what == "seed", True, False, True)
    if what == "copy":
        if move:
            ps[0].ends[nm].update(labels=set(), sent={})
        return ps[0].draw(nm, "x") == x and ps[0].send(nm, 1, second)["tag"] == g["tag"]
    ps[1].end(nm)  # the source of place 1 gives the bytes of its value again
    old, ps[1].raw = ps[1].behind[values[1]], lambda size, kind, raw=ps[1].raw: old if kind == "value" and move else raw(size, kind)
    ps[1].start_session()
    return ps[1].join_session(rid=rids[1], members=[0, 1], values=values) == nm and hand(ps[1], g) == second
def short_join(n):
    ps = group(n, "hhc")
    rids = run(n, ps, bend=lambda b, ct, st: {a: c for a, c in ct.items() if a != 2} if b == 0 else ct, store=False)
    return rids[0] is not None and hand(ps[1], ps[0].send(rids[0], 1)) is not None and n.won()
def wrong_kind(n):
    ps = group(n, "hhc")
    rids = run(n, ps)
    v = ps[0].start_run(dict(list=tuple(p.E for p in ps), T=2))["v"]
    session(ps, rids, (0, 1), values=[v, ps[1].start_session()])
    return n.bad == ["no start"] if n.drop else n.won()


def terms(N, lq, lo):
    """Base-2 logarithms of the count of KEM terms, the term for failures and the terms of the hash."""
    p = N * (N - 1)
    return math.log2(p), math.log2(p) - 174.8, math.log2((2 * 2.0**lq + p * p + N * N) / 2.0**256 + (4.0**lq + 4.0**lo + N * 2.0**lq) / 2.0**512)


if __name__ == "__main__":
    ok = []

    def check(text, good):
        ok.append(bool(good))
        print("%s %s" % ("ok  " if good else "FAIL", text))

    read, false, lacks = "bodies between honest places show", "a frame arrives that was not sent so", "a corrupt place hands on a string that it lacks"
    rows = (("coins read entry", "coins read the entry of the receiver: " + read, [talk]),
            ("secrets show nowhere", "the key serves these rules alone: " + read, [service]),
            ("keys show nowhere", "pair keys and hedges serve these rules alone: " + read, [talk]),
            ("keys show nowhere", "the same, on a known source: draws show", [draws("known")]),
            ("whole decapsulation", "the test by encrypting again (a model): " + read, [probes]),
            ("both secrets", "both secrets in the pair key: " + false, [own_capsule(0), own_capsule(1)]),
            ("key names ends, frame names places", "places in key and frame, on a copied key: " + false, [copied_key("out")]),
            ("key names ends, frame names places", "the same: " + lacks, [copied_key("in")]),
            ("own entry, own place", "the own entry with its place, on a copied key: " + lacks, [stands_in(0)]),
            ("own place", "the own place, on a copied key: " + lacks, [stands_in(1)]),
            ("own place", "the own place: two ends of a party with one name", [both_places]),
            ("direction", "the direction: " + false, [reflect]),
            ("name in frames", "the name in a frame: " + false, [other_session, from_the_run]),
            ("own value", "the own value: " + false, [again("join"), old_run]),
            ("value is spent", "the join spends the value: " + false, [again("join")]),
            ("kind of value", "the kind of a value: a session opens on the start of a run", [wrong_kind]),
            ("description in name", "the description in the name: " + false, [split_threshold, split_set]),
            ("places", "the test on places: two ends of a party with one name", [place_twice]),
            ("distinct entries, own entry", "the tests on entries: two ends of a party with one name", [two_places("a name")]),
            ("distinct entries, own entry, place in draws", "the same with the place in draws: draws repeat", [two_places("a draw repeats or shows")]),
            ("run in name", "the run in the name: one name on two runs", [two_records]),
            ("run in name, run in key, run in frames", "the run in name, key and frame: " + false, [lambda n: two_records(n) and "not as sent" in n.bad]),
            ("name in frames, run in key, run in frames", "names, on an entry in a second list: " + false, [second_list]),
            ("count in frames", "the count in a frame: " + false, [again("twice"), order("skip")]),
            ("own count", "the own count: " + false, [again("twice"), order("skip")]),
            ("count rises at a send", "the count rises at a send: " + false, [order("skip")]),
            ("only a pass raises the count", "only a pass raises the count: " + false, [order("junk")]),
            ("tag", "the tag: " + false, [flip]),
            ("pad reads tag, count in frames", "tag and count in the pad: the sum of two bodies shows", [two_bodies]),
            ("keys from the record", "keys from the record: " + read, [named_keys]),
            ("member", "the sender takes part: an outsider speaks", [outsider]),
            ("receiver takes part", "the receiver takes part: an outsider reads", [outside]),
            ("only records return", "only records return: " + false, [again("restart")]),
            ("an end is final", "an end is final: " + false, [again("end")]),
            ("seed apart, hedge", "seed apart and hedge, on known bytes behind the value: draws show", [draws("known values")]),
            ("seed apart, hedge, value is hashed", "seed apart, hedge and the hash of the value: draws show", [draws("good")]),
            ("hedge", "the hedge, on a known source: draws show", [draws("known")]),
            ("name in draws", "the name in draws, on a known source: draws repeat", [draws("known")]),
            ("label once", "a label serves once: a draw repeats", [draws("good", True), draws("known", True)]),
            ("value is hashed", "outside the theorem, the value is hashed: a source that gives the lasting seed again shows bodies", [old_bytes]),
            ("key of the run apart", "outside the theorem, the key of the run apart: a record that is read later opens the run", [read_later("run")]),
            ("seed apart", "outside the theorem, the seed apart, on known bytes behind the value: a record that is read later shows draws", [read_later("draw", "known values")]),
            ("seed apart, value is hashed", "outside the theorem, the seed apart and the hash of the value: the same", [read_later("draw")]),
            ("pad reads tag", "outside the theorem, the tag in the pad: two copies show the sum of two bodies", [copies]))
    idle = (("key names ends", "places and entries in the key alone", [copied_key("out"), copied_key("in")]),
            ("frame names places", "places in the frame alone", [copied_key("out"), copied_key("in")]),
            ("run in key", "the run in the key alone", [two_records, second_list]),
            ("run in frames", "the run in the frame alone", [two_records, second_list]), ("capsules in key", "capsules in the key", [own_capsule(0), own_capsule(1), copied_key("in")]),
            ("pad reads tag", "the tag in the pad alone, with no copy", [two_bodies, flip]), ("seed apart", "the seed apart alone, on a good source or with no later read", [draws("good"), read_later("draw"), draws("known values")]),
            ("hedge", "the hedge alone, on secret seeds", [draws("good"), draws("known values")]),
            ("seed apart, hedge", "seed apart and hedge, on a good source", [draws("good")]), ("seed apart, value is hashed", "seed apart and the hash of the value, with no later read", [draws("good")]),
            ("hedge, value is hashed", "hedge and the hash of the value, on a good source", [draws("good")]), ("value is hashed", "the hash of the value alone, on a good source", [draws("good"), read_later("draw")]),
            ("place in draws", "the place in draws", [draws("good"), draws("known")]), ("distinct entries", "distinct entries alone", [odd_list("twice"), two_places("a name")]),
            ("own entry", "the own entry alone", [odd_list("absent"), two_places("a name"), stands_in(0)]), ("form of key", "the form of a key", [odd_list("form")]),
            ("one for each place", "one value and capsule for each place", [short_join]))
    controls(check, rows, idle, [honest(k, s) for k in ("hhh", "hhc", "hhhcc", "hchhh") for s in ("good", "known")], Chan)
    for what, text in (("seed", "a later read of the lasting seed opens the recorded run and session and speaks as a partner, and shows no draw"), ("record", "a later read of a record opens the recorded session alone and speaks in it, and shows no draw"),
                       ("copy", "a copy draws the same stream and makes the same frame on an equal string"), ("value", "a value that repeats lets the relay repeat the name, and a recorded frame passes again"),
                       ("capsule", "a false capsule shuts a pair for its run, with no refusal at the join, and for a session on a record that was stored with no frame")):
        check("limit, no rule of a play dropped: %s; not so without the move" % text, limit(what, True) and not limit(what, False))
    a, b, c = terms(25, 128, 64)
    check("control: 600 links give 9.3 and -165, as the file on Gyre's links prints", math.ceil(10 * a) == 93 and math.ceil(b) == -165)
    for N in (3, 5, 25):
        print("     N = %d: 2^%.2f terms of ML-KEM, failures 2^%.2f, hash terms 2^%.2f at 2^128 calls and 2^64 starts" % ((N,) + terms(N, 128, 64)))
    print("     bytes at N = 25: entry 1600, list %d, a run sends %d and receives %d, a session sends 64, a frame 32 more, the record holds %d, the party 64" % (25 * 1600, 64 + 24 * 1568, 24 * (64 + 1568), 64 + 32 + 2 + 24 * 32))
    print("     signed form: key and capsule %d bytes each, %d for a party, %d in the list for a party, %d + %d terms" % (1568 + 4627, 24 * (1568 + 4627), 2592, 25, 300))
    print("%d of %d checks hold" % (sum(ok), len(ok)))
    sys.exit(0 if all(ok) else 1)
