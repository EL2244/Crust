"""Runs of the toy on the two options of proofs/graupel-quantum.md: key generation with an ideal engine, and resharing by section 8 of specs/graupel-keygen.md and Table C."""
from _quantum_graupel_hosts import *


def turn(k, *fields):
    """Step number k of a run. A message out of order changes nothing, and a refusal ends the run."""
    def mark(f):
        def body(s, **msg):
            if s.at != k:
                raise Refused("base: order")
            try:
                out = f(s, **msg)
            except Refused:
                s.close()
                raise
            s.at = s.at and k + 1
            return out
        body.__name__ = f.__name__
        return step(*fields)(body)
    return mark


def task(net, request, count): return H("task %d" % count if count != BASE and net.on("label") else "task", request)


class Run(Party):
    def __init__(s, host, place):
        super().__init__(host.net, host.name + "/" + place, host.corrupt)
        s.host, s.place, s.at, s.must, s.m = host, place, 1, host.must, {}
        host.runs.append(s)

    def close(s): s.at, s.m = 0, {}

    def coins(s, use, k, view, size=32):
        out = flow(size, "draw", s.m["coin"], s.m["fresh"], s.num, use, k, view)
        s.net.rule((s.m["coin"], s.m["fresh"]), out)
        return out

    def greet(s, peers, ctx):
        made = {b: s.net.encaps(ek, s.coins("capsule", b, ctx)) for b, ek in peers.items()}
        s.m |= dict(nonce=s.coins("nonce", 0, ctx, 64), made=made, ctx=ctx)
        return dict(nonce=s.m["nonce"], cts={b: ct for b, (ct, _) in made.items()})

    def pair(s, nonces, cts, numbers):
        m = s.m
        s.must(form=list(nonces) == numbers and cts.keys() == m["made"].keys(), own_nonce=lambda: nonces[s.num] == m["nonce"])
        for b, (ct, ss) in m.pop("made").items():
            both = (ct, cts[b]) if s.num < b else (cts[b], ct)
            x, y = s.net.F(ss, "pair", s.num, b, m["ctx"], both), s.net.F(s.net.decaps(m["dk"], cts[b]), "pair", b, s.num, m["ctx"], both)
            m["keys"][b] = xor(x, y)
            s.net.rule((x, y), m["keys"][b])

    def tag(s, kind, sender, other, view): return s.net.F(s.m["keys"][other], "echo", s.m["rid"], min(s.num, other), max(s.num, other), kind, sender, view)
    def tags(s, kind, to, view): return {b: s.tag(kind, s.num, b, view) for b in to if b != s.num}
    def hold(s, tags, kind, frm, view): return tags == {b: s.tag(kind, b, b, view) for b in frm if b != s.num}
    def flow_to(s, other, kind, count): return values(s.m["keys"][other], count, s.m["rid"], min(s.num, other), max(s.num, other), kind, s.dealer(other))

    def store(s, share, handle, c, index, numbers, origin):
        m, T, N = s.m, c["T"], len(c["keys"])
        keys = {b - s.base: s.net.F(m["keys"][b], "stored", m["rid"]) for b in numbers if b != s.num}
        rec = dict(share=share, keys=keys, coin=s.net.F(m["hk"], "coin-key", handle), group=(handle, T, N, s.net.pk, H(m["table"])), index=index, com=name(c), order=c["order"], origin=origin,
                   sent=s.tags("stored", numbers, handle), due={b: s.tag("stored", b, b, handle) for b in numbers if b != s.num})
        s.host.write(s.place, rec)
        return dict(tags=rec["sent"])


class Maker(Run):
    """A place in key generation. The first T places upload a mask. The ideal engine opens the key less all masks."""
    base = 0
    def dealer(s, other): return s.m["now"]

    @turn(1, "index")
    def hello(s, index):
        told = s.host.leave.pop(s.place, None)
        s.must(told=told is not None and "make" in told)
        s.host.bound(s.place, None), s.host.note(s.place, name(told["make"]))
        c, s.num = told["make"], index
        dk, hk, fresh, others = s.host.admit(s.place, c, index)
        s.m = dict(others=others, c=c, dk=dk, hk=hk, coin=hk, fresh=fresh, keys={}, table=s.net.table)
        return s.greet({b: ek for b, ek in enumerate(c["keys"], 1) if b != index}, name(c))

    def near(s, j): return [(j + k - 1) % len(s.m["c"]["keys"]) + 1 for k in range(1, s.m["c"]["T"])]

    @turn(2, "nonces", "cts")
    def upload(s, nonces, cts):
        m, T, N = s.m, s.m["c"]["T"], len(s.m["c"]["keys"])
        s.pair(nonces, cts, list(range(1, N + 1)))
        s.host.note(s.place, m["ctx"], s)
        m["rid"], m["now"], out = H("sid", m["ctx"], nonces), s.num, {}
        if s.num <= T:
            s.net.masks[m["rid"], s.num] = mask = values(s.coins("mask", 0, m["rid"]), D)
            f = {0: mask} | {i: s.flow_to(i, "point", D) for i in s.near(s.num)}
            m["own"] = through(f, s.num)
            out = {i: add(through(f, i), s.flow_to(i, "pad", D)) for i in range(1, N + 1) if i not in f and i != s.num}
            s.net.formed |= {(m["rid"], s.num, i): k for i, k in m["keys"].items()}
        return dict(points=out)

    @turn(3, "opened", "points")
    def take(s, opened, points):
        m, share = s.m, opened
        for j in range(1, m["c"]["T"] + 1):
            m["now"] = j
            share = add(share, m["own"] if j == s.num else s.flow_to(j, "point", D) if s.num in s.near(j) else sub(points[j], s.flow_to(j, "pad", D)))
        return s.store(share, H("handle", m["rid"], opened), m["c"], s.num, range(1, len(m["c"]["keys"]) + 1), None)


class Mover(Run):
    def dealer(s, other): return "move"

    def start(s, request, count, c, index):
        told = s.host.leave.pop(s.place, None)
        s.must(told=told is not None and told.get("request") == request)
        old, new, group, S = told["old"], told["new"], told["group"], request["S"]
        s.must(hashes=(request["kid"], request["old"], request["new"]) == (H(group), name(old), name(new)) and group[1:3] == (old["T"], len(old["keys"])),
               R1=rising(S) and len(S) >= old["T"] and set(S) <= set(range(1, len(old["keys"]) + 1)), R2=new["order"] > old["order"], keys_apart=not set(old["keys"]) & set(new["keys"]))
        dk, hk, fresh, others = s.host.admit(s.place, new if s.base else old, index)
        n = told["count"] if count is None else count
        s.need(count_told=count is None, range=BASE <= n <= 8)
        tid = task(s.net, request, n)
        s.news = [NEW + i for i in range(1, len(new["keys"]) + 1)]
        s.m = dict(others=others, told=told, dk=dk, hk=hk, fresh=fresh, n=n, S=S, T=new["T"], keys={}, tid=tid)
        return tid, {NEW + i: ek for i, ek in enumerate(new["keys"], 1)}, {j: old["keys"][j - 1] for j in S}

    @turn(2, "nonces", "cts")
    def join(s, nonces, cts):
        m = s.m
        s.pair(nonces, cts, m["S"] + s.news)
        m["rid"] = H("rid", m["tid"], m["S"], nonces)
        return dict(tags=s.tags("joined", m["S"], m["rid"]))

    def near(s, other):
        """The point of a party below the new threshold."""
        v = s.flow_to(other, "point", D + s.m["n"])
        return v if s.net.on("streams whole") else v[:D + BASE] + [0] * (s.m["n"] - BASE)

    def pad(s, other):
        v = s.flow_to(other, "pad", D + s.m["n"])
        return v if s.net.on("pads whole") else v[:D + BASE] + [0] * (s.m["n"] - BASE)


class Old(Mover):
    base = 0

    @turn(1, "request", "count?")
    def hello(s, request, count=None):
        rec = s.host.disk["share"].get(s.place)
        s.must(share=rec is not None)
        s.num = rec["index"]
        tid, new, _ = s.start(request, count, None, s.num)
        s.must(R1=s.num in request["S"] and H(rec["group"]) == request["kid"] and rec["com"] == request["old"])
        s.m |= dict(coin=rec["coin"], share=rec["share"], keys={j: k for j, k in rec["keys"].items() if j in request["S"]}, shift=[0] * D)
        return s.greet(new, tid)

    def blinds(s):
        m, n = s.m, s.net
        draw = lambda k, width: (int.from_bytes(s.coins("blinds", k, m["rid"], 16), "little") % (2 * width + 1) - width) % Q
        out = [draw(k, BLIND if k < BASE or n.on("law") else 16) for k in range(m["n"])]
        return out if n.on("own draws") else [b if k < BASE else out[k % BASE] if n.how == "again" else 0 for k, b in enumerate(out)]

    @turn(3, "tags")
    def deal(s, tags):
        m = s.m
        s.must(joined=s.hold(tags, "joined", m["S"] + s.news, m["rid"]))
        w = lagrange(m["S"], s.num, 0)
        f = {0: add([w * x % Q for x in m["share"]], m["shift"]) + s.blinds()} | {i: s.near(NEW + i) for i in range(1, m["T"])}
        out = dict(tags=s.tags("dealt", s.news, m["rid"]), points={b: add(through(f, b - NEW), s.pad(b)) for b in s.news if b - NEW >= m["T"]})
        s.net.formed |= {(m["rid"], s.num, b): m["keys"][b] for b in s.news}
        s.close()
        return out


class New(Mover):
    base = NEW

    @turn(1, "request", "index", "table", "count?")
    def hello(s, request, index, table, count=None):
        s.num = NEW + index
        tid, new, old = s.start(request, count, None, index)
        s.host.bound(s.place, key_of(s.m["told"]["group"]))
        s.must(no_share=s.place not in s.host.disk["share"], table=H(table) == s.m["told"]["group"][4])
        s.m |= dict(coin=s.m["hk"], table=table)
        return s.greet({b: ek for b, ek in (old | new).items() if b != s.num}, tid)

    @turn(3, "tags", "points")
    def add(s, tags, points):
        m, far = s.m, s.num - NEW >= s.m["T"]
        s.must(dealt=s.hold(tags, "dealt", m["S"], m["rid"]), form=list(points) == (m["S"] if far else []) and all(0 <= x < Q for v in points.values() for x in v))
        s.need(count_of_a_point=all(len(v) == D + m["n"] for v in points.values()))
        got = [[(x - y) % Q for x, y in zip(points[j], s.pad(j))] if far else s.near(j) for j in m["S"]]
        m["point"] = [sum(v[k] for v in got if k < len(v)) % Q for k in range(D + m["n"])]
        m["bytes"] = s.coins("weights", 0, m["rid"], 64)
        return dict(fresh=m["bytes"])

    @turn(4, "fresh")
    def weigh(s, fresh):
        m = s.m
        s.must(form=list(fresh) == s.news and all(len(x) == 64 for x in fresh.values()), own_bytes=s.corrupt or fresh[s.num] == m["bytes"])
        m["view"], m["w"] = H("view", m["rid"], fresh), s.net.weights(m["rid"], fresh, m["n"])
        return dict(tags=s.tags("weights", s.news, m["view"]))

    @turn(5, "tags")
    def list(s, tags):
        m, n = s.m, s.net
        s.must(weights=s.hold(tags, "weights", s.news, m["view"]))
        bl = m["point"][D:]
        if not n.on("own blind"):
            bl = [b if k < BASE else bl[k % BASE] if n.how == "again" else 0 for k, b in enumerate(bl)]
        m["list"] = add(inner(m["w"], phases(m["table"], m["point"][:D])), bl)
        return dict(list=m["list"])

    @turn(6, "lists")
    def test(s, lists):
        m, cut = s.m, lambda a, b: {x - NEW: v[a:b] for x, v in lists.items()}
        own = lambda a, b: lists[s.num][a:b] == m["list"][a:b]
        first = lambda p: {x: p[x] for x in range(1, m["T"] + 1)}
        fits = lambda p: all(y == z for x, v in p.items() for y, z in zip(through(first(p), x), v))
        short = lambda p: all(abs(centred(x)) < CAP for x in through(first(p), 0))
        s.must(form=list(lists) == s.news and all(min(BASE, m["n"]) <= len(v) and all(0 <= x < Q for x in v) for v in lists.values()))
        s.need(count_of_a_list=all(len(v) == m["n"] for v in lists.values()))
        s.must(R3=lambda: own(0, BASE), R4=lambda: fits(cut(0, BASE)), R5=lambda: short(cut(0, BASE)))
        s.need(R3_whole=lambda: own(BASE, None), R4_whole=lambda: fits(cut(BASE, None)), R5_whole=lambda: short(cut(BASE, None)))
        handle = H("handle", m["view"], lists if s.net.on("handle whole") else cut(0, BASE))
        return s.store(m["point"][:D], handle, m["told"]["new"], s.num - NEW, s.news, m["told"]["group"][0])
