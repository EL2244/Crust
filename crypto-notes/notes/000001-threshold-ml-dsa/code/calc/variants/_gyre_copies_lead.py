"""The coordinator of gyre_copies_inputs.py. It relays, keeps all messages and stores a copy of chosen parties after each step."""
from _gyre_copies_keys import *

STEPS = ["start", "names", "dealt", "reply0", "reply1", "reply2", "echo1", "echo2", "coin1", "folded1", "echo3", "coin2", "folded2", "echo4", "coin3", "echo5", "last", "done"]


class World(Net):
    def __init__(n, seed=0, drop=()):
        Net.__init__(n, seed, drop)
        n.seen = {}

    def committee(n, M, h, k, T, N, setting, form, e0, bad):
        """bad holds the numbers of corrupt parties."""
        n.lasting = [n.pair("kem") for _ in range(M + N * (setting == "B"))]
        n.bad, n.com = set(bad), dict(M=M, h=h, k=k, T=T, N=N, setting=setting, form=form, e0=e0, eks=[x[1] for x in n.lasting])
        return n.com

    def born(n, *a):
        """An ideal key generation, for plays on batches, hand-offs and signing."""
        com = n.committee(*a)
        off, T = com["M"] * (com["setting"] == "B"), com["T"]
        P, many = n.rng.integers(0, Q, (T, NC)), len(com["eks"])
        pair = {(i, j): n.rng.bytes(32) for i in range(many) for j in range(i, many)}
        n.key = P[0]
        rec = lambda p, me: dict(com, kid=b"kid", t=int(mix(A_ROW, n.key)), off=off, me=me, keys={j: pair[min(p, j), max(p, j)] for j in range(many)}, share=mix([pow(me + 1, d, Q) for d in range(T)], P))
        n.serve([rec(j, j) for j in range(com["M"])], [rec(off + i, i) for i in range(com["N"])])

    def serve(n, helpers, holders):
        n.hrec, off = helpers, helpers[0]["off"]
        n.sg = [Signer(n, r, off + r["me"] in n.bad) for r in holders]

    def restart(n, i): n.sg[i] = Signer(n, n.sg[i].rec, n.sg[i].corrupt, n.sg[i].count)

    def opens(n, m, i, bad, among=None):
        """What the adversary reads of a message of helper i, from tags that were sent and keys of corrupt helpers."""
        if m is None or "clear" in m:
            return m and m["clear"]
        peers = among or list(m["tags"])
        tags = [tag(n, bad[j], j, i, m["node"]) if j in bad else n.seen.get((m["node"], j, i), m["tags"][j]) for j in peers]
        raw = xor(m["sealed"], flow(len(m["sealed"]), "G", m["node"], i, xor_all(tags)))
        return pickle.loads(raw[4:]) if raw[:4] == b"open" else None


class Batch:
    """An honest relay up to the step stop. change(step, inputs) may alter what the helpers are handed."""

    def __init__(b, net, groups=1, named=None, p=None, watch=(), change=None, stop="done", task=None, seeds=None):
        b.net, b.n, b.named, b.task = net, groups, named, task or net.rng.bytes(32)
        b.seeds = seeds or [net.rng.bytes(32) for _ in net.hrec]
        b.p = p or [Helper(net, r, r["me"] in net.bad, b.task, groups, b.seeds[r["me"]]) for r in net.hrec]
        b.M, b.k, b.inp, b.out, b.snap, b.ok = len(b.p), b.p[0].k, {}, {}, {}, False
        last = None
        for name in STEPS[:STEPS.index(stop) + 1] if stop else ():
            b.inp[name] = b.relay(name, last)
            if b.inp[name] is None:
                return
            if change:
                change(name, b.inp[name])
            last = b.out[name] = [b.call(x, name, b.inp[name][x.me]) for x in b.p]
            b.snap[name] = {j: twin(b.p[j]) for j in watch}
            if any(x is None for x in last):
                return
        b.ok = True

    @staticmethod
    def call(x, name, msg): return getattr(x, name.rstrip("012") if name.startswith("reply") else name)(**msg)

    def bad(b, i): return {j: b.p[j].keys[i] for j in range(b.M) if b.p[j].corrupt and j != i}
    def read(b, m, i, **kw): return b.net.opens(m, i, b.bad(i), **kw)
    def route(b, rows): return [{i: rows[i][j] for i in range(b.M) if i != j} for j in range(b.M)]

    def dealing(b, rows):
        parts = b.route(rows)
        return [dict(part=x, digests=[H("part", y) for y in parts]) for x in parts]

    def relay(b, name, last):
        if name == "start":
            return [dict(named=b.named) if b.named else {}] * b.M
        if name == "names":
            return [dict(nonces=last)] * b.M
        if name == "dealt":
            return b.dealing(last)
        if name.startswith(("reply", "folded")):
            rows = [b.read(m, i) for i, m in enumerate(last)]
            if any(x is None for x in rows) or len({len(x) for x in rows}) > 1:
                return None
            return [dict(slots=lanes(rows, b.k), **(dict(round=int(name[-1])) if name.startswith("reply") else {})) for _ in b.p]
        if name == "echo1":
            rows = [b.read(m["deal"], i) for i, m in enumerate(last)]
            return None if any(x is None for x in rows) else [dict(x, macs=y) for x, y in zip(b.dealing(rows), b.route([m["macs"] for m in last]))]
        return [dict(lists=list(last)) for _ in b.p] if name.startswith("coin") or name == "last" else [dict(macs=x) for x in b.route(last)]

    def again(b, j, groups=None, named=None, upto="done"):
        """Helper j starts anew on its old draw, and the network replays what it was handed."""
        x = Helper(b.net, b.net.hrec[j], False, b.task, groups or b.n, b.seeds[j])
        for name in STEPS[:STEPS.index(upto) + 1]:
            out = b.call(x, name, dict(named=named) if name == "start" and named else b.inp[name][j])
            if out is None:
                break
        return x, out

    def hand(b, S, senders, groups=(0,), nonces=None, who=None, **more):
        """A hand-off. who names the processes that send in place of the first ones. It gives the label and the coordinator's shares."""
        net, p = b.net, [(who or {}).get(x.me, x) for x in b.p]
        req = dict(groups=list(groups), S=list(S), nonces=list(nonces or [net.sg[j].nonce(net.rng.bytes(32)) for j in S]), senders=list(senders), **more)
        b.req, A = req, tuple(sorted(set(senders)))
        b.sent = {a: p[a].hand(req=req) for a in A}
        mac = lambda j: xor_all((b.sent[a] or dict(macs={j: bytes(32)}))["macs"][j] for a in senders)
        labs = [net.sg[j].take(req=req, rid=b.p[0].rid, pub=b.p[0].void, mac=mac(j)) for j in S]
        if None in labs:
            return None
        pts = lambda g: np.array([b.sent[a]["vals"][g] if b.sent[a] else np.zeros(NC + 1, np.int64) for a in A])
        return labs[0], tuple(S), {(g, l): mix(lag(tuple(a + 1 for a in A), slots(b.k)[l]), pts(g)) for g in groups for l in range(b.k)}


def sign(net, got, msg=b"approved", group=0, lane=0, approve=True):
    """Two rounds. It gives the challenge and the opened response."""
    if not got:
        return None
    lab, S, mine = got
    [net.sg[j].approved.add(msg) for j in S if approve]
    one = [net.sg[j].round1(lab=lab, group=group, lane=lane, msg=msg) for j in S]
    if any(x is None for x in one):
        return None
    E = arr(sum(one) + mine[group, lane][NC:])
    two = [net.sg[j].round2(lab=lab, group=group, lane=lane, E=E) for j in S]
    net.E, net.two = E, dict(zip(S, two))
    return None if any(x is None for x in two) else (challenge(net.sg[0].rec["t"], msg, E), arr(sum(two) + mine[group, lane][:NC]))


class Keygen:
    """An honest relay of key generation. given[p] changes the committee that the caller of party p gives. The parties in again repeat their draws of the run old, on its task."""

    def __init__(g, net, given=None, change=None, watch=(), stop=None, old=None, again=()):
        com, g.net, g.task, g.snap, g.inp, g.ok = net.com, net, old.task if old else net.rng.bytes(32), {}, {}, False
        g.m = [Member(net, p, net.lasting[p][0], dict(com, **(given or {}).get(p, {})), p in net.bad, g.task, old.m[p].fresh if p in again else net.rng.bytes(32)) for p in range(len(com["eks"]))]
        M, many = com["M"], range(len(g.m))
        route = lambda rows, f, who=many: [{i: rows[i][f][j] for i in who if i != j} for j in many]

        def go(name, inp, who):
            if change:
                change(g, name, inp)
            g.inp[name], out = inp, [getattr(g.m[p], name)(**inp[p]) for p in who]
            g.snap[name] = {j: twin(g.m[j]) for j in watch}
            return None if any(x is None for x in out) or name == stop else out
        if not (a := go("link1", [{}] * len(many), many)):
            return
        g.one = a
        if not (a := go("link2", [dict(eks={i: a[i]["ek"] for i in many if i != j}, cts=c) for j, c in enumerate(route(a, "cts"))], many)):
            return
        if not (a := go("link3", [dict(cts=x, macs=y) for x, y in zip(route(a, "cts"), route(a, "macs"))], many)):
            return
        if not (a := go("named", [dict(nonces=a) for _ in many], many)):
            return
        macs, eng = route(a, "macs"), [x.eng for x in g.m[:M]]
        net.hrec, g.macs = [x.rec for x in eng], macs
        g.b = b = Batch(net, p=eng, stop=None)
        b.inp["dealt"] = b.dealing([x["deal"] for x in a[:M]])
        b.out["dealt"] = go("dealt", [dict(x, macs=y) for x, y in zip(b.inp["dealt"], macs)], range(M))
        if not b.out["dealt"]:
            return
        for name in STEPS[3:]:
            last = b.out[STEPS[STEPS.index(name) - 1]]
            if any(x is None for x in last) or (inp := b.relay(name, last)) is None:
                return
            b.inp[name], b.out[name] = inp, [b.call(x, name, inp[x.me]) for x in eng]
        if not all(x.passed for x in eng) or not (a := go("open", [{}] * M, range(M))):
            return
        net.key = lanes([x.out[0][:NC] for x in eng], 1)[:, 0]
        rows = [b.read(m, i) for i, m in enumerate(a)]
        if None in rows or not (a := go("opened", [dict(lists=[r["pt"] for r in rows], macs={i: rows[i]["macs"][j] for i in range(M) if i != j}) for j in range(M)], range(M))):
            return
        g.hand = [b.read(m["hand"], i) for i, m in enumerate(a)] if "hand" in a[0] else None
        if not go("close", [dict(macs={i: a[i]["echo"][j] for i in range(M) if i != j}) for j in range(M)], range(M)):
            return
        if g.hand and not go("hold", [None] * M + [dict(macs=macs[p], t=g.m[0].t, dg=g.m[0].dg, rows={a: g.hand[a][p - M] for a in range(M)}) for p in many[M:]], many[M:]):
            return
        net.serve([x.stored for x in g.m[:M]], [x.stored for x in g.m[-com["N"]:]])
        g.ok = True

