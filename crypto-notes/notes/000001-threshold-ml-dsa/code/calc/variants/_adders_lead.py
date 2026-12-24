"""Parts of helped_adders_inputs.py: the ideal parts of the base and the coordinator, which relays and keeps all messages."""
from _adders_node import *


def shares(v, h, j, *seed):
    v = np.asarray(v, np.int64)
    return (v + sum(vals(v.size, d, *seed).reshape(v.shape) * pow(j + 1, d, Q) % Q for d in range(1, h + 1))) % Q


class World(Net):
    ring, period, rowof, voids = SMALL, 1024, None, ()

    def __init__(n, seed=0, drop=()):
        Net.__init__(n, seed, drop)
        n.root, n.box, n.told, n.open, n.bad, n.keyof = n.rng.bytes(32), {}, {}, {}, set(), {}

    def pairs(n, name, me, use): return {j: flow(32, n.root, use, name, min(j, me), max(j, me)) for j in range(64)}
    def run_keys(n, name, me): return n.pairs(name, me, "run")

    def base(n, name, me, h):
        """What key generation of the base gives: rho, t, pair keys, a share and a point of the coin."""
        if name not in n.keyof:
            g, rho = gen(n.root, name), flow(32, n.root, "rho", name)
            s1, s2 = g.integers(-4, 5, n.ring.ny), g.integers(-4, 5, n.ring.nw)
            n.keyof[name] = s1, rho, (n.ring.times(rho, s1 % Q) + s2) % Q
        n.s1, rho, t = n.keyof[name]
        return dict(rho=rho, t=t, keys=n.pairs(name, me, "pair"), share=shares(n.s1, h, me, n.root, name), coin=shares(vals(1, n.root, name), h, me, n.root, name, "coin"))

    def joint(n, rid, me, h, count, w):
        """The joint parts of the masks, with voids. A void attempt takes 0."""
        g, void = gen(n.root, rid), np.isin(np.arange(count), n.voids)
        m0, m2 = w.W * g.integers(0, 288 // w.W, (count, n.ring.ny)) * ~void[:, None], w.W2 * g.integers(0, 18 // w.W2, (count, n.ring.nw)) * ~void[:, None]
        return shares(m0, h, me, n.root, rid, 0), shares(m2, h, me, n.root, rid, 1), void

    def verdict(n, rid):
        if rid not in n.told:
            runs = [x for _, x in sorted(n.box[rid].items()) if not x.corrupt]
            n.told[rid] = verdict(n, runs) if len(runs) > runs[0].h else {"same": True, "and": True, "g": True, "exponent": True}      # too few honest helpers: the adversary decides
        return n.told[rid]

    def last(n, rid, me, h):
        """A point of the last list of the folds. Its value is 0 exactly if the ANDs hold."""
        return shares((1 + vals(1, n.root, rid, "gap") % (Q - 1)) * (not n.verdict(rid)["and"]), h, me, n.root, rid, "last")

    def early(n, node, rid):
        run = n.open.get((node.me, rid))
        if run is None or not hasattr(run, "t1"):
            return None
        run.held = getattr(run, "held", set(range(run.p.n)))
        return run

    def restart(n, j): n.nodes[j] = Node(n, *n.nodes[j].stored, n.nodes[j].corrupt, n.nodes[j].count, n.nodes[j].tasks)


def route(rows): return [{i: rows[i][j] for i in range(len(rows)) if i != j} for j in range(len(rows))]
def total(rows): return [xsum(np.stack(x)) if x[0].dtype == np.uint8 else sum(x) % Q for x in zip(*rows)]


class Relay:
    """Steps in order. change(step, inputs) may alter what the parties are handed."""

    def go(b, name, inp):
        if b.change:
            b.change(b, name, inp)
        out = [getattr(x, name)(**m) for x, m in zip(b.p, inp)]
        b.inp.setdefault(name, []).append(inp), b.out.setdefault(name, []).append(out)
        b.alive = all(x is not None for x in out) and name != b.stop
        return out if b.alive else None


class Keygen(Relay):
    def __init__(b, net, M, h, form="plain", bad=None, given=None, change=None, lie=None, stop=None, **more):
        net.bad = set(range(h) if bad is None else bad)
        net.com = com = dict(M=M, h=h, T=h + 1, design="adders", form=form) | more
        task, b.change, b.stop, b.inp, b.out, b.ok = net.rng.bytes(32), change, stop, {}, {}, False
        b.p = [Member(net, j, j in net.bad, com | (given or {}).get(j, {}), task) for j in range(M)]
        [b.p[j].lie.update(lie or {}) for j in net.bad]
        o = b.go("start", [{}] * M)
        for name in ("taken", "coin", "combine", "end", "store"):
            if o is None:
                return
            o = b.go(name, [dict(part=x) for x in route(o)] if name == "taken" else [dict(lists=list(o)) for _ in o] if name in ("coin", "end") else [dict(macs=x) for x in route(o)])
        if o is None:
            return
        r, good = net.ring, tuple(j for j in range(M) if j not in net.bad)[:h + 1]
        S = r.slots(8 * net.s1 % Q, 16 * r.times(b.p[0].helper["rho"], net.s1 % Q) % Q)
        for i in range(M):      # the batch of products, on the points of honest helpers
            sigma = (value([b.p[j].helper["K"][i] for j in good], good, "q") * S % Q).sum(0) % Q
            [x.holder.setdefault("sigma", {}).update({i: shares(sigma, h, x.me, net.root, task, i)}) for x in b.p]
        net.nodes, b.ok = [Node(net, x.helper, x.holder, x.corrupt) for x in b.p], True


class Batch(Relay):
    def __init__(b, net, n=1, signers=None, donors=None, change=None, lie=None, stop=None, tasks=None, **more):
        b.net, b.p, b.change, b.stop, b.inp, b.out, b.ok, b.sums = net, [Run(x) for x in net.nodes], change, stop, {}, {}, False, []
        M = len(b.p)
        for x in b.p:
            x.lie = lie if x.corrupt and lie and x.me == min(net.bad) else {}
        b.task = dict(name=net.rng.bytes(32), n=n, signers=list(range(M) if signers is None else signers), donors=donors or {})
        o = b.go("start", [dict(task=b.task | (tasks or {}).get(j, {}), **more) for j in range(M)])
        o = o and b.go("names", [dict(nonces=o)] * M)
        if o:
            b.rid, b.w = b.p[-1].rid, b.p[-1].w
            net.open.update({(x.me, x.rid): x for x in b.p})
        o = o and b.go("dealt", [dict(part=x) for x in route(o)])
        o = o and b.go("inputs", [dict(lists=list(o)) for _ in o])
        while o and isinstance(o[0], list):
            if len({tuple(y.shape for y in x) if isinstance(x, list) else 0 for x in o}) > 1:
                return
            o = b.go("reply", [dict(sums=x) for x in [total(o)] for _ in o])
        o = o and b.go("echo1", [dict(macs=x, part=y) for x, y in zip(route([m["macs"] for m in o]), route([m["deal"] for m in o]))])
        o = o and b.go("echo2", [dict(macs=x, sums=total([m["sums"] for m in o])) for x in route([m["macs"] for m in o])])
        b.rest(o)

    def rest(b, o):
        for name in ("coin1", "listed", "echo3", "opened", "folds", "last", "done"):
            o = o and b.go(name, [dict(macs=x) for x in route(o)] if isinstance(o[0], dict) and name != "listed" else [dict(lists=list(o)) for _ in o])
        b.ok = bool(o)

    def passed(b): return any(x.passed and not x.corrupt for x in b.p)
    def told(b, kind): return [e for i, o in zip(b.inp["reply"], [b.out["inputs"][0]] + b.out["reply"]) for e in i[-1]["sums"] if e.shape == kind]
    def true(b, f, kind="q"):
        """For the judge of a play only: a value, from the points of honest helpers."""
        js = tuple(x.me for x in b.p if not x.corrupt)[:b.w.h + 1]
        return value([f(b.p[j]) for j in js], js, kind)

    def hand(b, S, groups=(0,), nonces=None, takers=None):
        net, S = b.net, list(S)
        nonces = list(nonces or [net.nodes[j].nonce() for j in S])
        b.req = dict(rid=b.rid, groups=list(groups), S=S, nonces=nonces)
        b.sent = [x.name_signers(**b.req) for x in net.nodes]
        b.lab = label(net.nodes[0], b.rid, list(groups), S, nonces, b.p[0].void)
        b.mac = lambda j: xor_all(m["macs"][j] for a, m in enumerate(b.sent) if a != j and m)
        got = [net.nodes[j].take(lab=b.lab, mac=b.mac(j)) for j in (S if takers is None else takers)]
        return all(got) and [Attempt(b, g, sum(m["rows"][g] for m in b.sent if m) % 32768) for g in groups]


class Attempt:
    """The coordinator's side of one attempt. Each step may be told false values."""

    def __init__(a, b, group, P):
        a.net, a.b, a.S, a.name, a.P, a.g, a.w, a.r = b.net, b, tuple(b.req["S"]), dict(lab=b.lab, group=group), P, b.p[0].g[group], b.w, b.net.ring
        a.rho, a.t = b.p[0].rec["rho"], b.p[0].rec["t"]

    def ask(a, step, **m):
        a.last = {j: getattr(a.net.nodes[j], step)(**a.name, **m) for j in dict.fromkeys(a.S)}
        return None if any(x is None for x in a.last.values()) else list(a.last.values())

    def one(a, msg, approve=True):
        [a.net.nodes[j].approved.add((msg, a.S)) for j in a.S if approve]
        a.msg, o = msg, a.ask("round1", msg=msg)
        a.w1 = o and xsum(np.stack(o))
        return o is not None

    def two(a, w1=None, **more):
        a.w1s = a.w1 if w1 is None else w1
        a.ct = a.r.hash(a.rho, a.t, a.msg, coefficients(a.w, a.w1s))
        a.c, o = more.get("c", a.r.ball(a.ct)), a.ask("round2", w1=a.w1s, **more)
        if o:
            a.psi2, a.psi = (sum(x["psi2"] for x in o) - 16 * a.r.by(a.c, a.t)) % Q, sum(x["psi"] for x in o) % Q if "psi" in o[0] else None
        return o is not None

    def low(a, psi2=None):
        a.told = a.psi2 if psi2 is None else psi2
        o = a.ask("low", psi2=a.told)
        a.vouch = o and "vouch" in o[-1] and a.last
        a.psi = sum(x["psi"] for x in o) % Q if o and all("psi" in x for x in o) else None
        return a.psi is not None

    def three(a, psi=None, psi2=None, fix=None, **more):
        """It gives 8 m + U as the coordinator reads it. fix may replace the seeds that the locks show."""
        p, p2 = a.psi if psi is None else psi, a.psi2 if psi2 is None else psi2
        a.o = o = a.ask("round3", psi=p, psi2=p2, **more)
        if not o:
            return None
        x = a.net.nodes[min(a.net.bad, default=0)]
        d = H("reply", H("attempt", a.name["lab"], a.name["group"], a.msg if forms(x, "chain message") else 0), a.w1s if forms(x, "chain reply") else 0)
        a.d = d = H("reply", H("reply", d, a.told) if x.rec["form"] == "reuse" and forms(x, "low part first") else d, p, p2)
        a.g1, a.g2 = {i: sum(m["one"][i] for m in o) % Q for i in o[0]["one"]}, {i: xsum(np.stack([m["two"][i] for m in o])) for i in o[0]["two"]}
        for i in set(a.S) & a.net.bad:
            a.g1[i], a.g2[i] = seeds(x, a.net.nodes[i].rec["keys"][i], d, i)
        if fix:
            fix(a)
        Y = [mask(x, d, i, a.g1[i], a.g2[i], a.r.ny) for i in dict.fromkeys(a.S)]
        a.m0, a.PP = (sum(m["m0"] for m in o) - sum(y[0] for y in Y)) % Q, (a.P + sum(m["P"] for m in o) - sum(y[1] for y in Y)) % 32768
        return 8 * a.m0 + a.PP - 8 * a.w.c0

    def opened(a): return bool(a.o) and bool((a.m0 < 288).all())

    def finish(a, m8):
        z = (a.psi + a.g - m8) // 8 - G
        hint = fips.high_bits(a.r.approx(a.rho, a.t, a.c, z % Q)) != coefficients(a.w, a.w1s)
        return a.r.verify(a.rho, a.t, a.msg, a.ct, z, hint)

    def sign(a, msg):
        """True or False after a release, and None if the attempt ends before."""
        if not (a.one(msg) and a.two() and (a.psi is not None or a.low())):
            return None
        m8 = a.three()
        return None if m8 is None else a.finish(m8)

    def frees(a, **more): return all([x.free(rid=a.b.rid, group=a.name["group"], vouches={j: v["vouch"][x.me] for j, v in a.last.items() if v and "vouch" in v}, **more) for x in a.net.nodes])
