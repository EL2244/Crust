"""The coordinator and the adversary's tools for quantum_graupel_inputs.py. They read messages, corrupt parties and the disks that a play reads later."""
from _quantum_graupel_runs import *

keep = lambda stage, x: x


class Operator(Party):
    """The operator of one host, with one step of the base (Table B of proofs/graupel-keygen.md). Its ledger holds the naming under which each key was drawn, and the committee that lists it."""

    def __init__(s, net, name, corrupt):
        super().__init__(net, name, corrupt)
        s.drawn, s.listed = {}, {}

    @step("naming", "c", "index")
    def confirm(s, naming, c, index):
        ek = c["keys"][index - 1]
        s.need(confirmation=(c["T"], c["order"], len(c["keys"])) == (naming["T"], naming["order"], len(naming["hosts"])) and s.drawn.get(ek) == naming and s.listed.get(ek, name(c)) == name(c))
        s.listed[ek] = name(c)
        return {}


class World:
    def __init__(w, n, form="seed", bad=""):
        w.n, w.form, w.bad, w.hosts, w.ops, w.dealt, w.loot, w.order = n, form, bad, {}, {}, [], {}, -1

    def host(w, x): return w.hosts.setdefault(x, None) or w.hosts.__setitem__(x, Host(w.n, x, x in w.bad, w.form if w.form != "mixed" else ("seed", "keys", "apart")[ord(x) % 3])) or w.hosts[x]

    def committee(w, T, hosts, kind="move", draw=lambda h, **word: h.draw(**word), order=None):
        """Each host draws a place and shows its key. None if a place shows no key."""
        w.order += order is None
        order = w.order if order is None else order
        seats, key = [(w.host(x), "%d:%d" % (order, i)) for i, x in enumerate(hosts, 1)], dict(key=(w.n.pk, H(w.n.table))) if kind == "move" else {}
        shown = [draw(h, place=p, kind=kind, order=order, **key) is not None and h.show(place=p) for h, p in seats]
        naming = dict(kind=kind, T=T, order=order, hosts=hosts)
        [w.ops.setdefault(x, Operator(w.n, x, x in w.bad)).drawn.update({m["ek"]: naming}) for x, m in zip(hosts, shown) if m]
        return all(shown) and dict(c=dict(T=T, order=order, keys=[m["ek"] for m in shown]), seats=seats, naming=naming)

    def confirmed(w, com):
        """The operator named for each line confirms it. Words between operators are ideal. A play that does not call this lets operators speak with no test."""
        return all([w.ops[x].confirm(naming=com["naming"], c=com["c"], index=i) is not None for i, x in enumerate(com["naming"]["hosts"], 1)])

    def word(w, old, new, S, count=WIDE):
        """What the operators tell for one resharing."""
        return dict(request=dict(kid=H(old["group"]), old=name(old["c"]), new=name(new["c"]), S=list(S)), old=old["c"], new=new["c"], group=old["group"], count=count)

    def route(w, hello):
        w.n.show(hello)
        return {b: dict(nonces={a: m["nonce"] for a, m in hello.items()}, cts={a: m["cts"][b] for a, m in hello.items() if b in m["cts"]}) for b in hello}

    def marks(w, com, base, tags):
        w.n.show(tags)
        for b, (h, p) in enumerate(com["seats"], base + 1):
            if len(tags) == len(com["seats"]):
                h.finish(place=p, tags={a: m["tags"][b] for a, m in tags.items() if a != b})

    def begin(w, com):
        [h.tell(place=p, what=dict(make=com["c"])) for h, p in com["seats"]]
        P = {i: Maker(h, p) for i, (h, p) in enumerate(com["seats"], 1)}
        return P, {i: r.hello(index=i) for i, r in P.items()}

    def make(w, com, withhold=(), begun=None):
        c, n = com["c"], w.n
        P, hello = begun or w.begin(com)
        if not all(hello.values()):
            return None
        up = {i: P[i].upload(**m) for i, m in w.route(hello).items()}
        if not all(up.values()):
            return None
        rid = H("sid", name(c), {a: m["nonce"] for a, m in hello.items()})
        opened = n.ok
        for j in range(1, c["T"] + 1):
            opened = sub(opened, n.masks.pop((rid, j)))  # the ideal engine
        w.dealt.append(dict(rid=rid, T=c["T"], base=0, plus=[x % Q for x in opened], sent={j: up[j]["points"] for j in range(1, c["T"] + 1)}))
        tags = {i: r.take(opened=[x % Q for x in opened], points={j: m["points"][i] for j, m in up.items() if i in m["points"]}) for i, r in P.items() if i not in withhold}
        w.marks(com, 0, tags)
        com["group"] = next(h.disk["share"][p]["group"] for h, p in com["seats"] if p in h.disk["share"])
        return com

    def move(w, old, new, S=(1, 2), count=WIDE, told={}, extra={}, tap=keep, stop=False, words=True):
        """One resharing. tap may change each stage. With stop the coordinator keeps the lists, and with no words honest hosts are told nothing new. It gives the lists and the fresh bytes, or None."""
        n, req = w.n, w.word(old, new, S)["request"]
        P = {j: Old(*old["seats"][j - 1]) for j in S} | {NEW + i: New(*x) for i, x in enumerate(new["seats"], 1)}
        news, w.P = [b for b in P if b > NEW], P
        for b, r in P.items():
            if words or r.corrupt:
                r.host.tell(place=r.place, what=w.word(old, new, S, told.get(b, count)))
        hello = {b: r.hello(request=req, **extra, **(dict(index=b - NEW, table=n.table) if b > NEW else {})) for b, r in P.items()}
        if not all(hello.values()):
            return None
        joined = n.show({b: P[b].join(**m) for b, m in w.route(hello).items()})
        if not all(m is not None for m in joined.values()):
            return None
        if tap("joined", P) is None:
            return None
        dealt = n.show({j: P[j].deal(tags={a: m["tags"][j] for a, m in joined.items() if a != j}) for j in S})
        if not all(dealt.values()):
            return None
        rid = H("rid", task(n, req, extra.get("count", count)), list(S), {a: m["nonce"] for a, m in hello.items()})
        w.dealt.append(dict(rid=rid, T=new["c"]["T"], base=NEW, plus=[0] * D, sent={j: dealt[j]["points"] for j in S}))
        points = tap("points", {b: {j: m["points"][b] for j, m in dealt.items() if b in m["points"]} for b in news})
        fresh = {b: P[b].add(tags={j: m["tags"][b] for j, m in dealt.items()}, points=points[b]) for b in news}
        if not all(fresh.values()):
            return None
        fresh = tap("fresh", (rid, {b: m["fresh"] for b, m in fresh.items()}))[1]
        tags = {b: P[b].weigh(fresh=fresh) for b in news}
        lists = all(tags.values()) and {b: P[b].list(tags={a: m["tags"][b] for a, m in tags.items() if a != b}) for b in news}
        if not lists or not all(lists.values()):
            return None
        out = dict(rid=rid, fresh=fresh, lists={b: m["list"] for b, m in lists.items()}, sent={j: m["points"] for j, m in dealt.items()}, mine={b: dict(r.m) for b, r in P.items() if r.corrupt and b > NEW})
        if stop:
            [r.close() for r in P.values()]
            return out
        replies = tap("lists", {b: wire(out["lists"]) for b in news})
        tags = {b: m for b in news for m in [P[b].test(lists=replies[b])] if m}
        w.marks(new, NEW, tags)
        new["group"] = next((h.disk["share"][p]["group"] for h, p in new["seats"] if p in h.disk["share"]), None)
        return out

    def shares(w, com, who=lambda h: True): return {i: h.disk["share"][p]["share"] for i, (h, p) in enumerate(com["seats"], 1) if who(h) and p in h.disk["share"]}
    def marked(w, com): return all(h.corrupt or h.disk["mark"].get(p) for h, p in com["seats"])
    def opens(w, points, T): return len(points) >= T and [centred(x) for x in through(dict(list(points.items())[:T]), 0)] == w.n.ok

    def file(w, com, but=""):
        """The ideal signer gives a key file if T marked or corrupt places hold shares that open the key. All hosts get it but those named."""
        n, fit = w.n, {i: v for i, v in w.shares(com).items() if com["seats"][i - 1][0].corrupt or com["seats"][i - 1][0].disk["mark"].get(com["seats"][i - 1][1])}
        if not w.opens(fit, com["c"]["T"]):
            return False
        order, report = com["c"]["order"], (name(com["c"]), com["group"])
        [h.take_file(order=order, report=report, sig=n.sign(n.sk, order, report)) for h in w.hosts.values() if not h.corrupt and h.name not in but]
        return True

    def read(w, hosts):
        """The disks of these hosts and the memory of their open runs. A reader expands each seed that it finds."""
        for h in map(w.host, hosts):
            w.n.show([h.disk, [r.m for r in h.runs]])
            [w.n.expand(*x) for x in h.disk["beside"].values()]
            for rec in h.disk["share"].values():
                w.loot.setdefault((rec["group"][0], rec["group"][1]), {})[rec["index"]] = rec["share"]

    def opened(w):
        """True if T shares of one sharing, or the points of all dealers of one recorded dealing, give the key."""
        w.read(x for x in w.hosts if w.hosts[x].corrupt)
        known = w.n.close()
        for d in w.dealt:
            total = d["plus"]
            for j, sent in d["sent"].items():
                s = lambda k, b, kind: values(k, D, d["rid"], min(j, b), max(j, b), kind, "move" if d["base"] else j)
                pts = {b - d["base"]: sub(sent[b][:D], s(k, b, "pad")) if b in sent else s(k, b, "point") for (r, a, b), k in w.n.formed.items() if (r, a) == (d["rid"], j) and k in known}
                total = total and len(pts) >= d["T"] and add(total, through(dict(list(pts.items())[:d["T"]]), 0))
            if total and [centred(x) for x in total] == w.n.ok:
                return True
        return any(w.opens(p, T) for (_, T), p in w.loot.items())


def solve(n, eqs):
    """Each pair (weights, value) claims an exact value of the weighted phases of the zero rows. Elimination modulo the large prime gives the key or fails."""
    cols = [cat(mul(c, [int(t == u) for u in range(D)]) for c in n.table["ct1"]) for t in range(D)]
    eqs = [([int(x) for x in wt], v) for wt, v in eqs]
    rows = [[x % BIG for x in inner(cols, wt)] + [(v - inner([wt], cat(n.table["ct0"]))[0]) % BIG] for wt, v in eqs]
    for c in range(D):
        p = next((r for r in range(c, len(rows)) if rows[r][c]), None)
        if p is None:
            return False
        rows[c], rows[p] = rows[p], rows[c]
        inv = pow(rows[c][c], -1, BIG)
        rows[c] = [x * inv % BIG for x in rows[c]]
        rows = [r if i == c else [(x - r[c] * y) % BIG for x, y in zip(r, rows[c])] for i, r in enumerate(rows)]
    return [centred(rows[c][D], BIG) for c in range(D)] == n.ok
