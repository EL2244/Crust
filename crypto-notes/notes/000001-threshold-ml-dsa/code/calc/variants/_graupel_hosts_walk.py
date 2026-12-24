"""Random walks for graupel_hosts_inputs.py. They pick acts, subsets, cut writes and restarts within the bounds, and test the claims after each act."""
from _graupel_hosts_more import *

CUTS = [("table", "tail"), ("bind", "before"), ("tags", "before"), ("share", "tail"), ("share", "hole"), ("share", "before"), ("mark", "tail"), ("note", "before"), ("file", "before"), ("file", "after"),
        ("wipe keys", 1), ("wipe share", 1), ("wipe tags", 1)]


def one(seed, drop, acts, count):
    w = World(seed, drop)
    r = np.random.default_rng(seed + 999)
    pick = lambda xs: xs[int(r.integers(len(xs)))]
    some = lambda xs, least=0: sorted(int(x) for x in r.choice(list(xs), int(r.integers(least, len(list(xs)) + 1)), replace=False))
    T, N = pick([(2, 3), (2, 4), (3, 4)])
    a = Com(w, ops(w, "abcd"[:N], "a"[:int(r.integers(2))]), T, 0)
    k = Keygen(a).mask().upload().store(sorted(set(some(a.all(), T)) | {N}))
    key, coms, runs, files, origin = a.key, [a], [k], [], {kid(a.gk): ZERO}
    held = [a]

    def name():
        T, N = pick([(2, 3), (2, 4), (3, 4)])
        old = [o for o in w.ops.values() if o.host.up]
        who = [old[i] for i in some(range(len(old)))[:int(r.integers(N))]]
        who = [o for o in who if not o.corrupt] + [o for o in who if o.corrupt][:T - 1]
        tag, room = "n%d" % len(w.ops), T - 1 - sum(o.corrupt for o in who)
        new = [tag + str(i) for i in range(N - len(who))]
        who += ops(w, new, new[:int(r.integers(room + 1))])
        coms.append(Com(w, [who[i] for i in r.permutation(N)], T, coms[-1].d["order"] + 1, pick(held)))

    def begin():
        src, dst = pick(held), coms[-1] if r.random() < .8 else pick(coms)
        m = Move(src, other(dst, src.gk), some(src.all(), src.d["T"])).start()
        if r.random() < .85:
            runs.append(m.add())

    def store():
        m = runs[-1] if r.random() < .7 else pick(runs)
        c = m.c if m is k else m.b
        m.store(some(c.all(), 1))
        if m.tags and kid(c.gk) not in origin:
            origin[kid(c.gk)] = m.a.gk["handle"]
            held.append(c)

    def mark():
        c = held[-1] if r.random() < .7 else pick(held)
        m = next(x for x in runs if (x.c if x is k else x.b) is c)
        tags = dict(m.tags, **{})
        tags.update({j: dict(tags=w.early[v, j]) for v, j in w.early if v in (c.gk["handle"], kid(c.gk))})
        marks(c, tags if r.random() < .5 else None, some(c.all(), 1))

    def file():
        c = held[-1] if r.random() < .7 else pick(held)
        if filed(c, origin[kid(c.gk)]):
            files.append((c, c.file))

    def any_place():
        c = pick(coms)
        j = pick(c.good())
        return c.ops[j - 1], c.ek(j)

    def give():
        o, p = any_place()
        o.say("give_up", ek=p)

    def batch():
        c = pick(held)
        S = some(c.all(), c.d["T"])
        [c.host(j).batch(com=c.hash, j=j, S=S, nonce=w.rng.bytes(4)) for j in S]

    moves_ = [(name, 1), (begin, 3), (store, 4), (mark, 4), (file, 3), (give, 1), (batch, 1), (lambda: any_place()[0].say("retire"), .3), (lambda: any_place()[0].host.boot(), 1.5),
              (lambda: any_place()[0].host.disk.cut.update([pick(CUTS)]), 1), (lambda: files and any_place()[0].host.take(file=pick(files)[1]), 2), (lambda: files and hand(*pick(files)[::-1]), .5)]
    p = np.array([x for _, x in moves_]) / sum(x for _, x in moves_)
    for _ in range(acts):
        try:
            moves_[int(r.choice(len(p), p=p))][0]()
        except Stop:
            pass
        for c in held:
            if any(c.host(j).disk.read(("mark", (c.hash, j))) and (c.host(j).disk.read(("share", (c.hash, j))) or dict(gk=0))["gk"] == c.gk for j in c.good()):
                if any((c.ops[j - 1].name, kid(c.gk)) not in w.wrote for j in c.good()):
                    return "mark"
        if any(false(c, f) for c, f in files):
            return "file"
        if files:
            c = max(files, key=lambda x: x[0].d["order"])[0]
            if any((c.host(j).disk.read(("share", (c.hash, j))) or dict(gk=0))["gk"] != c.gk for j in c.good()):
                return "lost"
            if any(not c.host(j).keys((c.hash, j)) for j in c.good()):
                return "no keys"
            if any(not c.host(j).disk.read(("table", key[1])) for j in c.good()):
                return "no table"
    free = []
    if files:
        c, f = max(files, key=lambda x: x[0].d["order"])
        up = [h for h in w.hosts if h.disk.d]
        clean(*up), boot(*[h for h in up if not h.up]), hand(f, c)
        busy = {o.name for x in coms if x.d["order"] >= c.d["order"] for o in x.ops}
        free = [h for h in w.hosts if h.name not in busy and not h.corrupt]
    count["signings"] += len(files)
    count["files"] += len({H(f) for _, f in files})
    count["moves"] += len({c.hash for c, _ in files if c.d["order"]})
    count["stores"] += len(w.wrote)
    count["reads"] += len(free)
    return "late" if shown(a, *free) else None


def walk(check):
    count = dict(signings=0, files=0, moves=0, stores=0, reads=0)
    out = [one(s, (), 200, count) for s in range(40)]
    check("40 walks of 200 acts, with %(stores)d stores, %(signings)d signings of %(files)d key files (%(moves)d of moved committees) and %(reads)d late reads: marks and files are true, the key is kept and hidden" % count, not any(out))
    found = {}
    for rule in ("all tags", "mark at R1", "write first", "no share at give up", "retire empty", "table kept", "below", "bind at draw", "bind first", "end batches", "give up noted", "hand to given up"):
        found[rule] = next((x for x in (one(s, (rule,), 200, dict(count)) for s in range(25)) if x), None)
    check("walks find a breach without %d of %d rules: %s" % (sum(map(bool, found.values())), len(found), "; ".join("%s, %s" % (r, x or "none") for r, x in found.items())), sum(map(bool, found.values())) >= 8)
