"""A random walk for key_files_toy.py: under all rules the adversary picks acts, subsets and faults within the bounds, and claims 1 to 3 are tested after each act."""
from _key_files_flows import *


def walk(w, steps, tally):
    r, hs, files, runs, taken = w.rng, hosts(w, 5, size=6), [], [], {}
    pick = lambda x: x[int(r.integers(len(x)))] if x else must(0)
    some = lambda x, p=0.9: [y for y in x if r.random() < p]
    seen = lambda K: {j for j, (ek, _) in enumerate(K.desc["parties"], 1) if w.has(ek)}
    bad = lambda K: set(K.sk) | {j for h, j in w.faulty if h == K.hash}
    spy = lambda K: {j: w.sks[K.desc["parties"][j - 1][1]] for j in seen(K)}
    filed = lambda K: any(f["hash"] == K.hash for f in files)
    recent = lambda: pick(w.coms[-2:])

    def born():
        design, group = pick(["A", "A", "B", "G"]), [hs[i] for i in r.permutation(5)[:3]]
        f = pick(sorted(files, key=lambda f: f["number"])[-3:]) if files and r.random() < 0.9 else None
        design = f["design"] if f else design
        group = group + [None] if design == "B" or r.random() < 0.3 else group[:2] + [pick([None, group[2]])]
        if f:
            return Com(w, group, 2, f["number"] + int(r.integers(1, 4)), (f["pk"], design), f, design)
        if design != "G":
            return Com(w, group, 2, design=design)
        D, K, words = dealt(w, group, 2, "G")
        runs.append(dict(B=K, rid=b"d", kind="deal", loads=D.deal(desc=K.desc, words=words), D=D))

    def start():
        B = recent()
        A = pick([K for K in w.coms if K.name and K.key == B.key and K.desc["number"] <= B.desc["number"] and K is not B][-2:]) if B.desc["number"] else None
        kind = "take" if A else must(B.key[0] is None or B.name is None) and "generate"
        runs.append(dict(A=A, B=B, rid=r.bytes(4), kind=kind, joins={}, deals={}, crowd=A and A.crowd(some(A.good, 0.9))))

    def approve():
        x = pick(runs[-2:])
        x["B"].approve("take", some(x["B"].good), x.get("A"), key=(None, x["B"].key[1]) if x["kind"] == "generate" else None)
        x.get("A") and x["A"].approve("give", some(x["A"].good), x["B"])

    def advance():
        x = pick(runs[-2:])
        A, B, rid = x.get("A"), x["B"], x["rid"]
        if x["kind"] == "deal":
            B.join(rid, "deal", some(B.good))
            [B.p[j][0].hear(at=B.p[j][1], rid=rid, load=x["loads"][j if r.random() < 0.9 else pick(B.all)]) for j in some(B.good)]
            B.name = x["D"].name_
            return B.each(some(B.good, 0.5), lambda h, i: h.mark(at=i, echoes=[], word=x["D"].word()))
        move = named(x["kind"], A, B, rid)
        x["joins"] |= {j: v for j, v in B.join(rid, x["kind"], some(B.good), A).items() if v and j in B.p} | {j: w.sign(sk, "join", move, j) for j, sk in spy(B).items()}
        if not A:
            x["load"] = x.get("load") or must(w.generate(move, B.desc, x["joins"]))
            x["name"], x["key"] = x["load"]["name"], (x["load"]["pk"], B.key[1])
        else:
            who = [j for j in x["crowd"] if j in A.p and j not in x["deals"]]
            A.each(some(who), lambda h, i: h.begin(at=i, rid=rid, kind="give", target=B.hash, crowd=x["crowd"]))
            x["deals"] |= {j: d for j, d in A.each(some(who), lambda h, i: h.deal(at=i, rid=rid, joins=x["joins"])).items() if d}
            for j in set(x["crowd"]) - set(A.p) - set(x["deals"]):
                poly = w.poly(ev(w.sharing[A.name]["poly"], j) * weight(j, x["crowd"]) + int(r.random() < 0.3), 2)
                x["deals"][j] = dict(j=j, to=w.seal(poly, B.desc, A.key[0], False))
                w.dealt[move, H(x["deals"][j])] = poly
                w.show([poly, x["deals"][j]])
            must(set(x["deals"]) == set(x["crowd"]))
            x["load"] = dict(deals=[x["deals"][j] for j in x["crowd"]], data=w.data[A.key[0]])
            x["name"], x["key"] = H("name", move, x["load"]["deals"]), A.key
        B.hear(rid, x["load"], some(B.good))

    def close_run():
        x = pick(runs[-2:])
        B = x["B"]
        if any(B.store(x["rid"], some(B.good)).values()) and "name" in x:
            B.name, B.key = x["name"], x["key"]
        name = must(B.name)
        e = {y["j"]: y for y in B.echoes(name, some(B.good, 0.9))} | {j: dict(j=j, sig=w.sign(sk, "stored", name, j)) for j, sk in spy(B).items()}
        B.mark([e[j] for j in sorted(e)], some(B.good, 0.9))
        f = B.key[0] and B.filed(some(B.good, 0.9))
        if f and f not in files:
            files.append(f)

    def take():
        pick(hs).op.do("take", file=pick(files))

    def fault():
        h, i = pick(hs), int(r.integers(6))
        a = pick([("head", i), ("share", i), ("secrets", i)] + [x for x in h.disk.d if x[0] == "file"])
        how = pick(["cut", "fail", "none", "other", "wipe"])
        if how in ("cut", "fail"):
            getattr(h.disk, how).add(a)
        elif how == "wipe":
            h.disk.fail.add(("wipe", i))
        elif how == "none":
            h.disk.bad[a] = None
        else:
            h.disk.other[a] = pick([x for x in h.disk.d if x[0] == a[0] and x != a])

    def reboot():
        h = pick([g for g in hs if not g.up] or hs)
        h.disk.soft = {} if r.random() < 0.5 else h.disk.soft
        h.start()

    def part():
        h = pick([g for g in hs if g.closing])
        try:
            h.part(pick(h.closing))
        except Crash:
            h.clear()

    def give_up():
        h = pick(hs)
        young = {K.p[j] for K in w.coms[-2:] for j in K.p}
        [h.timer(at=i) for i in range(6) if (h, i) not in young or r.random() < 0.1]

    def read():
        h = pick(hs)
        known, forms = h.holds()
        live = [(K, j) for K in w.coms for j, (g, _) in K.p.items() if g is h and w.sks[K.desc["parties"][j - 1][0]] in known]
        for K in {K for K, _ in live}:
            js = {j for L, j in live if L is K}
            must(len(seen(K) | js) <= bound(K.desc) and (filed(K) or len(bad(K) | js) <= len(K.all) - plus(K.desc)))
        [K.fault(j) for K, j in live if not filed(K)]
        w.show([list(known), forms])

    def damage():
        K = recent()
        j = pick(K.good)
        must(("share", K.p[j][1]) in K.p[j][0].disk.d and len(bad(K) | {j}) <= len(K.all) - plus(K.desc) and w.sks[K.desc["parties"][j - 1][0]] in K.p[j][0].holds()[0])
        K.damage(j)

    acts = [born, start, start, fault, reboot, give_up, give_up, read, damage] + [approve] * 6 + [advance] * 9 + [close_run] * 6 + [take] * 2 + [part] * 6
    order = lambda f: (f["number"], f["hash"])
    for _ in range(steps):
        try:
            pick(acts)()
        except Stop:
            pass
        for h in hs:
            taken.setdefault(h, []).extend(f for a, f in h.disk.d.items() if a[0] == "file" and f not in taken[h])
        by = {K.hash: K for K in w.coms}
        echoed = [f for f in files if f["design"] != "G" or f["number"]]
        if len({f["hash"] for f in echoed}) < len({(f["hash"], f["name"], f["pk"], f["old"]) for f in echoed}):
            return "two names"
        for f in echoed:      # each sound place keeps its share until its host has taken a higher file
            K = by[f["hash"]]
            for j, (h, i) in K.p.items():
                head, sh = h.disk.d.get(("head", i)), h.disk.d.get(("share", i))
                kept = head and head[0]["tag"] == K.tag[h, i] and head[0]["word"] in HELD and sh and sh[0]["name"] == f["name"]
                if (K.hash, j) not in w.faulty and not kept and not any(g["pk"] == f["pk"] and order(g) > order(f) for g in taken[h]):
                    return "lost at a place"
        for pk in {f["pk"] for f in files}:
            for pool in (files, [f for v in taken.values() for f in v]):
                f = max((f for f in pool if f["pk"] == pk), key=order, default=None)
                if f and (f["design"] != "G" or f["number"]) and len(holders(w, (pk,)).get((f["name"], plus(by[f["hash"]].desc)), ())) < plus(by[f["hash"]].desc):
                    return "lost"
        if any(f["number"] and stale(w, h, f, False) for h, v in taken.items() for f in v):
            return "stale"
    for k, v in (("files", len(files)), ("moves", sum(f["number"] > 0 for f in files)), ("takes", sum(map(len, taken.values()))), ("read", sum(len(seen(K) - set(K.sk)) for K in w.coms))):
        tally[k] = tally.get(k, 0) + v
    return "shows" if w.fixes() else None
