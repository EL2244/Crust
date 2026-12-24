"""The network of rime_fixed_inputs.py: key generation, resharings, repairs and sessions as messages through a coordinator, which may lie."""
from itertools import permutations, product
from types import SimpleNamespace as Group

from _rime_fixed import *

good = lambda g: [x for x in g.dev if not x.corrupt]
fresh = lambda n, N, C: [Device(n, p, p in C) for p in range(N)]
kept = lambda p, x: x


def settle(n, g, root, store=True):
    """All devices recover from the data, if they get them, and acknowledge."""
    g.d, g.root = Desc(g.data["desc"]), root or g
    g.gid = HK("group", g.d.pid, g.data["view"], g.data["public"])
    g.ok = None not in g.data["certs"] and all([x.recover(data=g.data) for x in g.dev if store])
    g.acks = [x.ack(gid=g.gid) for x in g.dev]
    for x in g.dev:
        x.in_use = x.in_use or g.gid
    n.groups.append(g)
    return g


def born(n, T=3, N=5, ngen=2, suite=7, C=None, dev=None, desc=None, lie=lambda g, e: e):
    """C lists the corrupt places of each generation. Places of a generation that it does not list are under no premise."""
    g = Group(C=C or [range(T - 1)] * ngen, ok=False, desk=Desk(n, "desk"))
    g.dev = dev or fresh(n, N, g.C[0])
    desc = desc or describe(suite, T, N, ngen, 0, None, [x.vk for x in g.dev])
    dealt = [x.start(desc=desc, place=i) for i, x in enumerate(g.dev)]
    if None in dealt:
        return g
    g.seeds, rho, g.sid = {U: x for y in dealt for U, x in y.items()}, n.rng.bytes(32), n.rng.bytes(64)
    entries = n.show(lie(g, [x.deal(rho=rho, sid=g.sid, seeds={U: g.seeds[U] for U in sets(T, N, i)}) for i, x in enumerate(g.dev)]))
    certs = [x.certify0(entries=entries) for x in g.dev]
    g.data = dict(desc=desc, view=HK("view", HK("description", desc), 4, entries), public=g.desk.public0(Desc(desc), rho, g.sid, entries), certs=certs)
    g.s1 = sum(g.desk.first(g.desk.piece(Desc(desc), x, g.sid, U)[1]) for U, x in g.seeds.items())
    return settle(n, g, None)


def child(g, keys, **change): return describe(**dict(suite=g.d.suite, T=g.d.T, N=g.d.N, ngen=g.d.ngen, gen=g.d.gen + 1, parent=g.gid, keys=keys) | change)


def confirm(n, g, p, ek, desc=None, by=None):
    """The word of the application at all parties of g. It keeps the premises of the model, read on the names that it is shown, and counts places by the key of g or by that of by."""
    gen, N, C = (desc or g.data["desc"])["gen"], (desc or g.data["desc"])["N"], (by or g).root.C
    assert n.sks[ek] not in n.close() or not 0 <= p < N or gen >= len(C) or p in C[gen], "outside the model"
    for x in g.dev:
        x.said.append(("Help", dict(gid=g.gid, pid=HK("description", desc), p=p, ek=ek)) if desc else ("repair", dict(gid=g.gid, p=p, ek=ek)))


def helped(n, g, desc, p, ek, who=None, word=True, **more):
    if word:
        confirm(n, g, p, ek, desc)
    out = [m for i in who or range(g.d.N) for m in [n.show(g.dev[i].help(**dict(gid=g.gid, desc=desc, p=p, ek=ek) | more))] if m]
    n.log += [Group(gid=more.get("gid", g.gid), pids={HK("description", desc), more.get("pid")} - {None}, p=p, ek=ek, **m) for m in out]
    return out


def mended(n, g, i, p, ek):
    m = n.show(g.dev[i].mend(gid=g.gid, p=p, ek=ek))
    n.log += [Group(gid=g.gid, pids={None}, p=p, ek=ek, **m)] if m else []
    return m


def own_key(n):
    dk, ek = n.pair("kem")
    n.tell(dk)
    n.own[ek] = dk
    return ek


def offers(n, g):
    out = [n.show(x.publish(gid=g.gid)) for x in g.dev]
    n.pubs[g.gid] = {U: x for o in out if o for U, x in o.items()}
    return out


def published(b, moves):
    """The group publishes the gid of b to its devices while these moves run, and then the gid that stood before."""
    before = [x.in_use for x in b.dev]
    for x in b.dev:
        x.in_use = b.gid
    out = moves()
    for x, gid in zip(b.dev, before):
        x.in_use = gid
    return out


def craft(n, g, ek, gid, pid, p, i, links):
    """A message of the adversary under the sender i, with these links."""
    ct, key = n.encaps(ek, n.rng.bytes(32))
    n.tell(key, *links)
    return dict(i=i, ct=ct, x=n.seal(g.desk.wrap(key, gid, pid, i, p, ct), links))


def renew(n, g, who=None, dev=None, ek=None, asked=None, change={}, under={}, parent=None, pub=lambda x: x, msgs=lambda h, p, m: m, at_pass={}, passes=lambda h, x: x, swap=lambda h: None, entries=kept, at_end={}, store=True, cut=None):
    """One resharing. New devices join child(g, change), and helpers see child(g, under | change) unless under names another description. ek holds the keys of an earlier Request. cut restarts all new devices after this step, once."""
    desk, h = g.desk, Group(ok=False, sent=[], desk=g.desk, root=g.root)
    gen = g.d.gen + 1
    h.dev = dev or fresh(n, g.d.N, g.root.C[gen] if gen < len(g.root.C) else ())
    desc = child(g, [x.vk for x in h.dev], **change)
    h.c, h.ek = Desc(desc), ek or [x.request(kind="Help", gid=asked or desc["parent"], p=p) for p, x in enumerate(h.dev)]
    if None in h.ek:
        return h
    h.seen = child(g, [x.vk for x in h.dev], **under) if under else desc
    got, parent = [msgs(h, p, helped(n, g, h.seen, p, ek, who)) for p, ek in enumerate(h.ek)], parent or g.data
    shown, P = pub(desk.published(parent, offers(n, g))), parent["public"]
    for again in ([cut] if cut else []) + [None]:
        sigs = {p: x.passes(desc=desc, parent=parent, pub=shown, msgs=got[p], **at_pass) for p, x in enumerate(h.dev)}
        sigs = passes(h, {p: s for p, s in sigs.items() if s})
        swap(h)
        if again != "pass":
            h.sent = n.show([x.entries(passes=sigs) for x in h.dev])
            if None in h.sent:
                return h
        if again not in ("pass", "entries"):
            certs = [x.certify(entries=entries(p, h.sent), **at_end) for p, x in enumerate(h.dev)]
        for x in h.dev if again else ():
            x.restart()
    t, dif = desk.whole(P)
    final = dict(rho=P["rho"], t=t, dif=dif, a=[x[1] for x in shown.values()]) | {k: v for k, v in at_end.items() if k + (" kept" if k == "a" else " formed") in n.drop}
    sid = at_pass["sid"] if at_pass and "sid formed" in n.drop else desk.after(P["sid"], h.c)
    last = entries(0, h.sent)
    h.data = dict(desc=desc, view=desk.view(h.c.pid, last), public=desk.public(h.c, sid=sid, entries=last, **final), certs=certs)
    return settle(n, h, g.root, store)


def chain(n, steps, **key):
    out = [born(n, **key)]
    while out[-1].ok and len(out) <= steps:
        out.append(renew(n, out[-1]))
    return out


def true(h):
    """The data of h hold the key of its root, and dif with the pieces of its honest devices gives s_1."""
    r, pub, pieces = h.root, h.data["public"], {U: x[1] for y in good(h) if h.gid in y.proc for U, x in y.proc[h.gid].pieces.items()}
    t, dif = h.desk.whole(pub)
    return pub["rho"] == r.data["public"]["rho"] and same(t, h.desk.whole(r.data["public"])[0]) and len(pieces) == len(pub["ids"]) and same((dif + sum(map(h.desk.first, pieces.values()))) % Q, r.s1 % Q)


def width(n, *gs):
    for sh in (x.proc[g.gid] for g in gs if g.ok for x in good(g) if g.gid in x.proc):
        sh.expose()
    return n.width(gs[0].s1[0]) if gs[0].ok else np.inf


def taken(n, g):
    """At full size the adversary works on bytes: seeds of corrupt devices, leaked seeds, its own keys of the KEM, public data, published values and the messages of helpers.
    It keeps a seed that has its identifier and a link that gives its check value. True if it forms the s_1 of g."""
    k, groups, links, coins = g.desk, [G for G in n.groups if G.ok], {}, set()
    seeds = n.leaked | {(G.gid, U): x for G in groups for y in G.dev if y.corrupt and G.gid in y.proc for U, x in y.proc[G.gid].seeds.items()}
    sid, cut = (lambda G: G.data["public"]["sid"]), lambda x: [x[j:j + 32] for j in range(0, len(x), 32)]
    layout = lambda G, m: [(U, None) for U in sets(G.d.T, G.d.N, m.i, m.p)] if None in m.pids else [(U, V) for U in sets(G.d.T, G.d.N, m.i) for V in sets(G.d.T, G.d.N, m.p)]
    held = lambda G, U, V: (seeds.get((G.gid, U)) if V is None else k.link(seeds[G.gid, U], sid(G), U, V) if (G.gid, U) in seeds else links.get((G.gid, U, V)))

    def learn(G, U, V, x):
        if V is None and k.ident(x, sid(G), U) == G.data["public"]["ids"][U]:
            seeds[G.gid, U] = x
        if V is not None and U in n.pubs.get(G.gid, ()) and k.grow(x, sid(G), U, V)[0] == n.pubs[G.gid][U][0][V]:
            links[G.gid, U, V] = x
    for m in n.log:      # decryption shows the coins
        coins |= {n.coins[m.ek, m.ct]} if m.ek in n.own else set()
    for m in n.log:      # messages to its own keys, and messages on coins that it has seen
        for ss, pid, G in product([y[1] for y in (n.encaps(m.ek, c) for c in coins) if y[0] == m.ct], m.pids, groups):
            for at, x in zip(layout(G, m), n.unseal(k.wrap(ss, m.gid, pid, m.i, m.p, m.ct), m.x)):
                learn(G, *at, x)
    for (a, b), G, G2 in product([x for x in permutations(n.log, 2) if x[0].ct == x[1].ct], groups, groups):      # two messages that may share a pad
        for at, bt, x, y in zip(layout(G, a), layout(G2, b), cut(a.x), cut(b.x)):
            if z := held(G2, *bt):
                learn(G, *at, xor(xor(x, y), z))
    for G, ((gid, U, _), x) in product(groups, list(links.items())):      # a link may serve other sets
        for V in sets(G.d.T, G.d.N) if gid == G.gid else ():
            learn(G, U, V, x)
    for G in (G for G in groups if G.root is g.root):
        every, s1 = sets(G.d.T, G.d.N), k.whole(G.data["public"])[1]
        if all((G.gid, U) in seeds or all((G.gid, U, V) in links for V in every) for U in every):
            for U in every:
                s1 = s1 + (k.piece(G.d, seeds[G.gid, U], sid(G), U)[1][:1280] if (G.gid, U) in seeds else n.pubs[G.gid][U][1] - sum(k.grow(links[G.gid, U, V], sid(G), U, V)[2] for V in every))
            return same(s1 % Q, g.s1 % Q)


narrow = lambda n, *gs: width(n, *gs) < NEED[gs[0].d.suite if gs[0].ok else 7]
key = lambda n, *gs: taken(n, gs[0]) if n.full else width(n, *gs) < 0.01
false = lambda h: h.ok and not true(h)


def repair(n, g, p, who, first=lambda ek: []):
    x = Device(n, p)
    ek = x.request(kind="repair", gid=g.gid, p=p, pid=g.d.pid)
    confirm(n, g, p, ek)
    if x.restore(data=g.data, msgs=first(ek) + [m for i in who for m in [mended(n, g, i, p, ek)] if m]):
        x.said, x.in_use, g.dev[p] = g.dev[p].said, g.gid, x
        x.restart()
        return x.recover(data=g.data)


def retired(g, h, parent=None, told=None, acks=None):
    """The group files the confirmed data of told and gives its word. The devices of g are shown the data of h and of parent."""
    told = told or h
    g.desk.file(data=told.data, acks=told.acks, pid=told.d.pid)
    for x in g.dev:
        x.next = g.desk.word(pid=told.d.pid)
    return all([x.retire(data=h.data, acks=h.acks if acks is None else acks, parent=(parent or g).data) for x in good(g)])


def lost(g, h):
    """No honest device of g keeps its seed, and fewer than T honest devices of h hold the key, also after the group has handed out the data that it filed."""
    for x in good(h) if h.d.pid in g.desk.stored else ():
        if x.seed and not x.store:
            x.recover(data=h.data)
    return not any(x.seed for x in good(g)) and (h.root is not g.root or not true(h) or sum(bool(x.seed and x.store) for x in good(h)) < g.d.T)


def signs(n, g, S, msg, add=True):
    """Sessions until one gives a signature under the key and dif that the coordinator takes from confirmed data."""
    gid, rho, t, dif = g.desk.take(data=g.data, acks=g.acks, pid=g.d.pid)
    t1, who = power2round(t)[0], [g.dev[i] for i in S]
    for x in who:
        x.approved.add((gid, S, msg))
    for _ in range(12 if add else 3):
        hd, cms, sw = zip(*[x.commit(gid=gid, salt=n.rng.bytes(32)) for x in who])
        sds = [x.reveal(gid=gid, hd=a, S=S, cms=cms, total=sum(sw) % 1024, msg=msg) for x, a in zip(who, hd)]
        flags = [x.sign(gid=gid, hd=a, sds=sds) for x, a in zip(who, hd)]
        picks, want = steered(g.d, gid, rho, t, S, cms, sum(sw) % 1024, sds, msg)[0], [j for j, f in enumerate(zip(*flags)) if all(f)][:4]
        z = [x.respond(gid=gid, hd=a, want=want) for x, a in zip(who, hd)]
        for j in want:
            u, w1, ct, c = picks[j]
            sig = combine(PS, matrix(rho), t1, w1, ct, c, (u + sum(y[j] for y in z) + add * times(c, dif)) % Q)
            if sig:
                return sig
