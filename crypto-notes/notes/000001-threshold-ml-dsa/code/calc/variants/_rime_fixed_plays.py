"""Plays of rime_fixed_inputs.py: moves of a lying coordinator beside T - 1 corrupt places in each generation. Each gives True if the move worked."""
from _rime_fixed_run import *

junk = lambda n, N: [n.rng.bytes(32) for _ in range(N)]
U0 = (2, 3)      # a set with the corrupt holders 0 and 1 and the honest holder 4


def all_links(n, g, desc=None, **more):
    """The corrupt new places take their links, and all values of g are published."""
    desc = desc or child(g, junk(n, g.d.N))
    for p in g.root.C[g.d.gen + 1] if g.d.gen + 1 < len(g.root.C) else range(g.d.T):
        helped(n, g, desc, p, own_key(n))
    offers(n, g)
    return desc


def other_key(n, g, leaked=False):
    """A second key on the devices of g. It is not protected: all its later places are corrupt, or its seeds leak."""
    b = born(n, C=[g.C[0], () if leaked else range(5)], dev=g.dev, desc=g.data["desc"])
    n.tell(*b.seeds.values() if leaked else ())
    n.leaked |= {(b.gid, U): x for U, x in b.seeds.items() if leaked}
    return b


def asks(n, how):
    """Honest helpers are asked for links toward one more place, under a key of the adversary."""
    C = {"kind": [(0, 1), (3, 4)], "T": [(0, 1), (0, 1, 2)]}.get(how) or [(0, 1), (0, 1), (2, 3), (2, 3)][:4 if how in ("next", "pid", "other pid") else 2]
    g, ek = born(n, ngen=max(2, len(C)), C=C), own_key(n)
    if how == "T":
        all_links(n, g, child(g, junk(n, 5), T=4))
        return key(n, g)
    desc, far = all_links(n, g), child(g, junk(n, 5), gen=2)
    if how in ("loaded", "parent", "gid"):
        b = other_key(n, g)
        there = child(b, junk(n, 5))
        confirm(n, b, 2, ek, there)
        helped(n, g, desc if how == "gid" else there, 2, ek, word=False, **({"gid": b.gid} if how == "loaded" else {}))
    elif how in ("mixed gid", "mixed parent"):      # the word joins the gid of one key to a description under the other, and counts the place by the second key
        b = other_key(n, g)
        at, under = (b, desc) if how == "mixed gid" else (g, child(b, junk(n, 5)))
        confirm(n, at, 2, ek, under, by=b)
        helped(n, g, under, 2, ek, word=False)
    elif how == "next":
        helped(n, g, far, 2, ek)
    elif how in ("pid", "other pid"):      # the word is for another description
        confirm(n, g, 2, ek, far)
        helped(n, g, desc, 2, ek, word=False, **({"pid": HK("description", far)} if how == "pid" else {}))
    elif how == "place":      # a number that is no place of the new description
        helped(n, g, desc, 5, ek)
    elif how == "N":      # the same under a description with four places
        helped(n, g, child(g, junk(n, 4), N=4), 4, ek)
    else:
        if how == "p":
            confirm(n, g, 0, ek, desc)
        if how == "ek":
            confirm(n, g, 2, Device(n, 2).request(kind="Help", gid=g.gid, p=2), desc)
        if how == "kind":
            confirm(n, g, 0, ek)
        helped(n, g, desc, 0 if how == "kind" else 2, ek, word=False)
    return key(n, g)


def past_last(n):
    g, h = chain(n, 1)
    all_links(n, h)
    return key(n, g)


def beyond(n):
    g, h = chain(n, 1)
    return renew(n, h).ok or key(n, g)


def renewal_word(n):
    g, ek = born(n, C=[(0, 1), (3, 4)]), own_key(n)
    confirm(n, g, 3, ek, child(g, junk(n, 5)))
    mended(n, g, 2, 3, ek)
    return key(n, g)


def pads(n, how):
    """Two messages of one honest helper, where one goes to the key of an honest new device."""
    g = born(n, C=[(0, 1), (1, 2) if how == "repair" else (1, 3)])
    desc, x = all_links(n, g), Device(n, 0)
    ek = x.request(kind="Help", gid=g.gid, p=0)
    helped(n, g, desc, 0, ek)
    if how == "repair":
        confirm(n, g, 0, ek)
        mended(n, g, 2, 0, ek)
    if how == "place":
        helped(n, g, desc, 2, ek)
    if how == "keys":
        b = other_key(n, g, True)
        published(b, lambda: helped(n, b, child(b, junk(n, 5)), 0, ek))
    if how == "twice":
        helped(n, g, child(g, junk(n, 5)), 0, ek)
    return key(n, g)


def fake(n, g, U):
    """Another seed for U, with its check values, a and links."""
    seed = n.rng.bytes(32)
    n.tell(seed)
    return g.desk.ahead(g.d, seed, g.data["public"]["sid"], U), lambda V: g.desk.link(seed, g.data["public"]["sid"], U, V)


def sender(n, g, U, link, gid=None, i=0):
    """A hook that puts first a message of the corrupt sender i with other links for U."""
    sh = g.dev[0].proc[g.gid]
    true_or = lambda W, V: link(V) if W == U else g.desk.link(sh.seeds[W], sh.sid, W, V) if W in sh.seeds else n.rng.bytes(32)
    return lambda h, p, m: [craft(n, g, h.ek[p], gid or g.gid, h.c.pid, p, i, [true_or(W, V) for W in sets(3, 5, i) for V in sets(3, 5, p)])] + m[1:]


def made_up(n, g, sums={}, signed=True, sid=None, **change):
    """Data of a group of made-up devices, which copy the public data of g but for these summaries and this sid."""
    dev = fresh(n, 5, range(5))
    f = Group(dev=dev, desk=g.desk, data=dict(desc=dict(g.data["desc"], keys=tuple(x.vk for x in dev), **change), view=b"", public=dict(g.data["public"], sid=sid or g.data["public"]["sid"], sums=g.data["public"]["sums"] | sums)))
    f.d = Desc(f.data["desc"])
    f.gid = HK("group", f.d.pid, b"", f.data["public"])
    f.data["certs"] = [(b"", n.sign(x.sk, "certify", f.gid, l, b"") if signed else b"") for l, x in enumerate(dev)]
    f.acks = [n.sign(x.sk, "ack", f.gid) for x in dev]
    return f


def second(n, how):
    """One true resharing, then a second one with a changed input. It works if the hidden piece is left too narrow."""
    g, h = chain(n, 1)
    (checks, a), link = fake(n, g, U0)
    more = {}
    if how in ("parent", "names", "labels", "unsigned"):
        f = made_up(n, g, {U0: g.desk.summary(checks, a)}, how != "unsigned")
        put = sender(n, g, U0, link, None if how == "parent" else f.gid)
        named = lambda h, p, m: [dict(x, names=(g.gid, HK("description", h.seen), p)) if how == "names" and k else x for k, x in enumerate(put(h, p, m))]
        more = dict(parent=f.data, pub=lambda x: dict(sorted((x | {U0: (checks, a)}).items())), msgs=named) | ({} if how == "parent" else dict(change=dict(parent=f.gid), under=dict(name=b"true")))
    more = {"checks": dict(pub=lambda x: x | {U0: (checks, x[U0][1])}, msgs=sender(n, g, U0, link)), "unpublished": dict(pub=lambda x: {U: y for U, y in x.items() if U != U0}),
            "link": dict(msgs=sender(n, g, U0, link)), "outside": dict(msgs=sender(n, g, U0, link, i=5)), "missing": dict(who=(0, 2)), "sid": dict(at_pass=dict(sid=n.rng.bytes(64))), "sibling": {},
            "suite": dict(change=dict(suite=11)), "ngen": dict(change=dict(ngen=4)), "wrap": dict(change=dict(ngen=4), under=dict(name=b"true")), "rho": dict(at_end=dict(rho=n.rng.bytes(32)))}.get(how, more)
    return (key if how == "rho" else narrow)(n, g, h, renew(n, g, **more))


def looks(n, count):
    """The width that is left after this many resharings, each with other false links for U0."""
    g = born(n)
    return width(n, g, *[renew(n, g, msgs=sender(n, g, U0, fake(n, g, U0)[1])) for _ in range(count)])


def swapped(n, V, at, seed):
    """Corrupt holders of V list the identifier (0) or the summary (2) of another seed, and use this seed later."""
    def swap(h):
        for x in (x for x in h.dev if x.corrupt and x.run and V in x.run["own"]):
            r, e = x.run, list(x.run["own"][V])
            e[at] = x.ident(seed, r["sid"], V) if at == 0 else x.summary(*x.ahead(r["d"], seed, r["sid"], V))
            r["own"][V], r["seeds"][V] = tuple(e), seed
    n.tell(seed)
    return swap


def forked(n, T, ngen, V):
    """A chain through all generations and a second branch, in which the corrupt holders of V list the summary of another seed. With no V the branch is true."""
    c = chain(n, ngen - 1, T=T, ngen=ngen)
    if not c[0].ok:
        return
    h = renew(n, c[0], swap=swapped(n, V, 2, n.rng.bytes(32)))
    return narrow(n, *c, h, *[renew(n, h)] if h.ok else [])


def false_identifier(n):
    g, seed = born(n), n.rng.bytes(32)
    h = renew(n, g, swap=swapped(n, (1, 3), 0, seed))
    before = narrow(n, g, h)
    return before or h.ok and repair(n, h, 4, range(4)) and narrow(n, g, h)


def unlisted(n):
    """One corrupt dealer lists a false identifier in key generation. It works if T honest helpers then fail to repair a place."""
    g = born(n, C=[(0,), ()], lie=lambda g, e: [e[0] | {(1, 2): (n.rng.bytes(64), *e[0][1, 2][1:])}] + e[1:])
    return g.ok and not repair(n, g, 4, (1, 2, 3))


def long_chain(n, **key): return (c := chain(n, key["ngen"] - 1, **key))[0].ok and narrow(n, *c)


def listed(n, how):
    """A value that is false stands in data which all N certified."""
    one = 1 if n.full else np.array([Lin(1)], object)
    seed, shift = n.rng.bytes(32), lambda e, V: [{W: (x[0], (x[1] + one * (W == V)) % Q, x[2]) for W, x in y.items()} for y in e]

    def lie(g, e):
        x, r = g.dev[0], g.dev[0].run
        e[0][U0] = e[0][U0][:2] + (x.summary(*x.ahead(r["d"], seed, r["sid"], U0)),)
        return e
    g = born(n, lie=lie if how == "keygen" else lambda g, e: e)
    if not g.ok:
        return
    if how == "keygen":
        for x in g.dev[:2]:
            x.proc[g.gid].seeds[U0] = seed
    t, dif = g.desk.whole(g.data["public"])
    return false(renew(n, g, **{"keygen": {}, "a": dict(pub=lambda x: x | {U0: (x[U0][0], x[U0][1] + one)}), "b": dict(entries=lambda p, e: shift(e, U0)),
                                "view": dict(entries=lambda p, e: shift(e, tuple(sorted((p, (p + 1) % 5))))), "t": dict(at_end=dict(t=b"other")), "dif": dict(at_end=dict(dif=dif + one)),
                                "kept": dict(at_end=dict(a=[one]))}[how]))


def failed(n, how):
    """(V9) fails at the honest place 4. It works if b of the hidden set leaves."""
    g = born(n)
    n.bad.add((g.desk.after(g.sid, g.d), 4))
    fill = {"none": lambda h, x: x, "junk": lambda h, x: x | {4: bytes(32)}, "place": lambda h, x: x | {4: x[3]}}[how]
    return bool((renew(n, g, passes=fill).sent + [0] * 3)[2])


def passed_apart(n):
    """(V9) fails at the honest place 4. In a second resharing the device at this place is given a made-up parent, and passes on a description of its own.
    Its pass is shown to the others, whose description lists the same keys. It works if b of the hidden set leaves."""
    g = born(n)
    k, sid, seeds = g.desk, n.rng.bytes(64), {U: n.rng.bytes(32) for U in sets(3, 5)}
    n.bad.add((k.after(g.sid, g.d), 4))
    assert renew(n, g).sent[2] is None and (4, "passes", "key check at Pass") in n.refused
    n.tell(*seeds.values())
    pub = {U: k.ahead(g.d, x, sid, U) for U, x in seeds.items()}
    f, dev = made_up(n, g, {U: k.summary(*x) for U, x in pub.items()}, sid=sid), fresh(n, 5, (0, 1))
    apart, desc = (child(g, [x.vk for x in dev], parent=x) for x in (f.gid, g.gid))
    ek = [x.request(kind="Help", gid=f.gid if p == 4 else g.gid, p=p) for p, x in enumerate(dev)]
    msgs = [craft(n, g, ek[4], f.gid, Desc(apart).pid, 4, i, [k.link(seeds[U], sid, U, V) for U in sets(3, 5, i) for V in sets(3, 5, 4)]) for i in range(5)]
    sigs, shown = {4: dev[4].passes(desc=apart, parent=f.data, pub=pub, msgs=msgs)}, k.published(g.data, offers(n, g))
    assert sigs[4]
    sigs |= {p: dev[p].passes(desc=desc, parent=g.data, pub=shown, msgs=helped(n, g, desc, p, ek[p])) for p in range(4)}
    return (0, 1) in (dev[2].entries(passes=sigs) or ())


def many(n):
    g, count = born(n, C=[(0, 1), ()]), []
    renew(n, g, msgs=lambda h, p, m: count.append(n.opened) or m * 8, passes=lambda h, x: count.append(n.opened) or x)
    return count[-1] - count[0] == 5 * 40


def spoiled(n):
    g = born(n, C=[(0, 1), ()])
    g.dev[0].proc[g.gid].seeds[U0] = n.rng.bytes(32)
    return not renew(n, g).ok


def ended(n, how):
    """Old parties retire. It works if the key is then lost."""
    g, more = born(n), {}
    if how == "born":
        dev = fresh(n, 5, (0, 1))
        h = born(n, dev=dev, desc=child(g, [x.vk for x in dev]))
    elif how == "made up":      # the word is true for the child of a second key
        b = other_key(n, g, True)
        h, more = made_up(n, g, gen=1, parent=g.gid), dict(told=published(b, lambda: renew(n, b)))
        h.data["public"] = dict(rho=b"", sid=b"", ids=h.data["public"]["ids"], sums={}, t=b"", dif=b"")
        h.gid, h.root, h.ok = HK("group", h.d.pid, b"", h.data["public"]), h, True
        h.data["certs"], h.acks = [(b"", n.sign(x.sk, "certify", h.gid, l, b"")) for l, x in enumerate(h.dev)], [n.sign(x.sk, "ack", h.gid) for x in h.dev]
    elif how in ("false root", "misnamed"):      # honest devices stand under made-up data with another summary for the hidden set, and their description names these data or the true parent
        (checks, a), link = fake(n, g, (0, 1))
        f, seeds = made_up(n, g, {(0, 1): g.desk.summary(checks, a)}), {U: y for x in g.dev[:2] for U, y in x.proc[g.gid].seeds.items()}
        links = lambda i, p: [link(V) if U == (0, 1) else g.desk.link(seeds[U], g.sid, U, V) for U in sets(3, 5, i) for V in sets(3, 5, p)]
        h = renew(n, g, parent=f.data, asked=f.gid, change=dict(parent=f.gid) if how == "false root" else {}, under=dict(name=b"true"), pub=lambda x: dict(sorted((x | {(0, 1): (checks, a)}).items())),
                  msgs=lambda h, p, m: [craft(n, g, h.ek[p], f.gid, h.c.pid, p, i, links(i, p)) for i in range(5)])
        more = dict(parent=f if how == "false root" else g)
    elif how in ("other key", "other parent"):
        b = other_key(n, g, True)
        h, more = published(b, lambda: renew(n, b)), dict(parent=b if how == "other parent" else g)
    else:
        h = renew(n, g, dev=g.dev if how == "stay" else None, store=how not in ("unstored", "no acks"))
        more = dict(acks=[]) if how == "no acks" else {}
    if how == "give up":
        [x.give_up() for x in good(h)]
    if how == "new too" and h.ok:
        retired(h, h, g)
    done = h.ok and retired(g, h, **more)
    if how == "unstored":      # they have stored nothing, so they may give up
        [x.give_up() for x in good(h)]
    return done and lost(g, h)


def early(n):
    """The machines of g keep their seeds, and run Request before their first Recover. It works if the key is then lost."""
    ek = []

    def ask(g, e):
        desc = describe(7, 3, 5, 2, 0, None, [x.vk for x in g.dev])
        d = Desc(desc)
        gid = HK("group", d.pid, HK("view", d.pid, 4, e), g.desk.public0(d, g.dev[0].run["rho"], g.sid, e))
        ek.extend(x.request(kind="Help", gid=gid, p=p) for p, x in enumerate(g.dev))
        return e
    g = born(n, lie=ask)
    assert all(x.asked[1] == g.gid for x in g.dev)
    h = renew(n, g, dev=g.dev, ek=ek)
    return h.ok and retired(g, h) and lost(g, h)


def withheld(n, group=True):
    """The old devices see the acknowledgements of corrupt new ones once, and the group sees them once or never. It works if they retire, and neither the group nor honest devices can show confirmed data."""
    g, h = chain(n, 1)
    own = dict(data=h.data, acks=[b"" if x.corrupt else x.ack(gid=h.gid) for x in h.dev])
    done = retired(g, h, told=None if group else Group(d=h.d, **own))
    return done and not any(g.desk.take(**x, pid=h.d.pid) for x in [own, *g.desk.stored.values()])


def barred(n):
    """A device of a dropped resharing is shown data of another group. It works if the device can no longer give up."""
    g, x = born(n), Device(n, 2)
    x.request(kind="Help", gid=g.gid, p=2), x.recover(data=g.data)
    return not x.give_up()


def crossed(n, how):
    """Owners also tell two honest devices that hold a share to run a repair: new devices for another place of their own group or for their places in the parent,
    or devices of a key generation, before or after they store data, for a second key. It works if honest devices then recover at fewer than T places."""
    g, h = chain(n, 1, C=[(3, 4), (0, 1)])
    at, place, ek = h if how == "own group" else g, lambda p: 2 if how == "own group" else p, {}
    ask = lambda h, e=None: ek.update({p: h.dev[p].request(kind="repair", gid=at.gid, p=place(p), pid=at.d.pid) for p in (3, 4)}) or e
    if how == "second key":
        h = born(n, lie=ask)
    else:
        ask(h := born(n) if how == "stored" else h)
    for p in (p for p in ek if ek[p]):
        confirm(n, at, place(p), ek[p])
        h.dev[p].restore(data=at.data, msgs=[m for i, x in enumerate(at.dev) if i != place(p) for m in [x.mend(gid=at.gid, p=place(p), ek=ek[p])] if m])
    return h.ok and (h.root is not g or retired(g, h)) and len({x.proc[h.gid].i for x in good(h) if x.restart() or x.recover(data=h.data)}) < 3


def unasked(n):
    """A new device of a resharing is shown Restore on the parent, with parcels under the key that it showed. It works if it takes a box."""
    g, x = born(n, C=[(3, 4), (3, 4)]), Device(n, 0)
    ek = x.request(kind="Help", gid=g.gid, p=0)
    confirm(n, g, 0, ek)
    return x.restore(data=g.data, msgs=[g.dev[i].mend(gid=g.gid, p=0, ek=ek) for i in range(1, 5)])


def first_repair(n):
    """A new device ran Request of a repair before that of a resharing, and is shown Restore on the parent before it stores data. It works if the resharing then stalls."""
    g, dev = born(n, C=[(3, 4), (3, 4)]), fresh(n, 5, (3, 4))
    ek = dev[0].request(kind="repair", gid=g.gid, p=0, pid=g.d.pid)
    h = renew(n, g, dev=dev, store=False)
    confirm(n, g, 0, ek)
    return h.ok and dev[0].restore(data=g.data, msgs=[g.dev[i].mend(gid=g.gid, p=0, ek=ek) for i in range(1, 5)]) and not settle(n, h, g).ok


def two_keys(n, new, first=False, store=False, leaked=False):
    """Owners also tell the devices of g, or new ones that have not yet stored their data, to serve a second key, whose chain then moves on. It works if the first key is lost.
    With first no second Request runs, the helpers of the second key get the keys of the first Request, each message names its wrap, and the new devices may have stored their data.
    With leaked the adversary has the seeds of the second key, wraps its links under the stored gid and names this gid as the parent."""
    g = born(n)
    h, b = renew(n, g, store=store) if new else g, born(n, ngen=4)
    more = dict(ek=h.ek, msgs=lambda k, p, m: [dict(x, names=(b.gid, k.c.pid, p)) for x in m]) if first else {}
    if leaked:
        n.tell(*b.seeds.values())
        links = lambda i, p: [b.desk.link(b.seeds[U], b.sid, U, V) for U in sets(3, 5, i) for V in sets(3, 5, p)]
        more |= dict(change=dict(parent=g.gid), msgs=lambda k, p, m: [craft(n, b, k.ek[p], g.gid, k.c.pid, p, i, links(i, p)) for i in range(5)])
    k = renew(n, b, dev=h.dev, **more)
    if not k.ok or new and not (settle(n, h, g).ok and retired(g, h)):
        return
    for x in h.dev:
        x.in_use = k.gid
    return retired(k, renew(n, k)) and not any(x.seed for x in good(g) + good(h))


def read_late(n, retire):
    """At full size, after one resharing. Gives whether three old machines sign, and whether s_1 falls when the seed of a third old machine is read."""
    g, h = chain(n, 1)
    assert not taken(n, g) and (not retire or retired(g, h))
    S, x, pub = (0, 1, 2), g.dev[2], h.data["public"]
    sig = all(g.gid in g.dev[i].proc for i in S) and signs(n, g, S, b"old")
    x.restart()
    x.corrupt = True
    x.recover(data=g.data)
    return bool(sig) and stock_verify(PS, pk_encode(pub["rho"], power2round(pub["t"])[0]), b"c", b"old", sig), bool(taken(n, g))


def dropped(n):
    """An honest run. A group with no published gid retires once the next generation is confirmed, and a device whose repair never ends gives up."""
    g, x = born(n, ngen=4), Device(n, 4)
    a, b = renew(n, g), renew(n, g)
    c = renew(n, b)
    for y in a.dev:
        y.in_use = None
    x.request(kind="repair", gid=g.gid, p=4, pid=g.d.pid)
    return not retired(a, b, g) and retired(a, c, b) and not retired(g, c, b) and retired(g, b) and retired(b, c) and not lost(b, c) and x.give_up()
