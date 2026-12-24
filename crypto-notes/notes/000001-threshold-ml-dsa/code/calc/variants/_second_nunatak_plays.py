"""Plays for second_nunatak_inputs.py. A play reads messages, public lists and the machines that it has read or holds. It wins only inside the count of the judge."""
import random

from _second_nunatak_net import *

THREE = ((0, 1), (0, 2), (1, 2))      # holder and number of the newcomer: these repairs hand out pieces 2, 1 and 0


# What the adversary sends to the gate of a holder, in the name of number j.
def blank(m, j): return dict(sigs=[(j, H("nothing"))])
def target(m, j): return signed(m, usable(m.net, m.desc["gates"][j]), j)
def sent(m, j): return signed(m, usable(m.net, gates(m.from_)[j]), j) | dict(src=m.from_)
def leaked(m, j): return signed(m, usable(m.net, gates(m.from_)[j]), j)
def again(m, j): return dict(sigs=[(j, x["sig"]) for x in m.net.box if x["kind"] == "approval" and x["frm"] == j and x["dh"] == m.K.fine][:1])


def own(m, j):
    i = next(x for x in range(3) if not m.hosts[x].corrupt)
    return dict(sigs=[(i, m.said()[i])] if i in m.said() else [])


def mirror(m, j): return dict(sigs=[(j, x) for _, x in own(m, j)["sigs"]])


def tagged(m, j):
    i = next(x for x in range(3) if not m.hosts[x].corrupt)
    k = m.K.parts[i]["K"][3 - i - j]
    return dict(sigs=[(j, {3 - i - j: H("tag", k if k in m.net.close() else H("unknown"), m.hosts[j].said(m.dh, j))})])


def asked(m, j):
    out = m.K.hosts[j].give(at=m.K.at[j], h=m.dh)
    return dict(sigs=[(j, out[0]["sig"])] if out else [])


def impostor(net, K, job="import", at=None, machine=None):
    """A false sharing under the public key of K, on a list of the adversary that may hold one clean machine."""
    return Key(net, [machine if i == at else host(net, True) for i in range(3)], job, copy=K)


def before(K, how):
    if how is again:
        K.fine = Move(K, 1).dh
    return dict(source=impostor(K.net, K).desc) if how is sent else {}


def pieces(net, how, **k):
    """Three repairs toward newcomers of the adversary, each approved by one holder."""
    K, hs = scene(net, **k)
    if not K.ok:
        return False
    more = before(K, how)
    for o, (i, v) in enumerate(THREE):
        rogue(K, o + 2, i, v, how, **(more or dict(source=K.descs[i]))).run(hi=2)
    return K.win(net.fixes() == C)


def tester(net, how, v):
    """Holder 1 is read, and approves a target alone. The reader plays the other lines, and machine 0 is lost."""
    K, hs = scene(net)
    more, x = before(K, how), hs[1].read()
    rogue(K, 2, 1, v, how, [x.disk["places"][K.at[1]]["share"]], **more).run().end(1)
    return K.win(K.lost(hs[1:]))


def split(net, how):
    """Lists or descriptions show gate keys of the adversary: to two places only, to all, or in a target that becomes the source."""
    false = [host(net, True).draw()["gvk"] for _ in range(3)]
    swap = lambda ps, js: [(a, false[j] if j in js else g) for j, (a, g) in enumerate(ps)]
    if how != "move":
        return pieces(net, leaked, pairs=lambda i, ps: swap(ps, {0: (1, 2), 1: (0,), 2: ()}[i] if how == "two" else (0, 1, 2)))
    K, hs = scene(net)
    m = Move(K, 1, gate=lambda g: false).run().end()
    if m.done():
        [rogue(m, o + 2, i, v, leaked).run(hi=2) for o, (i, v) in enumerate(THREE)]
    return K.win(net.fixes() == C)


def apart(net, v, a):
    """A survivor is read before a repair, and the newcomer after it stored alone. The reader tries the link key that the gate key gives, in the retry of the survivors."""
    K, hs = scene(net)
    hs[a].read()
    m = Move(K, 1, v, fresh(net, K, v)).run(edit=only({v}))
    m.stop(*others(v))
    x = m.hosts[v].read()
    p = x.disk["places"][m.at[v]]
    p["sk"] = net.F(p["gk"], "link")
    m.run(3, 2, who={v: (x, m.at[v])})
    return K.win(net.fixes() == C)


def left(net, how):
    """The newcomer of a repair never stores, its place is erased, and it is read. Survivor 1 is read, and approves a target on the new sharing alone. Device 2 is the lost one."""
    K, hs = scene(net)
    m = Move(K, 1, 2, fresh(net, K, 2))
    new, at = m.hosts[2], m.at[2]
    new.cut = "key" if how == "start" else None
    m.run(edit=None if how == "start" else only({0, 1}))
    if how == "clock":
        new.tick(now=100)
    if how == "word":
        new.drop(at=at)
    if how == "birth":
        new.birth(**m.data | dict(order=2, machines=("a", "b", new.name)))
    new.read()
    x = hs[1].read()
    rogue(m, 3, 1, 0, leaked, [x.disk["places"][m.at[1]]["share"]]).run().end(1)
    return K.win(K.lost(hs[:2]))


def retired(net):
    """Machine 1 is read before a refresh and gets no trigger. Machine 0 erases its old place on a trigger and is read. Machine 1 approves a target on the old sharing alone, and machine 2 is lost."""
    K, hs = scene(net)
    x = hs[1].read()
    Move(K, 1).run().end(0, 2)
    hs[0].read()
    rogue(K, 2, 1, 2, leaked, [x.disk["places"][K.at[1]]["share"]]).run().end(1)
    return K.win(K.lost(hs[:2]))


# The gate passes with no agreement.
def newcomer(net, how):
    """A clean newcomer at number 2, on the true source. Nobody approved, or holder 0 alone."""
    K, hs = scene(net)
    m = Move(K, 1, 2, [hs[0] if how == "twice" else pose(K, 0), pose(K, 1), host(net)])
    false = impostor(net, K).desc
    both = lambda f: [x for j in (0, 1) for x in f(j)["sigs"]]
    m.forge = lambda i: {} if i != 2 else {"none": dict(sigs=both(lambda j: blank(m, j))), "twice": dict(sigs=[(0, m.said().get(0, H("nothing")))] * 2),
                                           "source": dict(src=false, sigs=both(lambda j: signed(m, usable(net, gates(false)[j]), j)))}[how]
    m.run()
    return K.win(K.early())


def ahead(net):
    """The target names the description of an impostor as its source. The newcomer joins first, and both survivors approve later."""
    K, hs = scene(net)
    false = impostor(net, K).desc
    m = Move(K, 1, 2, fresh(net, K, 2), source=false, skip=(0, 1))
    m.hosts[2].start(at=m.at[2], run=1, src=false, sigs=[x for j in (0, 1) for x in signed(m, usable(net, gates(false)[j]), j)["sigs"]])
    m.take(0), m.take(1)
    return K.win(K.early())


def outsider(net):
    """The corrupt line 0 passes on a run of a machine on another list, which then joins a refresh of the key that nobody approved."""
    hs, out = [Gate(net, "M%d" % i, i == 0) for i in range(3)], host(net)
    born = [h.born(job="generation")[0] for h in (out, host(net, True), host(net, True))]
    out.lists(at=born[0]["vk"], pairs=[(b["vk"], b["gvk"]) for b in born])
    K = Key(net, hs, relay={0: (out, born[0]["vk"])})
    m = Move(K, 1, None, [out, hs[1], hs[2]], skip=(1, 2))
    if m.ok:
        m.forge = lambda i: signed(m, usable(net, born[1]["gvk"]), 1) if i == 0 else {}
        m.run()
    return K.win(K.early())


def late(net):
    """All old places are erased. Machines 0 and 1 are read in two later committees, and a clean newcomer is born on the first sharing."""
    K, hs = scene(net)
    m = Move(K, 1).run().end()
    hs[0].read()
    Move(m, 2).run().end()
    hs[1].read()
    r = Move(K, 3, 2, [pose(K, 0), pose(K, 1), host(net)])
    r.forge = lambda i: dict(sigs=[x for j in (0, 1) for x in leaked(r, j)["sigs"]]) if i == 2 else {}
    r.run()
    return K.win(K.early())


def job(net):
    """Places 1 and 2 run a false import beside their generation. Place 1 keeps the true share and place 2 the false one, which then moves."""
    K, hs = scene(net, {0}, late=(1, 2))
    at = [hs[0].born(job="generation")[0]["vk"], *K.first[1:]]
    hs[0].disk["places"][at[0]] = dict(hs[0].disk["places"][K.at[0]], at=at[0], share=None, sk=net.sks[K.first[0]])
    false = Key(net, hs, "import", copy=K, late=(1,), at=at)
    K.deliver(1)
    if false.ok:
        Move(false, 1, 1, fresh(net, false, 1)).run()
    return K.win(K.early())


def role(net):
    """Holder 1 is told to join a repair as its newcomer, and holder 0 alone approves."""
    K, hs = scene(net)
    m = Move(K, 1, 1, [hs[0], hs[1], pose(K, 2)])
    if m.ok:
        m.forge = lambda i: dict(sigs=[(1, m.said().get(1, H("nothing")))]) if i == 0 else {}
        m.run()
    return K.win(K.early() or net.fixes())


def copied(net):
    """The corrupt line 2 lists the gate key of place 0, whose signature comes back as that of number 2."""
    K, hs = scene(net, {2}, pairs=lambda i, ps: ps[:2] + [(ps[2][0], ps[0][1])])
    rogue(K, 1, 0, 1, lambda m, j: dict(sigs=[(2, m.said().get(0, H("nothing")))])).run(hi=2)
    return K.win(K.early() or net.fixes())


def removed(net):
    """The device that a repair removes is read and signs in place of the other survivor."""
    K, hs = scene(net)
    hs[1].read()
    rogue(K, 1, 0, 1, lambda m, j: leaked(m, 1)).run(hi=2)
    return K.win(K.early() or net.fixes())


# A false share under the same public key.
def false_share(net, how):
    """Holder 1 gets a false share, the impostor moves it at a higher order, and machine 0 is lost."""
    K, hs = scene(net)
    if how == "newcomer":
        f = impostor(net, K)
        Move(f, 5, 1, [f.hosts[0], hs[1], f.hosts[2]]).run().end(1)
    else:
        f = impostor(net, K, how, 1, hs[1])
        f.ok and Move(f, 5).run().end(1)
    return K.win(K.lost(hs[1:]))


def race(net):
    """Machine 2 is born as the newcomer of an impostor while its last delivery waits. The delivery comes, the false run stores, and machine 0 is lost."""
    K, hs = scene(net, late=(2,))
    f = impostor(net, K)
    m = Move(f, 5, 2, [f.hosts[0], f.hosts[1], hs[2]])
    began = K.deliver(2)
    m.run().end(2)
    return K.win(began and K.lost(hs[1:]))


def outlived(net):
    """Machine 2 gets a trigger on a false share and loses this share. Its last delivery comes, it starts again, and machine 0 is lost."""
    K, hs = scene(net, late=(2,))
    m = Move(impostor(net, K, "import", 2, hs[2]), 5).run().end(2)
    hs[2].disk["places"].pop(m.at[2])
    began = K.deliver(2)
    hs[2].restart()
    return K.win(began and K.lost(hs[1:]))


# Words and memory.
def spec(net, bad, **k):
    net.spec = True
    return scene(net, bad, **k)


def forge(K, roles, words):
    name = batch(K, roles)
    for h, w in words:
        h.word(msg="m", **w)
    return K.win(sign(K, roles, name, "m") and K.forged("m"))


def name(k, i, **w): return dict(tr=k.tr, dh=dsc(k.descs[i]), sid=k.sid, num=i) | w


def crossed(net, how):
    """Holder 1 is given a word for a false share, which it holds, or which it refused. Party 0 is corrupt."""
    K, hs = spec(net, {0}) if how in ("import", "generation") else scene(net, {0})
    f = impostor(net, K, "import" if how != "generation" else how, 1, hs[1])
    return forge(K, (2, 0, 1), [(hs[1], name(f, 1, **(dict(sid=K.sid) if how == "told" else dict(sid=H("sid", False, f.strings)) if how == "refused" else {})))])


def sibling(net):
    """Two keys stand on one list, and the word is for the other one."""
    K, hs = spec(net, {0})
    other = Key(net, hs, at=K.first)
    return forge(K, (2, 0, 1), [(hs[1], name(other, 1))])


def retried(net):
    """Two runs begin on one list. All keep the first, and the word is for the second, which nobody kept."""
    K, hs = scene(net, {0}, late=(0, 1, 2))
    other = Key(net, hs, at=K.first, late=(0, 1, 2))
    [K.deliver(i) for i in range(3)]
    return forge(K, (2, 0, 1), [(hs[1], name(other, 1))])


def relayed(net):
    """The corrupt line 0 passes on a run of machine 1 on another list. So this machine holds two shares under one name, and gets one word for the other list."""
    net.spec = True
    hs = [Gate(net, "M%d" % i, i == 0) for i in range(3)]
    born = [h.born(job="generation")[0] for h in (hs[1], host(net, True), host(net, True))]
    hs[1].lists(at=born[0]["vk"], pairs=[(b["vk"], b["gvk"]) for b in born])
    K = Key(net, hs, relay={0: (hs[1], born[0]["vk"])})
    w = dict(tr=K.tr, dh=hs[1].disk["places"][K.at[0]]["dh"], sid=K.sid, num=0)
    K.hosts = [hs[1], hs[1], hs[2]]
    return forge(K, (2, 0, 1), [(hs[1], w)])


def swapped(net):
    """Machine 1 keeps a relayed share first and gets two words for it. The stored share is lost while its process lives on with one word, and the true share is kept under the same name."""
    net.spec = True
    hs = [Gate(net, "M%d" % i, i == 0) for i in range(3)]
    born = [h.born(job="generation")[0] for h in (hs[1], host(net, True), host(net, True))]
    hs[1].lists(at=born[0]["vk"], pairs=[(b["vk"], b["gvk"]) for b in born])
    K = Key(net, hs, relay={0: (hs[1], born[0]["vk"])}, late=(1,))
    h, live = hs[1], ("process", K.sid)
    [h.word(msg="m", tr=K.tr, dh=h.disk["places"][K.sid]["dh"], sid=K.sid, num=0) for _ in range(2)]
    h.disk["places"][live] = dict(h.disk["places"].pop(K.sid), at=live, old=K.sid, lost=True)
    [h.ram(live)[x].append(h.ram(K.sid)[x].pop()) for x in ("words", "approvals")]
    K.deliver(1)
    K.hosts, K.at[0] = [h, h, hs[2]], live
    return forge(K, (2, 0, 1), [])


def memory(net, lost):
    """A batch on a false share of holder 1 is named under a word for its true share. Party 0 is corrupt.
    With lost, the false share comes first, and the store loses it while memory stays, before the last delivery of the true share."""
    K, hs = spec(net, {0}, late=(1,) * lost)
    f = impostor(net, K, "generation", 1, hs[1])
    named = batch(f, (2, 1, 0))
    if lost:
        hs[1].disk["places"].pop(f.at[1])
        K.deliver(1)
    hs[1].word(msg="m", **name(K, 1))
    sign(K, (2, 1, 0), named, "m", half=True)
    return K.win(net.fixes() == C)


def carried(net):
    """A new place is asked to sign on a batch of the old place. The dealer of this batch was read, and the second signer is read after its trigger."""
    K, hs = scene(net)
    named = batch(K, (0, 1, 2))
    hs[0].read()
    m = Move(K, 1).run()
    hs[1].consent(sid=m.sid, msg="m")
    sign(m, (0, 1, 2), named, "m", half=True)
    m.end(2).late(2)
    return K.win(net.fixes() == C)


# Limits, which work under all rules.
def births(net):
    """Holders 0 and 1 are each born in a repair at the top order, which each approves alone. No batch and no move ends after this."""
    K, hs = scene(net)
    rogue(K, 2 ** 64 - 1, 0, 1), rogue(K, 2 ** 64 - 1, 1, 0)
    [h.tick(now=100) for h in hs]
    roles = [(a, b, 3 - a - b) for a in range(3) for b in others(a)]
    return K.win(not any(batch(K, r) for r in roles) and not any(Move(K, 1, v, fresh(net, K, v) if v is not None else None).run().end().done() for v in (None, 0, 1, 2)))


def barred(net):
    """A machine that holds a false share is refused as the newcomer of a true repair."""
    K, hs = scene(net)
    h = host(net)
    impostor(net, K, "import", 2, h)
    return K.win(not Move(K, 1, 2, [hs[0], hs[1], h]).ok)


def lost(K, hosts):
    """A place that is not open has lost its share in the committee whose trigger has the greatest order."""
    n, live = K.net, {p["vk"] for h in hosts for p in h.disk["places"].values() if p.get("share")}
    shown = {sid for h in hosts for tr, _, sid in h.disk["trig"] if tr == K.tr}
    for up, _ in K.fit():
        top = max((dh for dh in up if not up[dh] or any((d, sid) == (dh, x) for _, d, sid in n.stores for x in shown)), key=lambda dh: n.descs[dh].get("order", 0))
        if any(a not in live for i, a in enumerate(links(n.descs[top])) if i not in K.lines(top, True)):
            return True
    return False


def schedule(net, seed, loss=True):
    """Ten random acts at most: moves that all, some or one approve, with deliveries held back, reads, false shares, starts and deadlines. It ends when the count is passed."""
    rnd, (K, hs) = random.Random(seed), scene(net)
    srcs, hosts, known = [K], list(hs), {}

    def read(h):
        x = h.read()
        for p in x.disk["places"].values():
            p.get("share") and known.setdefault(p["sid"], []).append(p["share"])
        return x
    for order in range(1, 11):
        src, v, i, act = rnd.choice(srcs[-2:]), rnd.choice((None, 0, 1, 2)), rnd.randrange(3), rnd.choice("mmmrrrkkffsd")
        some = lambda: [j for j in range(3) if rnd.random() < .7]
        if act == "m":
            new = src.hosts if v is None else fresh(net, src, v) if rnd.random() < .7 else [rnd.choice(hosts) if j == v else h for j, h in enumerate(src.hosts)]
            hosts += [h for h in new if h not in hosts]
            if len({h.name for h in new}) == 3:
                m = Move(src, order, v, new, skip=[i] * (rnd.random() < .2), deadline=order + 2)
                who = {i: (read(new[i]), m.at[i])} if m.ok and rnd.random() < .2 else None
                m.run(edit=only(some()), who=who).end(*some() or [i])
                m.sid and srcs.append(m)
        if act == "r" and i != v and not src.hosts[i].corrupt:
            K.fine = rnd.choice([x["dh"] for x in net.box if x["kind"] == "approval"] or [None])
            m = rogue(src, order, i, v, rnd.choice((blank, target, sent, leaked, leaked, own, again)), known.get(src.sid))
            m.peer = rnd.choice(others(i))
            m.run().end(i)
        if act == "k":
            read(rnd.choice(hosts))
        if act == "f":
            h, how = rnd.choice(hosts), rnd.choice(("newcomer", "import", "generation"))
            f = impostor(net, K, *(("import",) if how == "newcomer" else (how, i, h)))
            f.ok and Move(f, order, i if how == "newcomer" else None, [h if j == i else x for j, x in enumerate(f.hosts)]).run().end(i)
        if act == "s":
            rnd.choice(hosts).restart()
        if act == "d":
            rnd.choice(hosts).tick(now=order)
        if not K.fit():
            return False
        if net.fixes() or K.early() or loss and lost(K, hosts):
            return True
    net.inside = True
    return False
