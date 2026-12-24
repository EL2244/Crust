"""Plays for nunatak_refresh_inputs.py on births, descriptions and runs. A play reads messages, public lists and the machines that it has read or holds."""
from _nunatak_refresh_net import *


def epochs(net, order=1, restart=False, a=0, b=1, cut=None, before=None):
    """One machine is read before a refresh, and another once it shows the trigger."""
    K, hs = scene(net)
    before and before(K, hs)
    hs[a].read()
    restart and [h.restart() for h in hs]
    m = Move(K, order).run()
    hs[b].cut = cut
    return m.end().late(b) and net.fixes()


def repaired(net, v, a, then=lambda m: m.run().end(), shown=True):
    """A survivor is read before the birth of a repair, and the newcomer after it has stored."""
    K, hs = scene(net)
    hs[a].read()
    m = Move(K, 1, v, fresh(net, K, v))
    then(m)
    if m.hosts[v].disk["places"].get(m.at[v], {}).get("share"):
        x = m.hosts[v].read()
        shown or m.run(3, 2, who={v: (x, m.at[v])})
    return net.fixes()


def device(net, v, a, late=True):
    """The lost device of number v is read. Survivor a is read after it has stored in the repair, after its trigger or before it."""
    K, hs = scene(net)
    hs[v].read()
    m = Move(K, 1, v, fresh(net, K, v)).run()
    late and m.end()
    hs[a].read()
    return net.fixes()


def older(net):
    """A machine that holds a trigger is born as newcomer on the older source, and is read in the run."""
    K, hs = scene(net)
    hs[1].read()
    m = Move(K, 1).run().end(0)
    r = Move(K, 2, 0).run(hi=2)
    return m.late(0) and net.fixes()


def outlives(net, **data):
    """A waiting place is in a run on the old source when the trigger of another move comes."""
    K, hs = scene(net)
    hs[1].read()
    m = Move(K, 1).run()
    Move(K, 3, **data).run(hi=1)
    return m.end(0).late(0) and net.fixes()


def other_key(net):
    """A birth names the share of one key and the hash of another."""
    X, hs = scene(net)
    Y = Key(net, hs)
    Move(X, 1, tr=Y.tr).run().end()
    return Y.lost(hs)


def swap(net):
    """The survivors 0 and 2 change numbers in a repair of number 1, whose old device is read and whose newcomer cheats."""
    K, hs = scene(net)
    hs[1].read()
    Move(K, 1, 1, [hs[2], Host(net, "X", True), hs[0]]).run(hi=2)
    return net.fixes()


def false_key(net, i):
    """The description lists a key of the adversary at number i, and nobody is read. The adversary signs the messages of place i again under this key,
    holds step 3 back from this place and acknowledges for it. One other machine is lost."""
    K, hs = scene(net)
    sk, vk = net.pair("sig")
    m = Move(K, 1, keys=lambda at: at[:i] + [vk] + at[i + 1:])
    m.ok, said, (a, b) = True, dict(dh=m.dh), others(i)
    again = lambda x: dict(x, auth=net.sign(sk, *hs[a].signed(said, x["kind"], 1, i, x["body"])))
    got = m.run(edit=lambda k, ms: [again(x) if k < 2 and x["frm"] == i else x for x in ms if k < 3 or x["to"] != i]).acks()
    for j, other in ((a, b), (b, a)):
        if other in got:
            hs[j].acks(at=m.at[j], acks=[(i, net.sign(sk, *hs[j].acked(said, m.sid, i))), (other, got[other]["sig"])])
    return K.lost([hs[i], hs[a]])


def stale(net):
    """The thief of a device runs a refresh that was given up, beside a repair."""
    K, hs = scene(net)
    old = Move(K, 1)
    x = hs[2].read()
    r = Move(K, 2, 2, fresh(net, K, 2))
    old.run(who={2: (x, old.at[2])}).end(0, 1)
    return not r.run().end().done()


def stand_in(net, how, v):
    """The adversary has read a survivor before the birth, and answers for a clean newcomer."""
    K, hs = scene(net)
    hs[(v + 1) % 3].read()
    m = Move(K, 1, v, fresh(net, K, v))
    x = Host(net, m.hosts[v].name, True, m.hosts[v].id if how == "key" else None)
    x.lie["copy"] = True
    at = x.birth(**m.data)[0]["vk"]
    x.disk["places"][at].update(desc=m.desc, dh=m.dh)
    true = m.hosts[v].start(at=m.at[v], run=1)

    def edit(k, ms):
        if how == "own":
            return [dict(y, vk=at) if y["frm"] == v and k < 2 else y for y in ms]
        return [y for y in ms if y["frm"] != v] + true if how == "round 1" and k == 0 else ms
    m.run(hi=2, edit=edit, who={v: (x, at)})
    return net.fixes()


def removed(net, restart):
    """A word for the old place is used with the party that a repair removes."""
    K, hs = scene(net, {2})
    name = batch(K, (1, 2, 0))
    hs[0].consent(sid=K.sid, msg="m")
    Move(K, 1, 2, fresh(net, K, 2))
    if restart:
        hs[0].restart(), hs[1].restart(), hs[0].consent(sid=K.sid, msg="m")
        name = batch(K, (1, 2, 0))
    return sign(K, (1, 2, 0), name, "m")


def high(net):
    """The description holds an order far above that of the births."""
    K, hs = scene(net)
    m = Move(K, 1, told=dict(order=10 ** 9)).run().end()
    if m.done():
        hs[0].read()
        return Move(m, 2, srcorder=10 ** 9).run().end().late(1) and net.fixes()


def source(net):
    """Births on the newer sharing, where survivor 0 is exposed. The description names the older one, which this survivor has erased."""
    K, hs = scene(net)
    m = Move(K, 1).run().end(0)
    m.late(0)
    Move(m, 2, 2, fresh(net, K, 2, True), told=dict(src=K.sid, srcorder=0)).run(hi=2)
    return net.fixes()


def counted(net, how):
    K, hs = scene(net)
    m, k = Move(K, 1), 0
    for r in range(1, 6):
        how == "restart" and hs[0].restart()
        k += bool(hs[0].start(at=m.at[0], run=r if how == "up" else 1))
    return k > m.data["cap"]


def bad(K, m, good): return K.net.fixes() or K.false(good) or not K.held(good)


def lists(net, how, harm=bad):
    """The cheater at number 2 shows a copy of the key of place 1, or two keys in two descriptions.
    In "late" place 0 is given a second description before step 3, with the cheater's two keys at numbers 1 and 2, and then stores alone."""
    K, hs = scene(net, {2})
    m = Move(K, 1, keys=(lambda at: at[:2] + at[1:2]) if how == "copy" else None, skip=(1,) if how == "split" else ())
    if how == "copy":
        again = lambda k, ms: ms + [dict(x, frm=2, to=t) for x in ms if x["frm"] == 1 and x["to"] == 0 for t in (0, 1)]
        m.run(edit=again).end(0, 1)
    else:
        at = hs[2].birth(**m.data)[0]["vk"]
        second = m.desc | dict(keys=(m.at[0], at, m.at[2]) if how == "late" else tuple(m.at[:2]) + (at,))
        if how == "late":
            m.run(hi=2)
            hs[0].take(at=m.at[0], desc=second)
            m.rounds(3, 3, only({0}))
            for sid in [x["sid"] for x in net.box if x["kind"] == "ack"]:
                hs[0].acks(at=m.at[0], acks=[(j, net.sign(hs[2].disk["places"][second["keys"][j]]["sk"], *hs[0].acked(dict(dh=H("description", second)), sid, j))) for j in (1, 2)])
        else:
            hs[1].take(at=m.at[1], desc=second), hs[2].take(at=at, desc=second)

            def twin(k, ms):
                m.q += [y for x in ms if x["to"] == 2 for y in hs[2].hear(at=at, **x) or [] if y.get("to") == 1]
                return [x for x in ms if (x["frm"], x["to"], x["dh"]) != (2, 1, m.dh)]
            m.begin(1)
            m.q += [x for x in hs[2].start(at=at, run=1) if x["to"] == 1]
            m.rounds(0, 3, twin).end(0, 1)
    return harm(K, m, hs[:2])


def replayed(net, how, v=None, no=2, frm=1, restart=False):
    """Messages of a stopped run come again in the next one, which has the number no, or go back to their sender."""
    K, hs = scene(net, {2})
    m, old = Move(K, 1, v, fresh(net, K, v) if v is not None else None), []
    m.run(1, 2, lambda k, ms: old.extend(ms) or ms)
    old += m.q
    m.stop()
    restart and [h.restart() for h in m.hosts]
    if how == "run":
        m.run(no, edit=lambda k, ms: [x for x in old if x["kind"] == k and x["frm"] == frm] + ms)
    else:
        m.run(no, edit=lambda k, ms: [dict(x, frm=x["to"], to=x["frm"]) for x in ms if k < 2 and x["to"] != 2] + ms)
    m.end(0, 1)
    return net.fixes() or K.false(m.hosts[:2])


def views(net, c):
    """The cheater sends its peers two messages of round 0."""
    K, hs = scene(net, {c})
    m = Move(K, 1)
    m.begin(1)
    p, j = hs[c].disk["places"][m.at[c]], others(c)[0]
    for x in m.q:
        if (x["frm"], x["to"]) == (c, j):
            x["body"] = (H("another"), x["body"][1])
            x["auth"] = net.sign(p["sk"], *hs[c].signed(p, 0, 1, c, x["body"]))
    m.rounds(0, 3).end(*others(c))
    return bad(K, m, [hs[i] for i in others(c)])


def same_name(net):
    """A second refresh stores at one place only, and another machine is lost."""
    K, hs = scene(net)
    m = Move(K, 1).run().end()
    Move(m, 2).run(edit=only({0}))
    return K.lost([hs[0], hs[2]])


def cheat(net, c, v, lie, edit=None, more=None, harm=None):
    """A cheater holds number c in both committees. True if an honest place stores what is false, or if the key shows. harm names a narrower gain."""
    K, hs = scene(net, {c})
    m = Move(K, 1, v, fresh(net, K, v, c == v) if v is not None else None)
    x, good = m.hosts[c], [h for i, h in enumerate(m.hosts) if i != c]
    lie(K, m, x)
    m.begin(1)
    m.rounds(0, 1)
    more and more(K, m, x)
    m.rounds(2, 3, edit and (lambda k, ms: edit(K, m, x, k, ms))).end(*others(c))
    return harm(K, good) if harm else net.fixes() or K.false(good)


def none(K, m, x): pass
def parts(K, m, x): x.lie["part"] = {others(m.hosts.index(x))[0]: H("another part")}
def piece(K, m, x): shifted(x, K.sid, 3 - m.v - m.hosts.index(x))
def salt(K, m, x): shifted(x, K.sid, 3 - m.v - m.hosts.index(x), "salt")
def low(K, m, x): x.lie["public"] = {m.v: dict(pk=K.pk, t0=H("false"))}
def stranger(K, m, x): x.lie["public"] = {m.v: dict(pk=H("false"), t0=K.t0)}
def false_hash(K, m, x): x.lie["hash"] = {others(m.hosts.index(x))[0]: (H(0), H(1))}


def flip(K, m, x, k, ms):
    """The cheater moved a piece, and fits the hash that the other survivor sends under its pad."""
    c, sh = m.hosts.index(x), x.disk["places"][K.sid]["share"]
    b = 3 - c - m.v
    true, false = seal(sh["salt"][b], tuple(y - 1 for y in sh["s"][b])), seal(sh["salt"][b], sh["s"][b])
    fit = lambda w: w[:2 + C] + tuple(xor(xor(y, t), f) for y, t, f in zip(w[2 + C:4 + C], true, false)) + w[4 + C:]
    return [dict(y, body=fit(y["body"])) if (k, y["frm"], y["to"]) == (2, b, m.v) else y for y in ms]


def mirror(K, m, x, k, ms):
    """Each honest place gets its own message back in place of its peer's."""
    c = m.hosts.index(x)
    if k == 2:
        own = x.ram(m.at[c])["run"]["parts"][c]
        x.lie.update(sigma={j: own for j in others(c)}, hash={j: 3 - c - j for j in others(c)})
    return [y if c in (y["frm"], y["to"]) else dict(y, frm=y["to"], to=y["frm"]) for y in ms]


def twice(K, m, x, k, ms):
    """The cheater sends a second part after the tag of the honest peer has passed."""
    c = m.hosts.index(x)
    i = others(c)[0]
    if k == 2:
        x.run = x.ram(m.at[c])["run"]
        return ms
    [m.give(y) for y in ms if (y["frm"], y["to"]) != (c, i)]
    p, r, box = x.disk["places"][m.at[c]], x.run, len(K.net.box)
    x.lie["part"] = {i: H("second part")}
    x.send(p, r, 2, i, (H("second part"),)), x.send(p, r, 3, i, seal(r["salt"][i], x.moved(r, i, r["shift"][0])))
    return K.net.box[box:box + 2]


def one_stream(K, m, x, k, ms):
    """The cheater knows the part of one honest place, and tries the head of its pad as the key of the tag."""
    c, n = m.hosts.index(x), K.net
    i, j = others(c)
    if k == 2:
        [m.give(y) for y in ms if y["to"] == c]
        part = x.ram(m.at[c])["run"]["parts"][j]
        x.lie["sigma"] = {i: xor(xor(x.view(x.disk["places"][m.at[c]], x.ram(m.at[c])["run"], j), part), H("new"))}
        forge = lambda y: dict(y, body=(xor(xor(y["body"][0], part), H("new")),), auth=H(xor(y["body"][0], part), (H("new"),), ()))
        return [forge(y) if (y["frm"], y["to"]) == (j, i) else y for y in ms if y["to"] != c]
    return ms


# The store, the trigger, erasure and signing.
def stalled(how):
    """The first run of a repair goes as far as step 2, and the second one stores."""
    def then(m):
        m.run(1, 2)
        if how == "timeout":
            m.stop()
        if how == "tag":
            m.rounds(3, 3, lambda k, ms: [dict(x, auth=H("false")) for x in ms])
        m.run(2).end()
    return then


def alone(cut=None):
    """Step 3 reaches the newcomer only, and the survivors time out."""
    def then(m):
        m.hosts[m.v].cut = cut
        m.run(edit=only({m.v})).stop(*others(m.v))
    return then


def early(net):
    """The power fails at place 0 once it has signed, before its link key goes and its share is written. The cheater at number 2 then withholds."""
    K, hs = scene(net, {2})
    m = Move(K, 1)
    hs[0].cut = "signed"
    m.run().end(1)
    return K.lost(hs[:2])


def half_stored(net):
    """The power fails at place 0 between share and acknowledgement. It gets a trigger, the deadline passes, and machine 1 is lost."""
    K, hs = scene(net)
    m = Move(K, 1)
    hs[0].cut = "share"
    m.run().end(0)
    hs[0].tick(now=100)
    return K.lost([hs[0], hs[2]])


def half_new(net, v, lost):
    """The power fails at the newcomer of a repair between share and acknowledgement. It gets both acknowledgements, its deadline passes, and one survivor is lost."""
    K, hs = scene(net)
    m = Move(K, 1, v, fresh(net, K, v))
    m.hosts[v].cut = "share"
    m.run().end(v)
    m.hosts[v].tick(now=100)
    return K.lost([h for j, h in enumerate(m.hosts) if j != lost])


def trigger(net, how):
    """Place 0 is shown acknowledgements that are no trigger. One other machine fails."""
    K, hs = scene(net, {2} if how in ("twice", "unstored") else ())
    m = Move(K, 1).run(edit=only({"twice": {0, 2}, "unstored": {1, 2}, "order": {0, 1, 2}}.get(how, {0})))
    got, keys = m.acks(), [net.pair("sig") for _ in range(3)]
    if how == "twice":
        hs[0].acks(at=m.at[0], acks=[(2, got[2]["sig"])] * 2)
    if how == "unstored":
        m.end(0, sid=m.sid)
    if how == "order":
        m.end(0, order=10 ** 9)
    if how in ("false", "keys"):
        hs[0].acks(at=m.at[0], acks=[(j, net.sign(keys[j][0], *hs[0].acked(dict(dh=m.dh), m.sid, j))) for j in (1, 2)], **(dict(vk=[k[1] for k in keys]) if how == "keys" else {}))
    return K.lost(hs[:2])


def renamed(net):
    """Place 0 is read while it waits and stores in the first run. The reader answers for it in the second one."""
    K, hs = scene(net)
    m = Move(K, 1)
    x = hs[0].read()
    m.run(edit=only({0})).stop(1, 2)
    m.run(2, who={0: (x, m.at[0])}).end()
    return not K.held(hs[1:]) or K.false(hs[1:])


def expired(net, how):
    K, hs = scene(net)
    m = Move(K, 1).run().end()
    [h.tick(now=100) if how == "clock" else h.drop(at=a) for h, a in zip(hs, m.at)]
    return K.lost(hs)


def waiting(net, now=100):
    """A refresh is given up, and its deadline is 100. At the time now machine 0 is read, the reader runs it, and machine 2 is lost."""
    K, hs = scene(net)
    m = Move(K, 1)
    [h.tick(now=now) for h in hs]
    x = hs[0].read()
    if m.at[0] in x.disk["places"]:
        m.run(who={0: (x, m.at[0])}).end(1, 2)
    return K.lost(hs[:2])


def in_flight(K, hs):
    name = batch(K, (2, 1, 0))
    hs[1].consent(sid=K.sid, msg="m")
    sign(K, (2, 1, 0), name, "m", half=True)


def approved(K, hs): hs[1].consent(sid=K.sid, msg="m")


def mixed(net):
    """A new place is asked to sign on a batch of the old place. The dealer of this batch was read, and the second signer is read after its trigger."""
    K, hs = scene(net)
    name = batch(K, (0, 1, 2))
    hs[0].read()
    m = Move(K, 1).run()
    hs[1].consent(sid=m.sid, msg="m")
    sign(m, (0, 1, 2), name, "m", half=True)
    return m.end(2).late(2) and net.fixes()


def doubled(net):
    K, hs = scene(net)
    m = Move(K, 1).run()
    names = [batch(x, (2, 0, 1)) for x in (K, m)]
    [h.consent(sid=m.sid, msg="m") for h in hs[:2]]
    return all([sign(x, (2, 0, 1), name, "m") for x, name in zip((K, m), names)])


def planted(net, c):
    """The cheater leaves a false hash at place i in a refresh, and moves piece i in the next repair."""
    K, hs = scene(net, {c})
    i, j = others(c)
    m, x = Move(K, 1), hs[c]
    m.begin(1)
    m.rounds(0, 1)
    r, got = x.ram(m.at[c])["run"], [y for y in m.q if y["to"] == c]
    m.q = [y for y in m.q if y["to"] != c]
    m.give(got[0])
    k = len(net.box)
    m.give(got[1])
    m.q = [y for y in m.q if (y["kind"], y["frm"], y["to"]) != (3, c, i)]
    x.send(x.disk["places"][m.at[c]], r, 3, i, seal(r["salt"][i], tuple(y + 1 for y in x.moved(r, i, r["shift"][0]))))
    m.q.append(net.box[-1])
    if not m.rounds(2, 3).end().shows(i):
        return False
    shifted(x, m.at[c], i)
    n = Move(m, 2, j, fresh(net, m, j)).run().end()
    return n.shows(i) and K.moved([n.hosts[i], n.hosts[j]])


def fed(net, v):
    """The newcomer is read in the run of its repair, and the reader makes it store one false piece under the true name. Gives the key and the move."""
    K, hs = scene(net)
    m = Move(K, 1, v, fresh(net, K, v))
    m.begin(1)
    m.rounds(0, 1)
    new, at, (a, b) = m.hosts[v], m.at[v], others(v)
    x, twin, two = new.read(), new.read(), m.q
    true = [z for y in two if y["to"] == v for z in twin.hear(at=at, **y) or []]
    got, r, p = twin.ram(at)["run"]["got"][2], x.ram(at)["run"], x.disk["places"][at]
    moved = tuple(z + 1 for z in got[a][1:1 + C])
    for frm, body in ((a, got[a][:1] + moved + got[a][1 + C:]), (b, got[b][:2 + C] + seal(got[a][1 + C], moved) + got[b][4 + C:])):
        pk, mk = x.keys(r, 3 - v - frm, 2, frm)
        y = dict(kind=2, dh=m.dh, frm=frm, to=v, body=net.pad(pk, body)[0], auth=H(mk, body, ()))
        x.hear(at=at, **y), new.hear(at=at, **y)
    echo = [z for y in two if y["to"] != v for z in m.give(y) or []]
    [m.give(y) for y in echo + true if y["to"] != v]
    for y in echo:
        if y["to"] == v:
            pk, mk = x.keys(r, 3 - v - y["frm"], 3, y["frm"])
            new.hear(at=at, **dict(y, auth=H(mk, net.pad(pk, y["body"], True)[0], x.heads(p, r, y["frm"]))))
    m.q = []
    return K, m.rounds(4, 3).end()


def false_piece(net, v):
    """A refresh follows, with nobody open."""
    K, m = fed(net, v)
    assert m.done()
    n = Move(m, 2).run().end()
    return bool(n.sid) and not K.sound(K.shares(n.hosts)[n.sid])


def remark(net):
    """A repair of number 2 is given up, one of number 1 is born, and the removed party 2 asks party 0 to sign."""
    K, hs = scene(net, {2})
    name = batch(K, (1, 2, 0))
    hs[0].consent(sid=K.sid, msg="m")
    Move(K, 1, 2, fresh(net, K, 2)), Move(K, 2, 1, fresh(net, K, 1))
    return sign(K, (1, 2, 0), name, "m")


def late_first(net):
    """Machine 2 has kept nothing and is the newcomer of its own repair. The last delivery of key generation comes after the trigger."""
    K, hs = scene(net)
    share = hs[2].disk["places"].pop(K.sid)["share"]
    hs[2].disk["noted"].pop(K.tr)
    hs[0].read()
    m = Move(K, 1, 2, hs).run().end()
    hs[2].first(sid=K.sid, share=share)
    return m.late(2) and net.fixes()


def shape(net, how):
    """A list that names machine 0 twice, or a newcomer that is no number, beside the cheater at number 2."""
    K, hs = scene(net, {2})
    m = Move(K, 1, 1, [hs[0], hs[0], hs[2]]) if how == "twice" else Move(K, 1, 7, hs)
    m.run().end(0, 1)
    return bad(K, m, hs[:2])


def emptied(net, v):
    """The power fails at the newcomer after its link key went, and it is read after the start."""
    K, hs = scene(net)
    hs[(v + 1) % 3].read()
    m = Move(K, 1, v, fresh(net, K, v))
    m.hosts[v].cut = "key"
    m.run()
    m.hosts[v].read()
    return net.fixes()


def foreign(net, v, how):
    """The newcomer of a repair of key X holds a place of key Y and is read in the run. The reader makes it store the public key of Y under the true name. One other holder of Y is lost."""
    X, hs = scene(net)
    new = fresh(net, X, v)
    Y = Key(net, [new[v] if i == v else Host(net, "Y%d" % i) for i in range(3)])
    m = Move(X, 1, v, new, **(dict(tr=Y.tr) if how == "birth" else {}))
    if not m.ok:
        return False
    m.begin(1)
    m.rounds(0, 1)
    h, at, a = new[v], m.at[v], min(others(v))
    x, twin, two = h.read(), h.read(), m.q
    true = [z for y in two if y["to"] == v for z in twin.hear(at=at, **y) or []]
    got, r, p = twin.ram(at)["run"]["got"][2], x.ram(at)["run"], x.disk["places"][at]
    for frm in others(v):
        body = got[frm][:4 + C] + (Y.pk, Y.t0) * (frm == a)
        pk, mk = x.keys(r, 3 - v - frm, 2, frm)
        y = dict(kind=2, dh=m.dh, frm=frm, to=v, body=net.pad(pk, body)[0], auth=H(mk, body, ()))
        x.hear(at=at, **y), h.hear(at=at, **y)
    echo = [z for y in two if y["to"] != v for z in m.give(y) or []]
    [m.give(y) for y in echo + true if y["to"] != v]
    for y in echo:
        if y["to"] == v:
            pk, mk = x.keys(r, 3 - v - y["frm"], 3, y["frm"])
            h.hear(at=at, **dict(y, auth=H(mk, net.pad(pk, y["body"], True)[0], x.heads(p, r, y["frm"]))))
    m.q = []
    m.rounds(4, 3).end(v)
    return Y.lost([h, Y.hosts[(v + 1) % 3]])
