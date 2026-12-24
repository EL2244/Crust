"""Nunatak's refresh and repair: plays of the limits in section 7 of proofs/nunatak-refresh.md.

Run: python3 nunatak_refresh_limits.py
The machines, the network and the judges are those of nunatak_refresh_inputs.py. KEM, signatures, hashes, key generation and the tags of signing are ideal, and the key has two values, which are forms over a small field.
Machines keep all rules of the steps and tables. Operators and callers make the slips that the limits name.
Each limit has a play and a control. The control is the same move with the change that its line names, and it must gain nothing.
The key shows if the view fixes both of its values. It is lost if, once their runs have timed out, the machines that are left could not form one value from all that they hold and all messages.
Each line ends with the verdict of the judge of (B) on the play, and for a loss with that of (A). A play that shows the key must leave (B), and one that loses it must leave (B) or (A). The last line is on section 3, at the sizes of ML-DSA-65.
"""
import sys
from functools import partial as P

import _fips204 as fips
from _nunatak_refresh_plays import *

TOP = 2 ** 64 - 1
ROLES = [(d, *e) for d in range(3) for e in (others(d), others(d)[::-1])]
PAIRS = [(i, j) for i in range(3) for j in others(i)]
anyone = lambda net, name: Host(net, name, True)
swap_in = lambda hosts, i, h: [h if j == i else x for j, x in enumerate(hosts)]


def usable(K):
    """Some set of roles prepares a batch and signs."""
    return any(signs(K, r, "m%d%d" % r[:2]) for r in ROLES)


def named(K, sid):
    """The public data of a key, with another name for the source of a move."""
    out = copy.copy(K)
    out.sid = sid
    return out


def pose(K, src, j, known=None):
    """A machine of the adversary that claims number j of a sharing, on values of its own or on those of a share that it has read. Two such machines agree on them."""
    x, s, salt = anyone(K.net, "X%d" % j), (Lin(1),) * C, H("salt")
    of = lambda field, own: {J: (known or {}).get(field, {}).get(J, own) for J in others(j)}
    share = dict(num=j, pk=K.pk, t0=K.t0, hash=seal(salt, s), s=of("s", s), K=of("K", H("pair")), salt=of("salt", salt))
    x.disk["places"][src] = dict(at=src, tr=K.tr, order=0, srcorder=-1, num=j, share=share, sid=src, ack=True, deadline=None, sk=None)
    return x


def older(net, i, j, newest):
    """Machine j is read, the trigger of a refresh reaches machine i alone, and the adversary takes i. It claims a lost disk and is the newcomer of a repair."""
    K, hs = scene(net)
    hs[j].read()
    m = Move(K, 1).run().end(i)
    hs[i].read()
    Move(m if newest else K, 2, i, swap_in(hs, i, anyone(net, hs[i].name))).run(hi=2)
    return net.fixes()


def stopped(net, i, j, false):
    """After a refresh with no trigger, survivor j holds a false piece in its newer share. The repair of number i starts from this share."""
    K, hs = scene(net, {j})
    m = Move(K, 1).run()
    false and shifted(hs[j], m.at[j], 3 - i - j)
    return not Move(m, 2, i, fresh(net, m, i)).run().end().shows(i)


def liar(net, v, a, read):
    """Survivor a cheats, and holds the lost device or not."""
    K, hs = scene(net, {a})
    read and hs[v].read()
    Move(K, 1, v, fresh(net, K, v)).run().end()
    return net.fixes()


def retired(net, v, a, told):
    """Numbers v and a are replaced in turn. The trigger of the first repair is held back from machine a. Both retired devices are read."""
    K, hs = scene(net)
    m = Move(K, 1, v, fresh(net, K, v)).run().end(*(range(3) if told else others(a)))
    assert Move(m, 2, a, fresh(net, m, a)).run().end().done()
    hs[v].read(), hs[a].read()
    return net.fixes()


def abandoned(net, v, a, stores):
    """Survivor a stores in a repair that is given up, and is read. A second repair ends. Then the newcomer of the first one is read."""
    K, hs = scene(net)
    m = Move(K, 1, v, fresh(net, K, v)).run(edit=only({a, v} if stores else {a}))
    m.stop()
    hs[a].read()
    m.hosts[v].tick(now=100)
    assert Move(K, 2, v, fresh(net, K, v), deadline=200).run().end().done()
    m.hosts[v].read()
    return net.fixes()


def destroyed(net, v, a, kept):
    """A healthy machine is replaced. Step 3 never arrives, and survivor a is lost."""
    K, hs = scene(net)
    m = Move(K, 1, v, fresh(net, K, v)).run(hi=2)
    return K.lost([hs[3 - v - a], m.hosts[v]] + [hs[v]] * kept)


def played(net, i, lost, now):
    """A refresh waits, with its deadline at 100. Machine i is read at the time now, the reader runs its place, and one other machine is lost."""
    K, hs = scene(net)
    m = Move(K, 1)
    [h.tick(now=now) for h in hs]
    x = hs[i].read()
    if m.at[i] in x.disk["places"]:
        m.run(who={i: (x, m.at[i])}).end(*others(i))
    return K.lost([h for j, h in enumerate(hs) if j != lost])


def fed_part(net, i):
    """Place i of a refresh is read in the run. The reader sends it another part, so that it stores false pieces under the true name."""
    K, hs = scene(net)
    m = Move(K, 1)
    m.begin(1)
    m.rounds(0, 1)
    at, x, twin, two = m.at[i], hs[i].read(), hs[i].read(), m.q
    true = [z for y in two if y["to"] == i for z in twin.hear(at=at, **y) or []]
    got, r, p = twin.ram(at)["run"]["got"][2], x.ram(at)["run"], x.disk["places"][at]
    for frm in others(i):
        body, (pk, mk) = (H("another part"),) if frm == min(others(i)) else got[frm], x.keys(r, 3 - i - frm, 2, frm)
        y = dict(kind=2, dh=m.dh, frm=frm, to=i, body=net.pad(pk, body)[0], auth=H(mk, body, ()))
        x.hear(at=at, **y), hs[i].hear(at=at, **y)
    echo = [z for y in two if y["to"] != i for z in m.give(y) or []]
    [m.give(y) for y in echo + true if y["to"] != i]
    for y in echo:
        if y["to"] == i:
            pk, mk = x.keys(r, 3 - i - y["frm"], 3, y["frm"])
            hs[i].hear(at=at, **dict(y, auth=H(mk, net.pad(pk, y["body"], True)[0], x.heads(p, r, y["frm"]))))
    m.q = []
    return K, m.rounds(4, 3).end()


def unread(net, i, repair):
    """With no read the network changes the same value under its pad."""
    K, hs = scene(net)
    a = min(others(i))
    change = lambda body: tuple(y + 1 if isinstance(y, Lin) else y for y in body) if repair else (xor(body[0], H("change")),)
    return K, Move(K, 1, i if repair else None, fresh(net, K, i) if repair else None).run(edit=lambda k, ms: [dict(x, body=change(x["body"])) if (k, x["frm"], x["to"]) == (2, a, i) else x for x in ms]).end()


def false_share(net, i, repair, read):
    """Place i stores a false share under the true name, and all three hold the trigger."""
    K, m = (fed if repair else fed_part)(net, i) if read else unread(net, i, repair)
    return m.done() and K.false(m.hosts)


def shows_up(net, i, repair, read, then):
    """After the move place i signs in each set of roles that has it as a signer, or it joins the next refresh. True if one of these fails."""
    if read:
        K, m = (fed if repair else fed_part)(net, i)
    else:
        K, hs = scene(net)
        m = Move(K, 1, i if repair else None, fresh(net, K, i) if repair else None).run().end()
    return not all([signs(m, r, "m%d%d" % r[:2]) for r in ROLES if r[0] != i]) if then == "sign" else not Move(m, 2).run().end().done()


def leaving(net, born):
    """A consent reaches the old place of machine 0. The party at number 2, which is being replaced, signs with it."""
    K, hs = scene(net, {2})
    name = batch(K, (1, 2, 0))
    hs[0].consent(sid=K.sid, msg="m")
    born and Move(K, 1, 2, fresh(net, K, 2))
    return sign(K, (1, 2, 0), name, "m")


def twice_told(net, both):
    """The callers take one consent to both live places of their machines, or to the one that it names."""
    K, hs = scene(net)
    m = Move(K, 1).run()
    names = [batch(x, (2, 0, 1)) for x in (K, m)]
    [h.consent(sid=x.sid, msg="m") for h in hs[:2] for x in ((K, m) if both else (m,))]
    return all([sign(x, (2, 0, 1), name, "m") for x, name in zip((K, m), names)])


def word(h, sid, msg, tag):
    """The caller of a machine passes a consent on if it carries a tag under the secret for approvals."""
    tag == H(h.disk["words"], sid, msg) and h.consent(sid=sid, msg=msg)


def lasting(net, i, j, renewed):
    """Machine j is read before a refresh, and the adversary takes machine i after its trigger. It tags a message that nobody approved, and signs with j."""
    K, hs = scene(net)
    for h in hs:
        h.disk["words"] = h.fresh()
    secret = hs[j].read().disk["words"]
    m = Move(K, 1).run().end()
    for h in hs if renewed else ():
        h.disk["words"] = h.fresh()
    x, roles = hs[i].read(), (3 - i - j, i, j)
    name = batch(m, roles, {i: x})
    word(hs[j], m.sid, "never approved", H(secret, m.sid, "never approved"))
    return sign(m, roles, name, "never approved", {i: x})


def counts(net, held):
    """The network holds the triggers of three refreshes back. One read then shows four live places."""
    m, hs = scene(net)
    for order in (1, 2, 3):
        m = Move(m, order).run()
        held or m.end()
    return len(hs[0].read().disk["places"]) == 4


def capped(net, cap):
    """The network starts five runs of one target, and three of them are joined."""
    K, hs = scene(net)
    m = Move(K, 1, cap=cap)
    return sum(bool(hs[0].start(at=m.at[0], run=r)) for r in range(1, 6)) == 3


def stock(net, v, dealer):
    """A batch is ready before births at the highest order at both survivors. It still signs if number v dealt it."""
    K, hs = scene(net)
    roles = (dealer, *others(dealer))
    name = batch(K, roles)
    Move(K, TOP, v, fresh(net, K, v))
    [hs[i].consent(sid=K.sid, msg="m") for i in roles[1:]]
    return sign(K, roles, name, "m")


def births(net, v, order):
    """Births with no description at both survivors. Their deadline passes. Then the operators try a repair and a refresh, and callers try new batches in all roles."""
    K, hs = scene(net)
    data = dict(tr=K.tr, src=K.sid, srcorder=0, v=v, machines=tuple("N" if i == v else h.name for i, h in enumerate(hs)), deadline=100, cap=3, order=order)
    [hs[i].birth(**data) for i in others(v)]
    [h.tick(now=100) for h in hs]
    if usable(K):
        return False
    moves = [Move(K, min(order + 1 + k, TOP), w, fresh(net, K, w) if w is not None else None, deadline=200).run().end() for k, w in enumerate((v, None))]
    return not any(m.ok and m.done() and usable(m) for m in moves)


def withheld(net, v, a, silent):
    """Number v is lost, and survivor a cheats. It sends nothing in the repair, or it takes part and then leaves."""
    K, hs = scene(net, {a})
    m = Move(K, 1, v, fresh(net, K, v)).run(edit=lambda k, ms: [x for x in ms if not (silent and k >= 2 and x["frm"] == a)]).end()
    return K.lost([hs[3 - v - a], m.hosts[v]])


def no_batch(net, v, ended):
    """Number v is replaced, and its old device still answers. Callers try batches in all roles, on the old and on the new places, while the repair runs or after its end."""
    K, hs = scene(net)
    m = Move(K, 1, v, fresh(net, K, v)).run(hi=3 if ended else 2).end()
    return not any([batch(x, r) for x in (K, m) for r in ROLES])


def heir(net, v, read):
    """The newcomer is corrupt from the start, and one place of the source was read."""
    K, hs = scene(net)
    hs[read].read()
    Move(K, 1, v, fresh(net, K, v, True)).run().end()
    return net.fixes()


class Tagged(Host):
    """A machine under the rule on tags: an old place sends nothing of steps 2 and 3 before the tag of one other old place has passed."""

    def tag(s, p, pair, frm, run): return s.net.F(pair, "vouch", frm, p["dh"], run)

    @act("at", "run", "frm", "tag")
    def vouched(s, at, run, frm, tag):
        p = s.place(at)
        if frm in others(p["num"]) and frm != p["v"] and tag == s.tag(p, s.place(p["old"])["share"]["K"][3 - p["num"] - frm], frm, run):
            p["vouched"] = run

    def send(s, p, r, kind, to, body):
        if p["old"] and p.get("vouched") != r["no"]:
            raise Refused("no tag")
        super().send(p, r, kind, to, body)


def forged_tag(net, i, lost, read):
    """Holder i keeps the rule on tags. Its reader forms the tag of a peer, plays both peers in a refresh and acknowledges for them. One other holder is lost."""
    hs = [Tagged(net, "M%d" % x) for x in range(3)]
    K, j = Key(net, hs), min(others(i))
    known = hs[i].read().disk["places"][K.sid]["share"] if read else None
    m = Move(K, 1, None, [hs[i] if x == i else pose(K, K.sid, x, known) for x in range(3)])
    hs[i].vouched(at=m.at[i], run=1, frm=j, tag=hs[i].tag(dict(dh=m.dh), m.hosts[j].disk["places"][K.sid]["share"]["K"][3 - i - j], j, 1))
    m.run().end(i)
    return K.lost([h for x, h in enumerate(hs) if x != lost])


def true_tags(net, v):
    """An honest move under the rule on tags ends."""
    hs = [Tagged(net, "M%d" % x) for x in range(3)]
    K = Key(net, hs)
    m = Move(K, 1, v, fresh(net, K, v) if v is not None else None)
    for i in set(range(3)) - {v}:
        j = min(set(others(i)) - {v})
        hs[i].vouched(at=m.at[i], run=1, frm=j, tag=hs[j].tag(dict(dh=m.dh), hs[j].named(K.sid)["share"]["K"][3 - i - j], j, 1))
    return m.run().end().done() and usable(m)


def three_repairs(net, n, kind=Host):
    """Each holder alone is born into a repair whose other survivor and newcomer are machines of the adversary. No holder is read."""
    hs = [kind(net, "M%d" % x) for x in range(3)]
    K = Key(net, hs)
    for i in range(n):
        v, j = (i + 1) % 3, (i + 2) % 3
        Move(K, 1 + i, v, [hs[i] if x == i else anyone(net, "N") if x == v else pose(K, K.sid, j) for x in range(3)]).run(hi=2)
    return net.fixes()


class Careful(Host):
    """A machine with one more test: it stores a share only if no other place stands under this key, or if the move was born on a stored share."""

    def store(s, p, r, h):
        if not p["old"] and any(q is not p and q.get("share") and s.keyof(q) == p["tr"] for q in s.disk["places"].values()):
            raise Refused("another place")
        super().store(p, r, h)


def impostor(net, v, lost, kind):
    """The holder of number v is born as the newcomer of a repair whose two survivors are machines of the adversary. One other holder is lost."""
    hs = [kind(net, "M%d" % i) for i in range(3)]
    K, src = Key(net, hs), H("a name of the impostor")
    Move(named(K, src), 1, v, [hs[v] if x == v else pose(K, src, x) for x in range(3)]).run().end(v)
    return K.lost([h for j, h in enumerate(hs) if j != lost])


def false_first(net, v, lost, kind=Host, first=True):
    """Two corrupt peers end a key generation with a machine under the public key of a true key. The machine also stores as newcomer of a true repair, whose trigger is held back from it.
    The peers then refresh the false sharing at a higher order, and the true place goes. One other holder is lost. The old device is kept until three acknowledgements of the repair exist. first says that the false share comes before the true one."""
    K, hs = scene(net)
    src, new = H("a second generation"), kind(net, "N")
    peers = {x: pose(K, src, x) for x in range(3)}
    keep = lambda: new.first(sid=src, share=peers[v].disk["places"][src]["share"])
    first and keep()
    m = Move(K, 1, v, swap_in(hs, v, new)).run().end(*others(v))
    first or keep()
    Move(named(K, src), 2, None, [new if x == v else peers[x] for x in range(3)]).run().end(v)
    return K.lost([h for j, h in enumerate(m.hosts) if j != lost] + [hs[v]] * (len(m.acks()) < 3))


def outage(net, a, b, held):
    """Machine a is read before a refresh and machine b after it. The network holds the trigger back from b."""
    K, hs = scene(net)
    hs[a].read()
    Move(K, 1).run().end(*(others(b) if held else range(3)))
    hs[b].read()
    return net.fixes()


def silent(net, a, b, mute):
    """The same reads. The network delivers all, and the third machine loses power before it stores, so it never acknowledges."""
    K, hs = scene(net)
    hs[a].read()
    m = Move(K, 1)
    hs[3 - a - b].cut = "key" if mute else None
    m.run().end()
    hs[b].read()
    return net.fixes()


def retry(net, i, stored):
    """The first run ends at place i alone, or at no place. A second run of the same target follows."""
    K, hs = scene(net)
    m = Move(K, 1).run(edit=only({i} if stored else set()))
    m.stop()
    return not m.run(2).end().done()


pairs = lambda f, **k: [P(f, **dict(zip(f.__code__.co_varnames[1:3], x)), **k) for x in PAIRS]
each = lambda f, **k: [P(f, **{f.__code__.co_varnames[1]: i}, **k) for i in range(3)]
KEY, LOST, YES = "key", "lost", "yes"
shares = lambda f, **k: [P(f, i=i, repair=r, **k) for i in range(3) for r in (False, True)]
LIMITS = [
    ("a repair from an older source gives the key", KEY, pairs(older, newest=False), "from the newest source", pairs(older, newest=True)),
    ("a false newer share at a survivor stops the repair from it", YES, pairs(stopped, false=True), "with a true share", pairs(stopped, false=False)),
    ("a lost device and a survivor that is read before its trigger give the key", KEY, pairs(device, late=False), "read after its trigger", pairs(device, late=True)),
    ("a lost device and a survivor that cheats give the key", KEY, pairs(liar, read=True), "with the device destroyed", pairs(liar, read=False)),
    ("two retired devices give the key if a trigger is held back between them", KEY, pairs(retired, told=False), "retired after the trigger", pairs(retired, told=True)),
    ("a newcomer that stored in an abandoned repair and one read survivor give the key", KEY, pairs(abandoned, stores=True), "a newcomer that did not store", pairs(abandoned, stores=False)),
    ("a healthy device that is destroyed early and one loss end the key", LOST, pairs(destroyed, kept=False), "with the device kept", pairs(destroyed, kept=True)),
    ("one read beside a waiting place and one loss end the key", LOST, pairs(played, now=99), "read after the deadline", pairs(played, now=100)),
    ("a reader in a run makes a place store a false share", YES, shares(false_share, read=True), "with no read", shares(false_share, read=False)),
    ("signing with such a share fails in some roles", YES, shares(shows_up, read=True, then="sign"), "with a true share", shares(shows_up, read=False, then="sign")),
    ("the next refresh stops on such a share", YES, shares(shows_up, read=True, then="move"), "on a true share", shares(shows_up, read=False, then="move")),
    ("a consent at an old place serves the party that is being replaced", YES, [P(leaving, born=False)], "after the birth into the repair", [P(leaving, born=True)]),
    ("a consent at both live places gives two signatures", YES, [P(twice_told, both=True)], "at the place that it names", [P(twice_told, both=False)]),
    ("a lasting secret for approvals gives a signature that nobody approved", YES, pairs(lasting, renewed=False), "with a new secret", pairs(lasting, renewed=True)),
    ("the network sets the number of runs up to a cap of three", YES, [P(capped, cap=3)], "under a cap of one", [P(capped, cap=1)]),
    ("held triggers make one read show four live places", YES, [P(counts, held=True)], "with triggers", [P(counts, held=False)]),
    ("births at the highest order at two machines end batches and moves", YES, each(births, order=TOP), "at a low order", each(births, order=1)),
    ("a batch that the marked number dealt before such births still signs", YES, [P(stock, v=v, dealer=v) for v in range(3)], "one in which it signs", pairs(stock)),
    ("after a loss, a survivor that withholds its piece ends the key", LOST, pairs(withheld, silent=True), "if it takes part", pairs(withheld, silent=False)),
    ("no batch while a repair runs", YES, each(no_batch, ended=False), "after its end", each(no_batch, ended=True)),
    ("a corrupt newcomer and a read of another number give the key", KEY, pairs(heir), "a read of its own number", [P(heir, v=v, read=v) for v in range(3)]),
    ("three repairs toward the adversary, each joined by one holder, give the key", KEY, [P(three_repairs, n=3)], "two of them", [P(three_repairs, n=2)]),
    ("the same three repairs", KEY, [P(three_repairs, n=3)], "under the rule on tags", [P(three_repairs, n=3, kind=Tagged)]),
    ("under the rule on tags, a read of the testing place and one loss end the key", LOST, pairs(forged_tag, read=True), "with no read", pairs(forged_tag, read=False)),
    ("a holder as newcomer of an impostor's repair and one loss end the key", LOST, pairs(impostor, kind=Host), "with the test on other places", pairs(impostor, kind=Careful)),
    ("a false share from a generation with two corrupt peers, its refresh and one loss end the key", LOST, pairs(false_first), "with the test on other places, which stores no true share beside the false one", pairs(false_first, kind=Careful)),
    ("the same", LOST, pairs(false_first), "if the false share comes second, where the test on noted orders refuses it", pairs(false_first, first=False)),
    ("a trigger that the network holds back lets two reads give the key", KEY, pairs(outage, held=True), "with the trigger", pairs(outage, held=False)),
    ("so does one silent place", KEY, pairs(silent, mute=True), "if it acknowledges", pairs(silent, mute=False)),
    ("after one acknowledgement no second run ends", YES, each(retry, stored=True), "with none", each(retry, stored=False)),
]

fails = []


def check(text, ok):
    print(("ok   " if ok else "FAIL ") + text)
    ok or fails.append(text)


def run(plays):
    nets = [World(i) for i in range(len(plays))]
    return [p(n) for p, n in zip(plays, nets)], [n.within() for n in nets], [n.available() for n in nets]


for text, want, plays, other, control in LIMITS:
    (got, b, a), spare = run(plays), run(control)[0]
    won = got.count(C if want == KEY else True)
    outside = {KEY: not any(b), LOST: not any(x and y for x, y in zip(a, b)), YES: True}[want]
    check("%s: %d of %d; %s: %d of %d; plays within (B): %d%s" % (text, won, len(plays), other, sum(map(bool, spare)), len(control), sum(b), ", within (A): %d" % sum(a) if want == LOST else ""), won == len(plays) and not any(spare) and outside)
check("honest moves end under the rule on tags", all(run([P(true_tags, v=v) for v in (None, 0, 1, 2)])[0]))

rng = np.random.default_rng(1)
A, salt = fips.expand_a(rng.bytes(32)), rng.bytes(32)
image = lambda s1, s2: (fips.intt(fips.mat(A, fips.ntt(s1))) + s2) % fips.Q
digest = lambda s1, s2: hashlib.shake_256(salt + fips.pack(s1, 23) + fips.pack(s2, 23)).digest(64)
key = rng.integers(-4, 5, (5, 256)), rng.integers(-4, 5, (6, 256))
rest = rng.integers(0, fips.Q, (5, 256)), rng.integers(0, fips.Q, (6, 256))      # the sum of two pieces
true, step_ = tuple((x - y) % fips.Q for x, y in zip(key, rest)), rng.integers(-1, 2, (5, 256))
false = (true[0] + step_) % fips.Q, (true[1] - image(step_, 0)) % fips.Q
size = int(np.abs(fips.centre(false[1] + rest[1])).max())
check("a piece moved by (D, -AD) meets the public image of the true piece, fails its salted hash, and gives a sum with a value of size %d" % size, (image(*false) == image(*true)).all() and digest(*false) != digest(*true) and size > 4)
sys.exit(bool(fails))
