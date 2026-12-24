"""Plays on hosts of Graupel for second_hosts_inputs.py. A play reads messages, public lists and the machines that have fallen."""
from functools import partial as P

from _second_graupel import *


def make(seed, drop):
    n = World(seed, drop)
    n.tagged, n.by_place, n.lasting, n.sweeps, n.filed_by_place, n.mapped = True, False, False, False, False, False
    return n


class Dealer(Machine):
    def __init__(s, net, name, T, N, copy=None):
        """An honest dealer draws a key. A corrupt one copies a group key and deals values of its own."""
        super().__init__(net, name, bool(copy))
        seed, table = s.fresh(), H(s.fresh())
        s.gk = copy or (table, T, N, H(s.fresh()), table)
        c = [Lin(7) if copy else net.secret(1)[0], *net.stream(seed, T - 1, "poly")]
        s.share = {i: sum((x * pow(i, k, PRIME) for k, x in enumerate(c)), Lin()) for i in range(1, N + 1)}
        s.pairs = {(i, j): net.F(seed, "pair", lohi(i, j)) if i != j else bytes(32) for i in s.share for j in s.share}
        s.sent, s.map = {}, {}

    def hand(s, host, i, com=None, names=None, order=0, held=False):
        """The dealer seals one record for each number. Under a key for one record the sealed bytes may leave again. With mapped set, it sends only to the holder of the key that its map lists for this number."""
        if s.net.mapped and s.map.setdefault(i, host.drawn(com_of(com), i)) != host.drawn(com_of(com), i) or not s.share:
            return
        key = host.link(s, com and com_of(com), i)
        if not key:
            return
        if not s.keeps("one send") or i not in s.sent:
            cells = s.net.pad(key, (s.share[i], *(s.pairs[i, j] for j in s.share)), s.gk, i)
            m = s.net.show(dict(gk=s.gk, number=i, com=com and com_of(com), order=order, names=names, cells=cells))
            s.sent[i] = dict(m, tag=H(key, *m.values()))
        elif not s.net.lasting:
            return
        return held or host.take(dealer=s.name, **s.sent[i])

    def end(s): s.share = s.pairs = s.sent = None


def committee(hosts, T, order, key=None, dealer=None):
    com = dict(T=T, order=order, keys=tuple(h.draw(kind="resharing" if key else "dealing", order=order, key=key)[0]["ek"] for h in hosts))
    [h.accept(com=com, number=i) for i, h in enumerate(hosts, 1)]
    [h.place(com_of(com), i).update(dealer=dealer) for i, h in enumerate(hosts, 1)]
    return com


class Held:
    def __init__(k, gk, com, hosts, dealer=None):
        k.gk, k.com, k.hosts, k.kid, k.net = gk, com, hosts, kid_of(gk), hosts[0].net
        k.holders = dict(com=com_of(com)) if com else dict(com=None, dealer=dealer, names=tuple(h.name for h in hosts))

    def at(k, i): return (k.kid, i, k.holders["com"])


def machines(net, letter, N=3, bad=()): return [Host(net, letter + str(i), i in bad) for i in range(1, N + 1)]


def scene(net, bad=(), com=True, skip=(), hosts=None):
    hs = hosts or machines(net, "A", 3, bad)
    D, c = Dealer(net, "D", 2, 3), committee(hs, 2, 0, dealer="D") if com else None
    K = Held(D.gk, c, hs, "D")
    K.late, K.end = lambda i, held=False: D.hand(hs[i - 1], i, c, K.holders.get("names"), held=held), D.end
    K.lost = lambda i, true=dict(D.share): all(r["share"] != true[i] for r in hs[i - 1].disk["records"].values())      # a judge
    [K.late(i) for i in (1, 2, 3) if i not in skip]
    return K, hs


def batch(K, S, who=None):
    who = who or {i: (K.hosts[i - 1], K.at(i)) for i in S}
    got = {i: h.prepare(at=at, kid=K.kid, S=S) for i, (h, at) in who.items()}
    cms = tuple(got[i][0]["cm"] if got.get(i) else H("cm", i) for i in S)
    [h.close(at=at, cms=cms) for h, at in who.values()]
    return H(K.kid, S, cms)


def session(K, S, msg, bid=None):
    bid = bid or batch(K, S)
    [K.hosts[i - 1].open(at=K.at(i), bid=bid, msg=msg) for i in S]
    [K.hosts[i - 1].sign(at=K.at(i), bid=bid) for i in S]
    return K.net.signs(msg)


def signs(K, S=(1, 2), msg="m"):
    [K.hosts[i - 1].approve(kid=K.kid, number=i, holders=K.holders, S=S, msg=msg) for i in S]
    return session(K, S, msg)


def unapproved(K, msg="m"):
    """An approval counts for the committee or list that it names, whichever dealer it names."""
    same = lambda x: x.get("com") == K.holders["com"] and x.get("names") == K.holders.get("names")
    return not any(w[0] == "approve" and w[3] == msg and same(w[2]) for w in K.net.words)


def forged(K, msg="m", bid=None):
    """A signature that no honest holder approved for the holders of the key, beside the cheater at number 2."""
    return session(K, (1, 2), msg, bid) and unapproved(K, msg)


def no_word(K): return not any(w[0] == "tell" and w[2][:2] == (K.kid, K.holders["com"]) and w[3] == "old" for w in K.net.words)      # to deal this key from its committee


class Move:
    def __init__(m, K, hosts, T=2, S=(1, 2), com=None, order=None):
        m.K, m.hosts, m.S, m.com = K, hosts, S, com or committee(hosts, T, order or K.com["order"] + 1, K.gk[3:])
        m.req, m.first = (K.kid, com_of(K.com), com_of(m.com), S), []
        m.tid, m.what = H("task", m.req), dict(req=m.req, gk=K.gk, old=K.com, new=m.com)

    def old(m, *js):
        m.first += [x for j in js for x in m.K.hosts[j - 1].tell(side="old", number=j, **m.what) or []]
        return m

    def new(m, *which, reports=None, **more):
        """Under (c) the operators of honest places take the reports first."""
        for i in which or range(1, len(m.hosts) + 1):
            h = m.hosts[i - 1]
            if reports is None or h.corrupt:
                m.first += h.tell(side="new", number=i, **m.what) or []
            else:
                m.first += Operator(h.net, h, {j: x.voice for j, x in enumerate(m.K.hosts, 1)}).tell(number=i, reports=reports, **m.what, **more) or []
        return m

    def reports(m, *js): return [x for j in js for x in m.K.hosts[j - 1].report(req=m.req, number=j) or []]
    def agreed(m): return sum(h.corrupt or any(w[:4] == ("tell", h.name, m.req, "old") for w in h.net.words) for h in m.K.hosts) >= m.K.gk[1]

    def run(m, stores=None, forge=None):
        """The network makes up the messages of parties that have no run."""
        net, host = m.K.net, lambda x: m.K.hosts[x - 1] if x < 128 else m.hosts[x - 129]
        ek = lambda x: (m.K.com if x < 128 else m.com)["keys"][x % 128 - 1]
        every, got = [*m.S, *range(129, 129 + len(m.hosts))], {x["frm"]: x for x in m.first}
        nonces = {x: got[x]["nonce"] if x in got else H("nonce", x) for x in every}
        ct = lambda a, b: got[a]["cts"][b] if a in got else net.show(net.encaps(ek(b), H("coins", a, b)))[0]
        two = {x: host(x).joined(tid=m.tid, me=x, nonces=nonces, cts={y: ct(y, x) for y in got[x]["cts"]}) for x in got}
        tags = lambda j: (forge(j, H("id", m.tid, nonces)) if forge else {}) | {x: y[0]["tags"][j] for x, y in two.items() if y and x != j}
        three = {j: y[0] for j in got if j < 128 for y in [host(j).deal(tid=m.tid, me=j, tags=tags(j))] if y}
        out = [host(x).store(tid=m.tid, me=x, tags={j: y["tags"][x - 128] for j, y in three.items()}, points={j: three[j]["points"].get(x - 128) if j in three else Lin(3) for j in m.S})
               for x in got if x > 128 and x - 128 in (stores or range(128))]
        done = [y[0]["handle"] for y in out if y]
        return Held((done[0], m.com["T"], len(m.hosts)) + m.K.gk[3:], m.com, m.hosts) if done else None

    def whole(m, **k): return m.old(*m.S).new(reports=None if m.K.net.tagged else m.reports(*m.S)).run(**k)


def retire(K, hosts):
    report = ("file", K.com["order"], com_of(K.com), K.gk)
    session(K, (1, 2), report)
    return None not in [h.file(report=report) for h in hosts]


def stranger(K, host, number, com=True):
    """A dealer copies the group key and hands this host a record on a list with lines of the adversary, as a committee with a new place of the host or with no committee."""
    hs = [host if i == number else Host(K.net, "X%d" % i, True) for i in (1, 2, 3)]
    return false(Dealer(K.net, "E", 2, 3, K.gk), committee(hs, 2, 0, dealer="E") if com else None, hs, number)


def false(E, com, hs, *numbers):
    F = Held(E.gk, com, hs, "E")
    F.hand = lambda i: E.hand(hs[i - 1], i, com, F.holders.get("names"))
    [F.hand(i) for i in numbers]
    return F


def gone(F, i, how): F.hosts[i - 1].destroy(kid=F.kid, number=i, holders=F.holders) if how is True else F.hosts[i - 1].disk["records"].pop(F.at(i))      # a word of the operators, or a loss


def copied(net, number=1, first=False, restart=None, destroy=False, com=True):
    """A second dealer copies the group key under its own committee or list, and the application of host 1 approves for it."""
    K, hs = scene(net, {2}, com, skip=(1,) if first else ())
    F = stranger(K, hs[0], number, com)
    restart == "before" and hs[0].restart()
    hs[0].approve(kid=K.kid, number=number, holders=F.holders, S=(1, 2), msg="m")
    destroy and gone(F, number, destroy)
    first and K.late(1)
    restart == "after" and hs[0].restart()
    return forged(K)


def bare(net, dealer, names, restart=False, torn=False):
    """Records with no committee. The approval names another dealer, another list or both. With torn the holders alone are lost first, before or after the start of the batch."""
    K, hs = scene(net, {2}, com=False)
    restart and hs[0].restart()
    bid = torn == "after" and batch(K, (1, 2))
    torn and hs[0].disk["records"][K.at(1)].pop("holders", None)
    hs[0].approve(kid=K.kid, number=1, holders=dict(com=None, dealer=dealer, names=names or K.holders["names"]), S=(1, 2), msg="m")
    return forged(K, bid=bid)


def forgot(net):
    """Records with no committee. Host 1 restarts, and the true approval comes."""
    K, hs = scene(net, com=False)
    hs[0].restart()
    return hs[0].approve(kid=K.kid, number=1, holders=K.holders, S=(1, 2), msg="m") is None and not signs(K)


def crossed(net, how, by=True, com=True):
    """A session opens on a false record and goes on with the true one. beside: the true record stands at another number, and the batch was made on it. across: the same, with a batch that was made on the false record.
    after: the batch was made on the false record, and the true one comes once this is destroyed or lost. Batches hold no nonce here, and second_graupel_batches.py plays these moves with nonces."""
    K, hs = scene(net, {2}, com, skip=(1,) if how == "after" else ())
    i, S = 1 if how == "after" else 2, (1, 2)
    F = stranger(K, hs[0], i, com)
    bid = batch(K, S, {1: (hs[0], K.at(1))} if how == "beside" else {i: (hs[0], F.at(i))})
    hs[0].approve(kid=K.kid, number=i, holders=F.holders, S=S, msg="m")
    hs[0].open(at=F.at(i), bid=bid, msg="m") is None and hs[0].open(at=K.at(1), bid=bid, msg="m")
    if how == "after":
        gone(F, 1, by), K.late(1)
    hs[0].sign(at=K.at(1), bid=bid)
    return net.signs("m") and unapproved(K)


def as_new(net):
    """Two holders are told as new places of a list with two foreign lines, and nobody is told to deal."""
    K, hs = scene(net)
    m = Move(K, hs[:2] + machines(net, "X", 2, {1, 2})).new()
    m.run()
    return net.fixes() and no_word(K)


def late(net, how, lasting=False, ends=True, mapped=True):
    """The set time of the first links comes, and the key leaves the machines A, which erase on the key files. Then two of them fall. The dealer ends its deal before the first move and has a map, unless a play says otherwise."""
    net.lasting, net.mapped = lasting, mapped
    K, hs = scene(net, skip=(1, 2) if how == "held" else ())
    if how == "held":
        [K.late(i, held) for held in (True, False) for i in (1, 2)]
        if not all(h.disk["records"] for h in hs):
            return False      # the deal cannot end, so no key is published
    if how == "retry":
        [K.late(i, True) for i in (1, 2)]
    ends and K.end()
    [h.lapse() for h in hs]
    first = K
    for _ in range(dict(fresh=1, list=2).get(how, 0)):
        m = Move(K, hs)
        for i in (1, 2) if how == "list" else ():
            hs[i - 1].accept(com=dict(m.com, keys=tuple(k if j == i else H("foreign", j) for j, k in enumerate(m.com["keys"], 1))), number=i)
        K = m.whole()
        assert retire(K, hs)
    K = Move(K, machines(net, "B")).whole()
    if how == "again":
        [first.late(i, True) for i in (1, 2)]
    assert retire(K, hs) and not any(h.disk["records"] for h in hs)
    if how == "after":
        [first.late(i, True) for i in (1, 2)]
    hs[0].fall(), hs[1].fall()
    return net.fixes()


def rebound(net, bad=(), lasting=True, sweeps=False, timed=False):
    """The deal ends, the set time of its links comes, with timed only after the loss below, and the key moves on. Old records are lost, a dealer hands a record of another key at each such place, and the key file comes. Then these hosts fall, two of them or one beside a cheater."""
    net.lasting, net.sweeps = lasting, sweeps
    K, hs = scene(net, bad)
    K.end(), timed or [h.lapse() for h in hs]
    L, hit = Move(K, machines(net, "B")).whole(), [i for i in (1, 2) if i not in bad]
    [gone(K, i, "loss") for i in hit]
    timed and [h.lapse() for h in hs]
    false(Dealer(net, "E", 2, 3, (H("table"), 2, 3, H("another key"), H("table"))), K.com, hs, *hit)
    assert retire(L, hs) and not net.fixes()
    [hs[i - 1].fall() for i in hit]
    return net.fixes()


def withheld(net):
    """A move onto the same machines, where two stores are held back. The key moves on, the machines get the key file, and two of them fall."""
    K, hs = scene(net)
    Move(K, hs).whole(stores=(3,))
    assert retire(Move(K, machines(net, "B"), order=2).whole(), hs) and not net.fixes()
    hs[0].fall(), hs[1].fall()
    return net.fixes()


def untold(net):
    """The places of a target are listed and never told. The key moves on, their hosts get the key file and fall, and two holders that have not seen it go on."""
    K, hs = scene(net)
    m = Move(K, machines(net, "B")).old(1, 2)
    assert retire(Move(K, machines(net, "C"), order=2).whole(), m.hosts)
    [h.fall() for h in m.hosts]
    m.new().run()
    return net.fixes()


def swap(net, when, by=True, place=False, both=False):
    """Host 1 admits a move on a false record toward a foreign target. This record goes, and the true one comes under the same name and number, or at the same place, or was handed before."""
    K, hs = scene(net, {2}, skip=(1,))
    net.by_place = place
    F = false(Dealer(net, "E", 2, 3, (H("table"), 2, 3, H("another key"), H("table"))), K.com, hs, 1) if place else stranger(K, hs[0], 1)
    if F.at(1) not in hs[0].disk["records"]:
        return False      # the false record was not stored, as the reply of the host shows
    F.hand(2)
    both and K.late(1)
    xs, ys = F.hosts, machines(net, "Y", 2, {1, 2})
    m = Move(F, ys).old(1, 2).new()
    got = {x["frm"]: x for x in m.first}
    nonces, turn = {x: y["nonce"] for x, y in got.items()}, lambda: (gone(F, 1, by), both or K.late(1))
    when == "admitted" and turn()
    two = {x: (xs[x - 1] if x < 128 else ys[x - 129]).joined(tid=m.tid, me=x, nonces=nonces, cts={y: got[y]["cts"][x] for y in got[x]["cts"]}) for x in got}
    when == "joined" and turn()
    tags = {x: y[0]["tags"][1] for x, y in two.items() if x != 1}
    if when == "admitted":
        tags[2] = net.F(hs[1].disk["records"][K.at(2)]["pairs"][1], "echo", H("id", m.tid, nonces), (1, 2), "joined", 2)
    hs[0].deal(tid=m.tid, me=1, tags=tags)
    return net.fixes() and no_word(K)


def odd(net, how):
    """A second dealer names the true committee beside another threshold, or a list with no line of this host."""
    K, hs = scene(net, {2}, com=how != "name")
    gk = K.gk[:1] + (3,) + K.gk[2:] if how != "name" else K.gk
    E = Dealer(net, "E", gk[1], 3, gk)
    E.hand(hs[0], 1 if how != "name" else 3, K.com, None if K.com else ("X1", "X2", "X3"))
    hs[0].approve(kid=kid_of(gk), number=1 if how != "name" else 3, holders=K.holders if K.com else dict(com=None, dealer="E", names=("X1", "X2", "X3")), S=(1, 2), msg="m")
    return session(K, (1, 2), "m") or not signs(K, msg="true")


def overwritten(net, com=True, place=False, T=2, filed=False):
    """A second dealer hands a record under the name and number of the true one, on its own list or at the true place. With T = 3 it names another threshold, and so another name."""
    K, hs = scene(net, com=com)
    net.filed_by_place = filed
    false(Dealer(net, "E", T, 3, K.gk[:1] + (T,) + K.gk[2:]), K.com, hs, 1) if place else stranger(K, hs[0], 1, com)
    return K.lost(1) and not signs(K)


def struck(net):
    """A false record is lost, the true one comes, and then the word to remove the false one."""
    K, hs = scene(net, skip=(1,))
    F = stranger(K, hs[0], 1)
    gone(F, 1, "loss"), K.late(1), gone(F, 1, True)
    return K.lost(1) and not signs(K)


def planted(net):
    """The store of new place 3 is held back, and a dealer hands it a record under the true name and committee. It then deals in a move of the moved key."""
    K, hs = scene(net)
    m = Move(K, machines(net, "B"))
    L = m.whole(stores=(1, 2))
    E = Dealer(net, "E", 2, 3, L.gk)
    E.hand(L.hosts[2], 3, L.com, order=1)
    n = Move(L, machines(net, "C"), S=(1, 3)).old(3).new()
    n.run(forge=lambda j, rid: {1: net.F(E.pairs[3, 1], "echo", rid, (1, 3), "joined", 1)})
    return any(e[:2] == ("dealt", n.tid) for e in net.events)


def early(net, how, tagged=False):
    """Holder 1 alone approves a move to a fit list with one cheater. True if an honest new place stores."""
    net.tagged = tagged
    hs = machines(net, "A")
    how == "spy" and hs[1].bare()      # a read before the machine holds a place
    K, hs = scene(net, hosts=[hs[0], hs[0], hs[1]] if how == "twin" else hs)
    new = machines(net, "B", 3, {2})
    m = Move(K, new[:2] + [hs[1]] if how == "side" else new).old(1)
    one = m.reports(1)
    sk, vk = net.pair("sig")
    spied = hs[1].far if hs[1].far in net.close() else sk
    other = {"set": lambda: Move(K, m.hosts, S=(2, 3), com=m.com), "task": lambda: Move(K, machines(net, "C"))}.get(how)
    if how == "side":
        m.new(3, reports=one)
    more = {"none": [], "one": [], "false": [dict(one[0], number=2, sig=H("false"))], "own": [dict(number=2, req=m.req, vk=vk, sig=net.sign(sk, *hs[0].said(m.req, 2)))],
            "again": [dict(one[0], number=2)], "twin": [dict(one[0], number=2)], "form": [], "spy": [dict(one[0], number=2, sig=net.sign(spied, *hs[0].said(m.req, 2)))]}
    more = other().old(2).reports(2) if other else more[how] if how in more else m.reports(2)
    m.new(*((1, 2) if how == "side" else ()), reports=None if tagged else [] if how == "none" else one + more, **(dict(tags=True) if how == "form" else {})).run()
    return ("stored", m.req) in net.events and not m.agreed()


def chain(net, tagged, read):
    """Three moves with key files and restarts. One machine of each committee falls."""
    net.tagged = tagged
    K, hs = scene(net, {read})
    ok = signs(K, (1, 3), "m0")
    for o, letter in enumerate("BCD", 1):
        L = Move(K, machines(net, letter, 3, {(read + o) % 3 + 1}), S=((1, 2), (1, 3), (2, 3))[o - 1]).whole()
        [h.restart() for h in K.hosts + L.hosts]
        ok = ok and retire(L, K.hosts + L.hosts) and signs(L, (2, 3), "m%d" % o) and not any(h.disk["records"] or h.disk["places"] for h in K.hosts if not h.corrupt)
        K = L
    return ok and not net.fixes() and not net.signs("never")


def beside(net, com):
    """A host with a true and a false record signs on the true one, also after a restart."""
    K, hs = scene(net, com=com)
    stranger(K, hs[0], 3)
    [K.hosts[i - 1].approve(kid=K.kid, number=i, holders=K.holders, S=(1, 2), msg="m") for i in (1, 2)]
    hs[0].restart()
    return session(K, (1, 2), "m") and not net.fixes()


def onto(net, tagged):
    """A move onto the same machines."""
    net.tagged = tagged
    K, hs = scene(net)
    L = Move(K, hs, S=(1, 2, 3)).whole()
    return retire(L, hs) and signs(L) and all(len(h.disk["places"]) == 1 for h in hs) and not net.fixes()


def resent(net):
    """Under keys for one record, two handings are held back and leave again. The key signs and moves."""
    net.lasting = True
    K, hs = scene(net, skip=(1, 2))
    [K.late(i, held) for held in (True, False) for i in (1, 2)]
    ok, L = signs(K), Move(K, machines(net, "B")).whole()
    return ok and retire(L, hs) and signs(L, msg="m1") and not any(h.disk["links"] for h in hs) and not net.fixes()


honest = ([P(chain, tagged=t, read=r) for t in (True, False) for r in (1, 2, 3)] + [P(beside, com=c) for c in (True, False)] + [P(onto, tagged=t) for t in (True, False)]
          + [resent, lambda n: not early(n, "none", True)])
note = "11 honest runs and 1 control: with tags on a dealing no new place stores early"
other = ("A1", "X2", "X3")
over = [P(copied, first=True, com=False)]
filed = [P(copied, first=True, destroy=x) for x in (False, True, "loss")] + [P(crossed, how="after", by=x) for x in (True, "loss")] + [overwritten]
lost = [P(copied, first=True, destroy="loss", com=False), P(crossed, how="after", by="loss", com=False)] + [P(swap, when=w, by="loss") for w in ("admitted", "joined")]
stood = [P(swap, when=w, by=x, both=True) for x in ("loss", True) for w in ("admitted", "joined")]
placed = [P(swap, when=w, by="loss", place=True) for w in ("admitted", "joined")]
removed = [P(copied, first=True, destroy=True, com=False), P(crossed, how="after", com=False)] + [P(swap, when=w) for w in ("admitted", "joined")]
restarted = [P(bare, dealer="E", names=other, restart=True)]
links = [P(late, how=h, lasting=x, ends=False, mapped=False) for x in (False, True) for h in ("link", "held", "retry", "again", "after")]
slip = "[and a link from a dealer that the operator did not name] "
resized = [P(overwritten, place=True, T=t, filed=True) for t in (3, 2)]
table = [
    ("one record, approval goes, write clears", "one record for each name and number, an approval goes with its record, and a write clears: a forgery, with no committee", over),
    ("write clears", "a write ends what a lost record has left: a forgery, with no committee", lost[:2]),
    ("approval com", "an approval names the committee: a forgery, on a record that the host refused", [copied]),
    ("approval number, approval com", "committee and number: a forgery, from a false record at another number", [P(copied, number=2)]),
    ("approval names", "the list, with no committee: a forgery, on a word for another list of the same dealer", [P(bare, dealer="D", names=other)]),
    ("approval dealer, approval names", "dealer and list: a forgery, on a word for another dealer and list", [P(bare, dealer="E", names=other)]),
    ("approval goes, write clears", "an approval goes with its record, and a write clears: a forgery, after a false record with no committee was destroyed", removed[:1]),
    ("batch record", "a batch serves the record on which it was made: a forgery, by a batch of the true record that opened on a false record at another number", [P(crossed, how="beside")]),
    ("batch goes, write clears", "a batch goes with its record, and a write clears: the same, after a false record with no committee was destroyed", removed[1:2]),
    ("holders stored, holders held", "the holders are stored with a record that has no committee, and a host that lacks them refuses the word: a forgery, after a restart", restarted),
    ("holders held", "this refusal alone: the same, after a loss of the holders alone, in a batch that started before", [P(bare, dealer="E", names=other, torn="after")]),
    ("approvals stay", "an approval stays under its record at a start: a forgery", [P(copied, number=2, restart="after")]),
    ("word side", "a word starts the place that it names: the key, with no word to deal", [as_new]),
    ("run record, write clears", "an old run reads the record of its request, and a write clears: the key, after a loss, on a word to deal from the list of the false record", lost[2:]),
    ("run record, run goes, write clears", "these, and a run goes with its record: the same, after a false record was destroyed", removed[2:]),
    ("run record, one record", "the record of the request, and one record: the same, once a false record beside the true one is lost", stood[:2]),
    ("fresh place keys", "fresh keys for each place: the key, from a late fall", [P(late, how="fresh")]),
    ("empty places go", "a key file also ends places with no share: the same", [withheld]),
    ("key at draw", "the key is bound at the draw: the same", [untold]),
    ("one list, key at draw, no copy stays", "this, one list for each key, and no copy of an erased key stays: the same", [P(late, how="list")]),
    ("link ends with place, link ends with share", "a key for one record ends with its place and with its share: the same", [P(late, how=h, lasting=True) for h in ("link", "held")]),
    ("link ends with place", "the end with the place alone, under keys for one record: the same, after a loss", [P(rebound, bad=b) for b in ((), {2})]),
    ("link ends with place, set time, link key goes", "the end with the place, the set time, and the key of a handing goes at the store: the same", [P(late, how="link")]),
    ("link ends with place, set time, one send", "the end with the place, the set time, and one send for each number: the same, by a retry", [P(late, how="retry")]),
    ("link ends with place, one send", "the end with the place and one send alone: the same, by a retry just before the key file, from a dealer with an open deal", [P(late, how="again", ends=False)]),
    ("link ends with place, set time, one send, old link ends", "these, the set time, and a later link ends the key of a handing that was held back: the same", [P(late, how="held")]),
    ("link needs place, one send", "a link opens only at a place that stands, and one send: the same, from a dealer with an open deal and no map", [P(late, how="after", lasting=x, ends=False, mapped=False) for x in (False, True)]),
    ("bound, named dealer", slip + "the binding to a key at a write, tested and never replaced: the same, under keys for one record, after a loss and a record of another key at the place", [P(rebound, bad=b) for b in ((), {2})]),
    ("bound, place clears, named dealer", slip + "on a host that finds records by place, the binding to a key and a write that clears the place: the key, on a word to deal another key of this committee", placed),
    ("remove holders", "[limit] a word to remove names the holders: the true share is lost", [struck]),
    ("holders stored", "[limit] the holders on disk alone, with no committee: the true approval is refused after a restart", [forgot]),
    ("one record", "[limit] one record for each name and number alone: the true share is lost, with no committee", [P(overwritten, com=False)]),
    ("one record, one share, named dealer", "[limit] " + slip + "this and one share at a place: the same, at the true place", [P(overwritten, place=True)]),
    ("one share, sizes, named dealer", "[limit] " + slip + "on a host that files by place alone, one share at a place and the sizes of its committee: the same", resized[:1]),
    ("dealt form, not told, kind at draw, named dealer", "[step] " + slip + "the form of a dealt record, no record for a place that was told, and the kind in the binding: a false record deals in a move of a moved key", [planted]),
    ("all of S", "[step] a report for each dealer: an early holding", [P(early, how=h) for h in ("none", "one")]),
    ("report after admission", "[step] a report follows Admission: the same", [P(early, how="asked")]),
    ("report names S", "[step] it names the set of dealers: the same", [P(early, how="set")]),
    ("report task", "[step] the operator forms the name of the task: the same", [P(early, how="task")]),
    ("report host", "[step] the host comes from the operator's record: the same", [P(early, how="own")]),
    ("report channel", "[step] the channel of the operators: the same", [P(early, how="false")]),
    ("voice apart", "[step] it rests on no secret of a host: the same, after an early read", [P(early, how="spy")]),
    ("form fixed", "[step] the form is that of the key: the same", [P(early, how="form")]),
]
idle = [
    ("approval goes, batch goes, run goes, run record", "the ends at a removal and the record of a request, beside a write that clears", removed),
    ("run record", "the record of a request alone", lost[2:] + removed[2:] + stood),
    ("run record, write clears", "the record of a request and a write that clears, beside the end of a run at a removal", removed[2:]),
    ("one record, run goes, write clears", "one record and both ends of a run, beside the record of a request", lost[2:] + removed[2:] + stood),
    ("one record, approval goes, batch goes, write clears", "one record and the ends of approvals and batches, for a false record on another committee", filed + stood),
    ("one record, approval goes", "one record and the end of an approval at a removal, for a forgery by a write over the false record", over),
    ("one record, write clears", "one record and a write that clears, for the same", over),
    ("approval goes, write clears", "both ends of an approval, beside one record, for the same", over),
    ("one record, named dealer", "one record and the named dealer, at the true place", [P(overwritten, place=True)]),
    ("bound, named dealer", "the binding and the named dealer, for keys in memory or where a write also ends the link key of a lost record", placed + [P(rebound, bad=b, **k) for k in (dict(lasting=False), dict(sweeps=True)) for b in ((), {2})]),
    ("bound, named dealer, link ends with place", "these and the end with the place, where the set time comes after the loss", [P(rebound, bad=b, timed=True) for b in ((), {2})]),
    ("place clears, named dealer", "clearing by place and the named dealer", placed),
    ("named dealer", "the named dealer alone", placed + resized + [P(rebound, bad=b) for b in ((), {2})] + [P(overwritten, place=True), planted]),
    ("bound, place clears, one record, one share, sizes, dealt form, not told, kind at draw", "all tests on a record at the true place, beside the named dealer", placed + resized + [P(rebound, bad=b) for b in ((), {2})] + [P(overwritten, place=True), planted]),
    ("batch record", "the record of a batch, where the batch was made on the false record at another number", [P(crossed, how="across")]),
    ("approval number", "the number alone", [copied, P(copied, number=2), P(crossed, how="beside")]),
    ("approval dealer", "the dealer alone, where a word for the same list counts as an approval", [P(bare, dealer="E", names=x) for x in (None, other)]),
    ("holders stored", "the holders on disk, where the record names a committee", [P(copied, restart="before")]),
    ("holders stored", "the holders on disk alone, for a forgery with no committee", restarted),
    ("holders held", "the refusal of a word where the holders are missing, alone, with no loss or for a batch that starts after the loss", restarted + [P(bare, dealer="E", names=other, torn="before")]),
    ("dealt form, not told, named dealer", "the named dealer, the form of a dealt record and the test on a place that was told", [planted]),
    ("dealt form, kind at draw, named dealer", "the named dealer, the form and the kind in the binding", [planted]),
    ("not told, kind at draw, named dealer", "the named dealer, the test on a place that was told and the kind", [planted]),
    ("one list, key at draw", "one list and the key in the binding, where no copy stays", [P(late, how="list")]),
    ("one list, no copy stays", "one list and the rule on copies", [P(late, how="list")]),
    ("key at draw, no copy stays", "the key in the binding and the rule on copies, for a second list", [P(late, how="list")]),
    ("link ends with place, set time, one send", "the end with the place, the set time and one send, for a handing that was held back", [P(late, how="held")]),
    ("link key goes, link ends with share, old link ends, link needs place, set time", "all rules on links but the end with the place, beside one send, with no loss", links),
    ("link key goes, link ends with share, old link ends, set time, one send", "the ends at a store, with the share, at a later link and at the set time, and one send, with no loss", links),
    ("link ends with place, old link ends, link needs place, set time", "all rules on links but the ends at a store and with the share, beside one send, with no loss", links),
    ("link key goes, link ends with place, old link ends, link needs place, one send", "all rules on links but the set time, for keys in memory and a dealer that ends its deal", [P(late, how=h) for h in ("link", "held", "retry", "again", "after")]),
    ("link needs place, set time, one send", "a place for a link, the set time and one send, where the dealer ends its deal or has a map", [P(late, how="after", lasting=x, ends=e, mapped=not e) for e in (True, False) for x in (False, True)]),
    ("one share, sizes, named dealer", "the named dealer, one share at a place and the sizes of its committee", [P(odd, how="size"), P(overwritten, place=True)]),
    ("one share, named dealer", "the named dealer and one share at a place, on a host that files by place", resized),
    ("sizes, named dealer", "the named dealer and the sizes, on such a host", resized),
    ("own name", "the own name in a list", [P(odd, how="name")]),
    ("report old side", "reports from old places only", [P(early, how="side")]),
    ("report number", "the number in a report", [P(early, how=h) for h in ("again", "twin")]),
]
