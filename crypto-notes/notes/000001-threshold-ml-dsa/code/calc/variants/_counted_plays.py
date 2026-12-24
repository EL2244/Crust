"""Plays on Table A for glaze_counted_toy.py. A play gives True if a claim that it names fails, or if the loss that it names occurs. This verdict does not read which rules are dropped."""
from _counted_lead import *

EARLY, LATE, WIDE = {3: 1, 4: 4}, {3: 2, 4: 5}, {3: 3, 4: 6}


def again(g, S, times=2, **more):
    """Pools for one set, one after another, each with a signature."""
    for x in range(times):
        L = Lead(g, S, **{k: v(x) if callable(v) else v for k, v in more.items()})
        L.pool() and L.signs()
    return g.broke("pools")


def spend(g, S, **more):
    L = Lead(g, S, **more)
    return L.pool() and L.signs()


def listed(net, T, how):
    """The description names numbers, a second row or a list of its own."""
    S = sorted([0] + [T + 2 - x for x in range(T - 1)])
    g = {"numbers": lambda: Group(net, [LATE[T]], numbers=dict(pools=3)), "ledgers": lambda: Group(net, [LATE[T], WIDE[T]]), "forms": lambda: Group(net, [EARLY[T], LATE[T]]),
         "repeat": lambda: Group(net, [LATE[T]], [mask(S)] * 2), "short": lambda: Group(net, [LATE[T]], sorted([mask(S), mask(S[:-1])])),
         "digest": lambda: Group(net, [LATE[T]], cd=ZERO)}[how]()
    if not g.host:
        return False
    if how == "ledgers":
        return spend(g, S, row=WIDE[T]) and g.broke("ledger")
    if how == "forms":
        [Lead(g, S, row=LATE[T]).pool() for _ in range(2)]
        return g.broke("pools")
    if how == "short":
        spend(g, S[:-1])
        return g.broke("key")
    return again(g, S, **dict(spot=lambda x: x) if how == "repeat" else {})


def unchecked(net, T, how):
    """Keys on all sets, after a check on one set, or on a key for one listed set."""
    g = Group(net, [LATE[T]], [] if how == "dealer" else [2**T - 1])
    [g.host[i].keys(row=LATE[T], S=list(S)) for S in combinations(range(T + 3), T) for i in S]
    return g.broke("verdict")


def sealed(net, T, how):
    """The network answers a reservation in the place of an honest host."""
    g = Group(net, [LATE[T]], born=False)
    d, h, c = g.dealer, g.good[0], g.host[g.C[0]]
    sk, half = net.pair("kem")
    net.tell(sk)
    if how in ("half", "key"):
        sig = net.sign(c.disk["id"][0], *confirmed(c, d.vk, d.did, d.digest, h, half))
        g.ask(d, "confirm", number=h, half=half, sig=sig, **dict(vk=c.disk["id"][1]) if how == "key" else {})
    else:  # a second listed dealer copies the digest, or the network held back a confirmation for an earlier deal of this dealer, whose digest is ZERO here
        g.ask(d, "confirm", **g.ask(g.host[h], "reserve", **(g.other.reserve(h, d.digest) if how == "dealer" else d.reserve(h, ZERO))))
    [g.confirm(i) for i in range(T + 3)]
    taken = [g.deliver(i) for i in range(T + 3)]
    return g.broke("key") and net.fixes() > 0 if how in ("half", "key") else not taken[h] and not g.broke("key")


def barred(net, T, how):
    """A false entry under the copied public key reaches an honest host first."""
    g = Group(net, [LATE[T]], born=False, liar=how != "stranger")
    d, h = g.dealer, g.good[0]
    [g.confirm(i) for i in range(T + 3) if i != h or how not in ("early", "place")]
    if how == "place":
        c = g.host[g.C[-1]]
        g.ask(d, "confirm", number=T + 3, half=ZERO, sig=net.sign(c.disk["id"][0], *confirmed(c, d.vk, d.did, d.digest, T + 3, ZERO)))
    m = g.ask(d, "hand", number=g.C[0])
    if m and how == "link":
        body = dict(g.other.bodies[h])
        ct, box = net.seal(g.halves[h], ZERO, (H(m["record"]), h), body)
        g.ask(g.host[h], "take", **m | dict(number=h, ct=ct, box=box, tag=ZERO))
    elif m:
        g.false(h)
    return g.broke("false entry")


def reborn(net, T, how):
    """A set is spent, and then the marks of its one honest member return to zero."""
    g = Group(net, [LATE[T]], more=[[WIDE[T]]])
    S, h = g.set(1), g.good[0]
    spend(g, S)
    k, name = g.disk[h], dict(g=g.g, name=g.dealer.vk)
    if how in ("drop", "drop and loss"):  # the drop ends the process, so a new one loads
        g.host[h].drop_key(**name), how == "drop" or k["marks"].clear()
        g.deliver(h)
    if how in ("lost disk", "planted", "planted and dropped"):
        copy = dict(k["keys"])
        g.host[h].end(), [k[x].clear() for x in ("keys", "marks", "trace", "reserved")]
        if how != "lost disk":  # a false deal is born on the new disk, and a copy of the true string takes its place, by a write over it or after its drop
            g.false(h), g.given_up()
            k["keys"].clear() if how == "planted" else g.host[h].drop_key(g=g.g, name=g.other.vk)
            k["keys"].update(copy), g.restart(h)
        else:
            g.confirm(h), g.deliver(h)
    if how == "replay":  # the disk keeps the reservation only
        g.host[h].end(), [k[x].clear() for x in ("keys", "marks", "trace")]
        g.deliver(h)
    if how == "beside":
        g.false(h), g.restart(h)
    if how == "lost marks":
        k["marks"].clear(), g.restart(h)
    if how == "torn":
        k["marks"][g.g, h].pop(mask(S)), g.restart(h)
    if how == "restore":
        k["marks"][g.g, h] = dict.fromkeys(k["marks"][g.g, h], 0)
        g.restart(h)
    spend(g, S)
    return g.broke("pools")


def live(net, T, form, how, disk):
    """The disk changes under a process that lives on. Either it is lost, a false deal is born on the new one and the process may load again, or a copy from before the first pool takes its place.
    All words of the caller come before the change."""
    g = Group(net, [form[T]])
    S, h = g.set(1), g.good[0]
    a, b, k = Lead(g, S), Lead(g, S, stale=[h], approve=False), g.disk[h]
    copy = wire(k["marks"])
    a.start(), g.host[h].approve(g.g, S, b.B, b.deal), how == "after" or b.start()
    [g.host[h].approve(g.g, S, b"m%d" % x, b.deal) for x in range(b.B)]
    a.list() and a.toss() and a.link() and a.take() and a.signs()
    if disk == "copy":
        k["marks"].update(copy)
    else:
        [k[x].clear() for x in ("keys", "marks", "trace", "reserved", "lock", "shared")]
        g.false(h), g.given_up(), disk == "load" and g.host[h].load(g=g.g, name=g.other.vk)
    (how == "between" or b.start()) and b.list() and b.toss() and b.link() and b.take() and b.signs(approve=False)
    return g.broke("pools")


def dropped(net, T, how):
    """The key is dropped, by its process or by another one. After the second time a false deal under g is born at another number, and the caller approves for this deal and number."""
    g = Group(net, [LATE[T]])
    S, h, c = g.set(1), g.good[0], g.C[0]
    L, k, ids = Lead(g, S, stale=[h], number={h: c}, deal=g.other.vk), g.disk[h], list(g.desc["ids"])
    ids[h], ids[c] = ids[c], ids[h]
    k["descs"][H(g.desc | dict(ids=ids))] = g.desc | dict(ids=ids)
    live = how == "other" and (M := Lead(g, S)).pool()
    g.host[h].keys(row=LATE[T], S=S)
    (Host(net, k) if live else g.host[h]).drop_key(g=g.g, name=g.dealer.vk), k["reserved"].clear()
    taken = g.false(h, g.desc | dict(ids=ids))
    g.given_up()
    if not (taken and g.host[h].load(g=g.g, name=g.other.vk)):
        return False
    if live:
        M.number, M.deal = L.number, L.deal
        M.signs()
    else:
        L.pool() and L.signs()
    return g.broke("message") and not g.broke("key")  # a response on another share would lie outside whole releases


def second(net, T, form):
    """A set is spent, and then the process takes up another key, from the second listed dealer."""
    g = Group(net, [form[T]])
    S, h, d = g.set(1), g.good[0], g.other
    spend(g, S), g.confirm(h, d), g.ask(g.host[h], "take", **g.ask(d, "hand", number=h))
    assert g.host[h].load(g=H("g", d.record["pk"]), name=d.vk)
    spend(g, S)
    return g.broke("pools")


def twin(net, T):
    """A second process loads the same store."""
    g = Group(net, [LATE[T]])
    S, h = g.set(1), g.good[0]
    p = Host(net, g.disk[h])
    p.load(g=g.g, name=g.dealer.vk)
    spend(g, S), spend(g, S, who=[p if j == h else g.host[j] for j in S])
    return g.broke("pools")


def swapped(net, T, how):
    """The record of an entry names another approved description than the reservation. The network changes it, or the second listed dealer writes it so for its own key."""
    g = Group(net, [LATE[T]], born=False, more=[[WIDE[T]]])
    h, wide = g.good[0], H(g.describe([WIDE[T]]))
    [g.confirm(i) for i in range(T + 3)]
    d = g.dealer if how == "network" else g.other
    if how == "own":
        d.record["did"] = wide
        g.confirm(h, d)
    m = g.ask(d, "hand", number=h)
    g.ask(g.host[h], "take", **m | dict(record=m["record"] | dict(did=wide)))
    [g.deliver(i) for i in range(T + 3)]
    how == "own" and g.host[h].load(g=H("g", d.record["pk"]), name=d.vk)
    [spend(g, g.set(1), row=r) for r in (WIDE[T], LATE[T], LATE[T])]
    return bool(g.seen.broken())


def sets(net, T, how):
    """A request names a set that repeats a cheater, falls, is one short or one long, or takes the values of another set."""
    g = Group(net, [LATE[T]])
    h, C = g.good[0], g.C
    if how == "repeat":
        S, who = [h] + C[:-1] + C[-2:-1], [g.host[j] for j in [h] + C[:-1]] + [Host(net, g.disk[C[-2]])]
        who[-1].load(g=g.g, name=g.dealer.vk)
        who[-1].place = T - 1
        spend(g, S, who=who)
    elif how == "falling":
        spend(g, g.set(2)), spend(g, g.set(2)[::-1]), spend(g, g.set(1)[::-1])
        return bool(g.seen.broken())
    elif how == "values":  # two honest members, and the first reads weight, rest and keys of a set with another cheater at the last place
        S = g.set(2)
        of = S[:-1] + C[-1:]
        g.host[h].keys(row=LATE[T], S=of)
        [spend(g, S, of=lambda x: of if x == 0 else S, fitted=fitted) for fitted in (True, False)]  # cheaters use the keys of this set, then those of S
    else:
        spend(g, sorted([h] + C[1:]) if how == "short" else sorted(g.good[:2] + C))
    return g.broke("set" if how == "long" else "key")


def modulus(net):
    g = Group(net, [8], real=True, cheaters=False)
    return not spend(g, [0, 2, 3, 6], B=3) and g.seen.signed > 0


def table_a(both):
    lives = lambda disk: sum((both(live, f, x, disk) for f in (EARLY, LATE) for x in ("between", "after")), [])
    return (("numbers", "numbers of the row come from the code: a set gets a second pool", both(listed, "numbers")),
            ("one row, one class", "a list holds one row, and its rows agree in form and bound: a ledger passes its bound, or an early key shows two tosses", both(listed, "ledgers") + both(listed, "forms")),
            ("rising list, not by place", "a list that repeats a set, with marks filed by place: a second pool", both(listed, "repeat")),
            ("list size, set size, weights by size", "both tests on the size of a listed set, and weights by the size: the key shows", both(listed, "short")),
            ("all rests", "the dealer checks all rests: a verdict on a rest shows at Keys", both(unchecked, "dealer") * 3),
            ("listed set", "Keys serves listed sets only: the same", both(unchecked, "keys") * 3),
            ("signed half", "the half is signed: the network reads an entry, and T shares fix the key", both(sealed, "half")),
            ("identity key", "the identity key comes from the description: the same", both(sealed, "key")),
            ("names dealer", "the signature names the dealer: the true entry opens for nobody", both(sealed, "dealer")),
            ("names digest", "it names the digest: the same, after a deal that was dropped", both(sealed, "digest")),
            ("dealer link", "an entry comes on the link of its dealer: a false entry is born", both(barred, "link")),
            ("oldest digest", "the oldest digest that fits: the same", both(barred, "second")),
            ("all confirmed", "nothing leaves before all have confirmed: the same", both(barred, "early")),
            ("listed dealer, oldest digest", "a listed dealer, and the oldest digest: the same, from a stranger", both(barred, "stranger")),
            ("seal once", "an entry is sealed once: after a lost disk, a second pool", both(reborn, "lost disk")),
            ("erase half", "the key for one use goes at birth: on a disk that keeps only the reservation, the same entry gives a second pool", both(reborn, "replay")),
            ("erase half, no trace, no old marks", "the same key goes, and birth tests for marks and trace: after a drop, a second pool", both(reborn, "drop")),
            ("erase half, drop keeps marks", "the same key goes, and a drop keeps marks and trace: the same", both(reborn, "drop")),
            ("erase half, no trace", "the same key goes, and birth tests for a trace: after a drop and lost marks, the same", both(reborn, "drop and loss")),
            ("oldest digest, key held, lock on g, no trace, no old marks, marks of string", "six tests on a false deal beside the true key: a second pool", both(reborn, "beside")),
            ("marks of string", "marks name their string: the marks of a false deal on a new disk serve a copy of the true string, for a second pool", both(reborn, "planted") + both(reborn, "planted and dropped")),
            ("load once, end at taking", "one load for a name, and the end at a taking: a live process takes the marks of a false deal on a new disk, for a second pool", lives("load")),
            ("marks read once", "marks are read once, at the load: marks that return to zero under a live process give a second pool", lives("copy")),
            ("marks read once, marks of string, end at taking", "the same rule, the tag at each reading and the end at a taking: the marks of a false deal on a new disk do so, with no second load", lives("new")),
            ("drop clears, end at taking, word by number, word by deal", "a drop reaches the loaded values, a taking ends them, and a word names number and deal: a word for a false deal signs on the true share", both(dropped, "own")),
            ("drop clears, end at taking, word by number, word by deal, lock on g", "these and the lock on g: the same, after a drop by another process", both(dropped, "other")),
            ("marks by name", "marks are read under the name of the pool: those of another key give a second pool", both(second, EARLY) + both(second, LATE)),
            ("no marks", "a load writes no marks: a second pool", both(reborn, "lost marks")),
            ("whole marks", "marks are whole: after a torn write, a second pool", both(reborn, "torn")),
            ("lock", "one process holds the marks: a second pool", both(twin)),
            ("rising set, keys differ", "a set rises, and its keys differ: with a cheater twice the key shows", both(sets, "repeat")),
            ("set size, weights by size", "a set has T members, and weights go by the size: with one fewer the key shows", both(sets, "short")),
            ("set size, weights by size", "with one more, a set that no count covers signs", both(sets, "long")),
            ("values of the set", "tested values serve their own set: the key shows", both(sets, "values")),
            ("one modulus", "weights modulo p': all answer at full size, and no signature forms", [modulus]))


def idle_a(both):
    return (("class digest", "the digest of the class, under one build", both(listed, "digest")), ("place", "a place below N, since no identity key stands at place N", both(barred, "place")),
            ("stored did", "the stored did at an import", both(swapped, "network") + both(swapped, "own")), ("rising set", "a rising set, against a falling order", both(sets, "falling")))
