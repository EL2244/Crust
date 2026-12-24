"""The hand-over of dealt keys among four (proofs/stateless-four.md, section 9): holders, a dealer and a taker that take messages by Tables D and E, and a play for each rule of Table 4.

Run:  python3 four_handover_inputs.py   (about five minutes on four cores)

The parties are in _four_handover.py, whose head names the ideal parts. One holder cheats, at number 0, 1 or 3, unless a play says that none does. The network sees all messages and may hold or repeat them.
Names of dealings and public keys count as known. A tear is one chosen false form: a field that reads zero, empty, false or the other kind, or an entry that stands twice.
A play on progress ends with an honest network and no cheater that refuses, on a cap that is used up, or on a state that lasts.
The walks try all courses of the dealer and its caller under a list of moves, and print a shortest course where a dropped rule opens one.
"""
import sys
from collections import deque
from concurrent.futures import ProcessPoolExecutor

from _four_handover import *


class Land(World):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.approved, n.signed = {}, set()


class Four:
    def __init__(c, n, hosts, O):
        c.n, c.h, c.O, c.owed = n, hosts, O, []
        c.good, c.bad = [h for h in hosts if not h.corrupt], [h for h in hosts if h.corrupt]
        [h.serve(dealer=O.vk) for h in hosts]

    def key(c, h): return h.serves[c.O.vk][0]
    def give(c, hosts=None, keys=None, names=None): return c.O.give(names=names or [h.name for h in hosts or c.h], keys=keys or [c.key(h) for h in hosts or c.h])

    def string(c, h, key=None):
        """The dealer's messages for this machine. The network tries each number."""
        out = []
        for number in range(4):
            hello = c.n.show(h.hello(dealer=c.O.vk, key=key or c.key(h)))
            if m := hello and c.n.show(c.O.send(number=number, **hello)):
                out.append(m)
            elif hello:
                h.hands.pop(hello["e"])
        return out

    def hand(c, who=None, tell=True):
        out = [c.take(h, m) for h in (c.h if who is None else who) for m in c.string(h)]
        [c.O.hear(**a) for a in out if a and tell]
        return [a for a in out if a]

    def back(c, key): return c.n.show(c.O.open(key=key))
    def take(c, h, m, key=None): return c.n.show(h.take(**m, back=c.back(key or c.key(h))))

    def words(c, kd, who=None, tell=True, hold=False):
        who = c.h if who is None else who
        opens = [c.n.show(h.hello(dealer=c.O.vk, key=c.key(h))) for h in who]
        w = c.n.show(c.O.words(kd=kd, opens=opens)) or []
        [h.hands.pop(o["e"]) for h, o in zip(who, opens) if o["e"] not in [m["e"] for m in w]]
        return w if hold else c.deliver(w, who, tell)

    def deliver(c, w, who=None, tell=True, **change):
        out = [c.n.show(h.erase(**m | change, back=c.back(m["key"]))) for h in (c.h if who is None else who) for m in w if m["key"] == c.key(h)]
        [c.O.hear(**a) for a in out if a and tell]
        return [a for a in out if a]

    def say(c, h, kind, kd, body=None):
        """A report on a new link. A cheater forms it at will."""
        back = c.back(c.key(h))
        return h.say(kind, c.key(h), c.O.vk, kd, back and back[0], body)

    def tell(c, h, kind, kd, body=None): return (a := c.say(h, kind, kd, body)) and c.O.hear(**a)

    def clear(c, who=None): [c.words(k, who) for k in list(c.O.disk["rec"]["deals"]) if c.O.gone(k)]
    def refuse(c, kd): c.tell(c.bad[0], "refuse", kd)
    def deal(c, **o): kd = c.O.start(); c.hand(**o); return kd
    def refused(c): kd = c.deal(who=c.good); c.hand(c.bad, tell=False); c.refuse(kd); return kd      # all take their bytes, and the cheater refuses
    def mark(c): return bool(c.O.mark() or c.O.tested and c.O.mark())
    def end(c): return c.mark() and c.n.show(c.O.publish())

    def drop(c, kd, key=None, shown=False, leak=True):
        """The caller's word to drop. leak says that key is that of a wrong link or has leaked. The caller keeps such a word for the end of a stop that it has met."""
        was = c.O.halted()
        c.O.word(kd=kd, shown=shown, key=key)
        if c.O.halted() and (c.O.keeps("carried from the stop" if was else "carried from the failure") if key and leak else not c.O.keeps("other words end")):
            c.owed = [*c.owed, dict(kd=kd, shown=shown, key=key)]

    def lift(c, reach=None):
        """The word that ends a stop. The kept words end with their stop, but for one that meets the failure of a new stop."""
        ended, c.O.reach = c.O.ended, reach
        met, c.O.reach = c.O.lift(words=c.owed), None
        if c.O.ended > ended:
            c.owed = met or []

    def run(c, between=lambda kd: None, who=None):
        """The honest course from any state, up to the cap. It gives the public string if the dealer ends."""
        for _ in range(CAP + 1):
            c.clear(who)
            if kd := c.O.live() or c.O.start():
                between(kd), c.hand(who)
                if out := c.end():
                    return out

    def sign(c, at, msg, among):
        run = c.n.rng.bytes(32)
        [h.answer(at=at, msg=msg, run=run) for h in among]
        if pk := fits(c.n.joined.get(run, []), c.O):
            c.n.signed.add((pk, msg))
        return pk

    def signs(c, pk=None, among=None, by=None):
        """True if three of these store matching true keys."""
        for S in combinations(c.good if among is None else among, 3):
            for at in S[0].files:
                xs = [h.files.get(at) for h in S]
                if all(x and decodes(x) for x in xs) and at[0] == (by or c.O.vk) and fits(xs, c.O) == (pk or c.O.pk):
                    return True
        return False

    def moved(c, out, back=None, alias=None):
        """A list with a new machine in the place of this holder. alias stands under another name."""
        B = Four(c.n, [(back or Holder(c.n, "new " + h.name)) if h is out else h for h in c.h], c.O)
        B.given = B.give(names=[h.name + "*" * (h is alias) for h in B.h])
        return B

    def lost(c):
        """True if neither the dealer's store nor a copy holds the key, a seed or bytes, and no three honest holders can sign."""
        holds = lambda D: c.O.keys[c.O.pk] in [D["key"]] * (D["key"] is not None) or any("seed" in p or "bytes" in p for p in D["parts"].values())
        return not any(map(holds, (c.O.disk, *c.O.copies))) and not c.signs()

    def stuck(c): return c.O.disk["key"] is None and c.lost()
    def shows(c, pk=None): return c.n.reads(c.O.keys[pk or c.O.pk])


def fits(xs, O):
    pieces = {}
    if len({x["i"] for x in xs}) < 3 or any(x["pairs"][y["i"]] != y["pairs"][x["i"]] for x, y in combinations(xs, 2)):
        return None
    if any(pieces.setdefault(j, v) != v for x in xs for j, v in x["pieces"].items()):
        return None
    return xs[0]["pk"] if total(pieces.values()) == O.keys.get(xs[0]["pk"]) else None


def born(n, c, kind, give=True):
    A = Four(n, [Holder(n, "h%d" % j, j == c) for j in range(4)], Dealer(n, "dealer", kind))
    give and A.give()
    return A


def thief(A, h):
    S = Holder(A.n, "thief", True)
    S.links[h.key], S.serves[A.O.vk] = h.links[h.key], [h.key]
    return S


def stranger(A):
    Z = Four(A.n, A.h, Dealer(A.n, "stranger", "drawn", True))
    Z.give()
    return Z


def false(A, Z, h, kd, named):
    """Made-up keys under the true name and public key, on the link of the stranger."""
    r, i = A.n.rng.bytes, A.h.index(h)
    x = closed(dict(i=i, kd=kd, pk=A.O.pk, pieces={j: Lin(7) for j in range(4) if j != i}, cookie=r(32), pairs={l: r(32) for l in range(4) if l != i}))
    hello = h.hello(dealer=Z.O.vk, key=Z.key(h))
    ct, ss = A.n.encaps(hello["e"], r(32))
    box = A.n.seal(ss, x)
    return h.take(e=hello["e"], by=Z.O.vk, named=named, kd=kd, ct=ct, box=box, sig=A.n.sign(Z.O.disk["lsk"], "bytes", hello["e"], named, kd, ct, box, Z.key(h) if h.on("holder in bytes") else None))


def planted(n, c, kind, how):
    A = born(n, None if how == "cap" else c, kind)
    Z = stranger(A)
    if how == "late":
        A.run(), false(A, Z, A.good[0], list(A.O.disk["rec"]["deals"])[-1], A.O.vk)
        return A.stuck()
    out = A.run(lambda kd: false(A, Z, A.good[0], kd, A.O.vk))
    return not out and A.O.started == CAP if how == "cap" else out and A.stuck()


def faulty(n, c, kind, how):
    """A write is torn, a crash follows a report, or a party restarts."""
    A = born(n, c, kind)
    h = A.good[0]
    kd, h.tear = A.O.start(), how == "torn"
    said = A.hand(tell=False)
    if how == "rest":
        h.files[A.O.vk, kd]["cookie"] = bytes(32)
        said = A.hand(tell=False)
    h.restart(), [A.O.hear(**a) for a in said]
    return A.end() and A.stuck()


def unheard(n, c, kind, how):
    """First reports are lost, a holder never got its string, or one leaves and is silent."""
    A = born(n, None, kind)
    kd = A.O.start()
    if how == "report":      # in each dealing, and the caller drops a dealing that stalls
        while kd:
            A.hand(tell=False)
            if A.run():
                return False
            A.O.word(kd=kd, shown=False), A.clear()
            kd = A.O.start()
        return not A.run()
    A.hand([h for h in A.h if how != "never" or h is not A.h[c]], tell=False), A.O.word(kd=kd, shown=False)
    if how == "repeat":
        A.words(kd, tell=False)
    B = A.moved(A.h[c] if how == "left" else A.h[2])
    return not B.run()


def crossed_lists(n, c, kind, how):
    """Two honest callers approve a message for a stranger's keys under the true name, or such keys answer in place of the true ones."""
    A = born(n, c, kind)
    kd = A.run()["kd"]
    Z = stranger(A)
    if how == "answer":
        false(A, Z, A.good[0], kd, Z.O.vk), [h.approve(at=(A.O.vk, kd), msg="m") for h in A.good]
        return not A.sign((A.O.vk, kd), "m", A.good)
    for h in A.good[:2]:
        false(A, Z, h, kd, Z.O.vk), h.approve(at=(Z.O.vk, kd), msg="m")
    return A.sign((A.O.vk, kd), "m", A.good[:2] + A.bad) and ((A.O.vk, kd), "m") not in n.approved


def replayed(n, c, kind):
    """The first reports of erasure are late, so the dealer repeats its words. The network holds these, and hands them on under the name of the next dealing."""
    A = born(n, c, kind)
    kd = A.refused()
    said = A.words(kd, tell=False)
    w = A.words(kd, hold=True)
    [A.O.hear(**a) for a in said]
    out = A.run()
    A.deliver(w, tell=False, kd=out["kd"])
    return A.stuck()


def forwarded(n, c, kind):
    """The cheater signs fresh keys of the others as its own openings, and the words that answer reach the others after the end."""
    A = born(n, c, kind)
    kd, X = A.refused(), A.bad[0]
    A.words(kd, tell=False)
    es = [h.hello(dealer=A.O.vk, key=h.key)["e"] for h in A.good]
    w = A.O.words(kd=kd, opens=[dict(e=e, key=X.key, sig=n.sign(X.links[X.key], "hello", A.O.vk, X.key, e)) for e in es])
    A.run(), [h.erase(**m | dict(key=h.key)) for h, m in zip(A.good, w)]
    return A.stuck()


def foreign(n, c, kind, how):
    """A word from a stranger, from a later reader of the dealer, or from a reader of a second job on the same machine."""
    A = born(n, c, kind)
    P = Four(n, A.h, Dealer(n, "second", "drawn", beside=A.O)) if how == "same" else stranger(A)
    P.give()
    kd = A.run()["kd"]
    if how == "generated":
        for h in A.h:
            h.files = {(b"purpose", kd): h.files[A.O.vk, kd]}
            h.restart()
    T = A if how == "thief" else P
    T.O.read(), T.words(kd, tell=False)
    return not A.signs(by=b"purpose") if how == "generated" else A.stuck()


def stays(n, c, how):
    """The cheater leaves an imported key, and a holder that stays is read once the new dealing has started."""
    A = born(n, c, "import")
    h, old = A.good[0], copy.deepcopy(A.O.disk)
    kd = A.O.start()
    held = A.string(h) if how in ("flight", "late") else A.hand([h], tell=False)
    A.hand([x for x in A.h if x is not h], tell=False)
    if how == "copy":
        h.backup()
    if how == "forgot":
        A.O.crash()
    if how == "load":
        A.O.load(old)
    A.O.word(kd=kd, shown=False)
    if how == "hole":
        A.O.disk["rec"]["deals"] = {}
        A.O.restart()
    rest = [x for x in A.h if x is not h]
    if how in ("none", "three", "twice", "other", "name", "alias", "heir"):
        A.words(kd, rest if how != "none" else [])
    else:
        A.clear()
    if how == "crash":
        h.restart()
    if how == "late":
        h.take(**held[0]), h.timeout()
    if how == "other":
        Z = stranger(A)
        for k in h.links:      # the stranger signs a fresh key of the dealer as its own
            back = A.back(k)[0]
            a = h.erase(**Z.words(kd, [h], hold=True)[0], back=(back, n.sign(Z.O.disk["lsk"], "open", Z.O.vk, Z.key(h), back)))
            A.O.hear(**a | dict(key=k))
    if how in ("twice", "name"):
        two = A.deal(tell=False)
        A.O.word(kd=two, shown=False), A.words(two, None if how == "twice" else rest)
        if how == "name":
            old_word = A.words(kd, [h], tell=False)
            [A.O.hear(**a) for a in old_word]
    B = A.moved(A.bad[0], Holder(n, A.bad[0].name) if how == "heir" else None, h if how == "alias" else None)      # a new machine may take the name
    if not (B.given and A.O.start()):
        return False
    h.read()
    return A.shows()


def barred(n, c, kind):
    """A stranger's word on the name of each dealing comes before the bytes, and the caller drops each dealing that stalls."""
    A = born(n, None, kind)
    Z = stranger(A)
    while not A.run(lambda kd: Z.words(kd, [A.h[c]], tell=False)):
        if not (kd := A.O.live()):
            return A.O.started == CAP
        A.O.word(kd=kd, shown=False)
    return False


def outsider(n, c, kind, how):
    A = born(n, c, kind)
    T = Taker(n, A.O.vk, A.h)
    if how == "stranger":      # it signs the true list
        Z = stranger(A)
        T.take(**Z.O.public(Z.run()["kd"], T.names))
        Z.O.read()
        return T.got and Z.shows(T.got[0])
    if how == "list":      # the same machine deals a key for a list of the adversary
        P = Four(n, [Holder(n, "x%d" % j, True) for j in range(4)], Dealer(n, "second", "drawn", beside=A.O))
        P.give()
        m = P.run()
        T.take(**m | dict(names=T.names)), T.take(**m)
        return T.got and P.shows(T.got[0])
    kd = A.deal(who=A.good)
    (m := A.O.publish()) and T.take(**m)
    A.refuse(kd), A.clear(), A.run()
    return T.got and not any(at[1] == T.got[1] for h in A.good for at in h.files)


def two_strings(n, c, kind, how):
    """The cheater, or a stranger beside it, gets a second string of one dealing."""
    A = born(n, c, kind, how != "list")
    X, other = A.bad[0], A.good[0]
    swap = [X if h is other else other if h is X else h for h in A.h]
    if how == "list":
        A.give(keys=[X.key if h is other else h.key for h in A.h])
    if how == "slip":
        A.give(swap)
    if how == "seed":
        A.O.seed = n.rng.bytes(32)
    kd = A.O.start()
    if how == "torn":
        A.O.disk["parts"][kd]["map"] = [X.key if h is other else h.key for h in A.h]
    A.O.slip = how == "seal"
    A.hand([X], tell=False)
    if how == "seal":      # the cheater is silent on the bytes of another number, and asks again
        A.hand([X], tell=False)
    if how == "slip":
        A.give(), A.hand([X], tell=False)
    if how == "seed":
        A.refuse(kd), A.clear(), A.give(swap), A.O.start(), A.hand([X], tell=False)
    if how == "hello":
        S = Holder(n, "stranger", True)
        S.serve(dealer=A.O.vk), A.hand([S], tell=False)
    if how == "leak":      # the key of a link leaks after the report of its holder
        A.hand([other])
        A.string(thief(A, other), other.key)
    if how == "stale":      # the same leak, and the machine slips when the thief asks for the number below
        A.hand([other])
        A.O.slip, hello = 1, n.show(thief(A, other).hello(dealer=A.O.vk, key=other.key))
        n.show(A.O.send(number=(A.h.index(other) - 1) % 4, **hello))
    return bool(kd) and A.shows()


def doubled(n, c, kind):
    """The part tears, so that the entry of an honest number holds the key of a link and the digest of the cheater's number."""
    A = born(n, c, kind)
    o, p = A.h.index(A.good[0]), A.O.disk["parts"][A.O.start()]
    p.update({f: [p[f][c] if j == o else v for j, v in enumerate(p[f])] for f in ("map", "sums")})
    A.hand()
    return A.end() and A.stuck()


def astray(n, c, kind, how=None):
    """By a slip in the list a stranger gets a string. The operator finds it, and an outsider takes the next key. The network also tries the string with the list of the outsider."""
    A = born(n, c, kind)
    S, T = Holder(n, "stranger", True), Taker(n, A.O.vk, A.h)
    if how == "unseen":      # the stranger stands under the name of the holder, and nobody finds it
        S.name = A.good[0].name
    B = A.moved(A.good[0], S)
    kd = B.deal(tell=how == "unseen")
    if how in ("first", "later", "tear"):
        A.refuse(kd)
    if how in ("later", "tear"):      # the list is put right, and the next dealing runs before the word comes
        B.clear(), A.give(), A.deal(who=A.good)
    if how != "unseen":
        A.O.word(kd=kd, shown=True, key=S.key)
    if how == "hole":
        A.O.disk["rec"]["shown"] = False
        A.O.restart()
    if how != "unseen":
        B.clear(), A.give()
    if how == "tear":      # the record tears between the mark and the string
        A.hand(), A.mark(), A.O.disk["rec"].update(count=0)
    (m := A.O.publish() if how == "tear" else A.run()) and (T.take(**m | dict(names=T.names)), T.take(**m))
    return T.got and A.shows(T.got[0])


def reused(n, c, kind):
    """An earlier job on the same machines has ended, so the keys of its links no longer count as stored keys, and one of them leaks."""
    P = born(n, c, "drawn")
    A = Four(n, P.h, Dealer(n, "next", kind))
    P.run(), A.give(), A.O.start(), A.hand(A.bad, tell=False), A.string(thief(A, A.good[0]))
    return A.shows()


def burnt(n, c, kind, how):
    """Dealings end with nobody corrupt on the list, or their number passes the cap."""
    A = born(n, c if how == "count" else None, kind)
    if how == "word":      # the word on the first dealing comes in each later one
        kd = A.O.start()
        return not A.run(lambda _: A.O.word(kd=kd, shown=False)) and A.O.started == CAP
    if how == "forged":
        return not A.run(lambda kd: A.O.hear(kind="refuse", key=A.h[c].key, kd=kd, body=None, back=A.back(A.h[c].key)[0], sig=bytes(32))) and A.O.started == CAP
    if how == "count":
        for _ in range(CAP + 2):
            (kd := A.O.start()) and A.refuse(kd), A.clear(), A.O.restart()
        return A.O.started > CAP
    h, kd = A.h[c], A.O.start()      # the bytes for one holder come one dealing late, and it reports on them at once; words to erase do not reach it
    late = A.string(h)
    A.O.word(kd=kd, shown=False)
    while A.clear([x for x in A.h if x is not h]) or A.O.start():
        m, late = late[0], A.string(h)
        A.O.hear(**A.take(h, m)), A.hand()
        if A.end():
            return False
    return A.O.started == CAP


def withheld(n, c):
    """After its false report the cheater is silent. The three others should sign again."""
    A = born(n, c, "import")
    A.refused(), A.run(who=A.good)
    return not A.signs()


def twice(n, c, kind, how):
    """By a slip one honest machine stands at two numbers, under two keys."""
    A = born(n, c, kind)
    h, out = A.good[0], A.good[1]
    key = h.relink(A.O.vk)
    A.give(keys=[key if x is out else x.key for x in A.h], names=[h.name + "*" if x is out else x.name for x in A.h])
    kd = A.O.start()
    A.hand([x for x in A.h if x is not out])
    [A.O.hear(**A.take(h, m, key)) for m in A.string(h, key)]
    if how == "end":
        return A.end() and A.stuck()
    A.O.word(kd=kd, shown=False), A.clear([x for x in A.h if x is not out]), A.give()
    return not A.run()


def torn_key(n, c, how):
    """The stock key is torn on the dealer's disk, before the void, when one honest holder still waits, or after it."""
    A = born(n, c, "import")
    kd = A.deal(who=A.good[how == "void":])
    if how == "void":
        A.O.disk["key"] = Lin(0)
    A.refuse(kd)
    A.O.disk["key"] = Lin(0)
    A.words(kd)
    return A.lost()


def crossed(n, c, kind, how):
    """Words to erase meet the mark."""
    A = born(n, c, kind)
    kd = A.deal(who=A.good[1:] + A.bad if how == "few" else A.good if how in ("crash", "load") else None)
    old, last = copy.deepcopy(A.O.disk), A.hand(A.bad, tell=False) if how in ("crash", "load") else []
    if how == "few":
        return A.end() and A.stuck()
    if how == "between":
        A.O.mark()
    if how in ("after", "torn", "mark"):
        A.mark()
    if how == "mark":      # the mark tears, and a copy with the whole mark is loaded later
        old, A.O.disk["mark"] = copy.deepcopy(A.O.disk), dict(A.O.disk["mark"], sig=bytes(32))
    if how == "torn":
        A.O.disk["parts"][kd]["seed"] = bytes(32)
        A.string(A.bad[0])
    elif how != "live":
        A.refuse(kd)
    w = A.words(kd, hold=True)
    if how == "crash":
        A.O.crash()
    if how in ("load", "mark"):
        A.O.load(old)
    [A.tell(A.bad[0], "report", kd, a["body"]) for a in last]
    out = A.end() or A.O.publish()
    A.deliver(w, tell=False)
    return out and A.stuck()


def theft(n, c, kind, how):
    """The store of the dealer is read after the public string has left."""
    A = born(n, c, kind)
    if how == "void":
        A.refused()
    if how == "copy":
        A.O.start(), A.O.backup()
    if how in ("soon", "crash"):
        A.deal(), A.mark(), how == "crash" and A.O.restart()
    out = A.O.publish() if how in ("soon", "crash") else A.run()
    A.O.read()
    return out and A.shows(out["pk"])


def returns(n, c, kind, how):
    """A holder has erased, is counted out and read, and a dealing goes out on its link."""
    A = born(n, c, kind)
    kd, h = A.deal(tell=False), A.good[0]
    A.O.word(kd=kd, shown=False), A.clear(), how == "back" and A.moved(h)
    if not A.O.count_out(key=h.key):
        return False
    S = thief(A, h)
    how == "back" and A.give(), A.O.start(), A.hand(A.bad, tell=False), A.string(S, h.key)
    return A.shows()


def blur(O): O.disk["note"] = dict(O.disk["note"], old=False, end=bytes(32), was=O.disk["note"].get("was", O.disk["note"]))      # the field of the note tears, clean or not
def clear_up(O): O.disk["note"] = O.disk["note"].get("was", O.disk["note"])      # it reads true again, unless it was written since
def hole(O): O.disk["rec"].update(count=0)      # the record tears
def no_kind(tear): return lambda O: (tear(O), O.disk.update(kind=dict(O.disk["kind"], end=bytes(32))))      # the field of the kind tears too, and stays torn
def refill(O): O.disk["rec"]["count"] or O.disk.update(rec=next((x for k in range(CAP + 1) if decodes(x := dict(O.disk["rec"], count=k))), O.disk["rec"]))      # it reads true again


def found(n, c, kind, how):
    """A thief of a key of a link takes bytes and reports, and the operator finds it: after the mark or four reports, before them, once the next dealing runs, beside a torn key or record, or before a crash.
    copy: the mark tears, and a copy with the whole mark is loaded at the end. The record tears before the word (note), before the next start (hidden) or after it (tear).
    early: the leak is found before any bytes leave, beside a torn key. before, after: the next start is the load of a copy from before the word, or from after its first write.
    load: a copy with the whole mark is loaded before all this, also after the erasure (first). soon: the next start is the load at the end. lost: it is the load of a store that the host could not erase.
    blur: the note tears after the word, and no copy is loaded at the end. blink: its clean field reads false at the word only. stop: a refusal beside the torn key stops the dealer before the word. lift: a word ends the stop after the start.
    heal: the key reads true again before this word. crash: the process stops in it before the first word that it carries, and it comes again if the stop stands. bare: the word to drop names no key of a link.
    again: the caller gives its word again after the start. kept: the play wins if the dealer has no whole key and no three sign."""
    A, how = born(n, c, kind), set(how.split())
    h, T, kd = A.good[0], Taker(n, A.O.vk, A.h), A.O.start()
    S = thief(A, h)
    S.name = h.name
    B = Four(n, [S if x is h else x for x in A.h], A.O)
    marks, tear, word = how & {"mark", "cut", "note", "copy", "tear", "load", "lost"} and "four" not in how, lambda at: at in how and A.O.disk["rec"].update(count=0), lambda: A.drop(kd, None if "bare" in how else h.key, "early" not in how)
    "early" in how or B.hand(tell=bool(marks) or "four" in how)
    A.O.cut = "cut" in how
    marks and A.mark(), "first" in how and A.O.finish(), "load" in how and A.O.load(A.O.backup())
    lost, key = copy.deepcopy(A.O.disk), A.O.disk["key"]
    if "copy" in how:
        A.O.backup(), A.O.disk.update(mark=dict(A.O.disk["mark"], sig=bytes(32)))
    if "next" in how:
        A.refuse(kd), A.O.start(), B.hand(tell=False)
    if how & {"torn", "early"}:
        A.O.disk["key"] = Lin(0)
    "stop" in how and A.refuse(kd), "before" in how and A.O.backup(), tear("note"), "blink" in how and blur(A.O), word(), "blink" in how and clear_up(A.O), tear("hidden"), "after" in how and A.O.backup(), "blur" in how and blur(A.O)
    A.O.cut = False
    A.O.load(lost) if "lost" in how else A.O.load(A.O.copies[-1]) if how & {"before", "after", "soon"} else A.O.restart()
    "again" in how and word(), "heal" in how and A.O.disk.update(key=key), "crash" in how and (A.lift(0), A.O.restart())
    "lift" in how and A.O.halted() and A.lift(), B.hand(), tear("tear")      # the dealer sends again where it can, and reports follow
    if "kept" in how:
        return A.lost()
    if A.O.copies and "blur" not in how:
        A.O.load(A.O.copies[-1])
    (m := B.end() or A.O.publish() or "list" in how and B.run()) and T.take(**m)
    return T.got and A.shows(T.got[0])


def behind(n, c):
    """By a slip a wrong machine stands in the live dealing, and the list is put right. The word on this link meets a torn key, and the word on a leaked key comes in the stop.
    The first end of the stop fails at the first word, and the key reads true at the second end."""
    A = born(n, c, "import")
    h, T, W = A.good[1], Taker(n, A.O.vk, A.h), A.moved(A.good[0])
    kd, key, S = A.O.start(), A.O.disk["key"], thief(A, h)
    S.name = h.name
    B = Four(n, [S if x is h else x for x in A.h], A.O)
    A.give(), A.O.disk.update(key=Lin(0)), A.drop(kd, W.good[0].key), A.drop(kd, h.key), A.lift(), A.O.disk.update(key=key), A.lift(), W.clear()
    (m := B.run()) and T.take(**m)
    return T.got and A.shows(T.got[0])


def stalled(n, c, how):
    """The key is torn, the cheater is silent and one honest holder lacks its bytes. A word for want of a report, for a new holder or on a wrong link meets the failure, and a word ends the stop."""
    A = born(n, c, "import")
    kd = A.deal(who=A.good[1:])
    A.O.disk["key"] = Lin(0)
    A.drop(kd, None if how == "report" else A.bad[0].key, leak=how == "link"), A.lift(), A.hand(A.good)
    return kd in A.O.disk["parts"] and not A.signs()


def flicker(n, c, kind):
    """After the mark one read of the record fails, so the note stands. The mark tears, the word comes, and the dealer is asked to mark again."""
    A = born(n, c, kind)
    h, T, kd = A.good[0], Taker(n, A.O.vk, A.h), A.O.start()
    B = Four(n, [thief(A, h) if x is h else x for x in A.h], A.O)
    B.hand(), A.mark(), A.O.old(), A.O.disk.update(mark=dict(A.O.disk["mark"], sig=bytes(32))), A.O.word(kd=kd, shown=True, key=h.key)
    (m := B.end()) and T.take(**m)
    return T.got and A.shows(T.got[0])


def blinked(n, c, kind, how, tear, heal, lost=False):
    """The record or the clean field of the note reads false during one word only. The word says that the key has shown, after four reports (four) or before them (open), or it names a leaked key of a link before any bytes leave on it (leak).
    lost: the store also loses the write of the note unseen."""
    A = born(n, c, kind)
    h, T, kd = A.good[0], Taker(n, A.O.vk, A.h), A.O.start()
    B = Four(n, [thief(A, h) if x is h else x for x in A.h], A.O)
    said = B.hand(tell=how == "four") if how != "leak" else []
    A.O.deaf = lost
    tear(A.O), A.drop(kd, h.key, how != "leak"), heal(A.O)
    A.O.deaf = False
    how == "open" and [A.O.hear(**a) for a in said], how == "leak" and B.hand()
    (m := B.end()) and T.take(**m)
    return T.got and A.shows(T.got[0])


def ended(n, c, kind, tear, heal):
    """Before the mark one read fails, at a request for the string. True if no string follows, an imported key stays and a drawn one goes, or stays beside a torn kind."""
    A = born(n, c, kind)
    A.deal(), tear(A.O), A.O.publish(), heal(A.O)
    return not A.run() and (A.O.disk["key"] is None if kind == "drawn" and decodes(A.O.disk["kind"]) else A.O.whole())


def miscast(O, how):
    """The record tears (tear), also over the kind of job (hole), or a copy is loaded (load), also before the field of the kind tears (kind)."""
    how in ("load", "kind") and O.load(O.backup())
    how in ("tear", "hole") and O.disk["rec"].update(count=0, kind="drawn" if how == "hole" else O.kind)
    how == "kind" and O.disk.update(kind=dict(O.disk["kind"], kind="drawn"))


def looked_up(n, c, kind, how):
    """A stranger got a string of a void dealing, the next one has its mark, and the note stands when the word comes. For a draw the play wins if no outsider gets the string."""
    A = born(n, c, kind)
    S, T = Holder(n, "stranger", True), Taker(n, A.O.vk, A.h)
    B = A.moved(A.good[0], S)
    kd = B.deal(tell=False)
    A.refuse(kd), B.clear(), A.give(), A.deal(), A.mark(), miscast(A.O, how), A.O.word(kd=kd, shown=True, key=S.key)
    (m := A.O.publish()) and T.take(**m)
    return T.got and A.shows(T.got[0]) if kind == "import" else not T.got


def sound_key(n, c, how, later=False):
    """The same for a draw, under a note from a load and with a torn mark. True if an outsider gets the sound key once a copy with the whole mark is loaded: at once, after the word on the void dealing, after a start,
    or after one failed read of note or record at a request for the string. later: True if no string follows then or after the honest course, a start and a load, while three honest holders keep the key."""
    A = born(n, c, "drawn")
    S, T = Holder(n, "stranger", True), Taker(n, A.O.vk, A.h)
    B = A.moved(A.good[0], S)
    kd = B.deal(tell=False)
    A.refuse(kd), B.clear(), A.give(), A.deal(), A.mark(), A.O.load(A.O.backup()), A.O.disk.update(mark=dict(A.O.disk["mark"], sig=bytes(32)))
    how == "word" and A.O.word(kd=kd, shown=True, key=S.key), how == "start" and A.O.restart()
    how == "note" and (blur(A.O), A.O.publish(), clear_up(A.O)), how == "record" and (hole(A.O), A.O.publish(), refill(A.O)), A.O.copies and A.O.load(A.O.copies[-1])
    (m := A.O.publish()) and T.take(**m)
    if later:
        return not (m or A.run() or A.O.restart() or A.O.publish() or A.O.load(A.O.backup()) or A.end() or A.O.publish()) and A.signs() and not A.shows()
    return bool(T.got and not A.shows(T.got[0]) and A.signs(T.got[0]))


def cast_out(n, c, how):
    """The holders of an imported key have erased, and the next start under the note reads the kind of job."""
    A = born(n, c, "import")
    A.refused(), A.clear(), miscast(A.O, how), A.O.restart()
    return A.stuck()


def courses(A, down, up, last, calm, short):
    """All courses of the dealer of A and its caller under these moves. Those of down need no running process, a move whose name starts with cut stops the process, and those of calm do not start it.
    It gives the number of states, or the first course in which the move named last works after a whole word. With short it tries the shortest courses first."""
    look = lambda D: (D["key"], bool(D["lsk"]), sorted(map(sorted, D["parts"].values())), D["mark"] and D["mark"]["sig"], D["rec"]["end"], D["rec"]["count"], D.get("done"), D["kind"]["end"])
    field = lambda x: (x["old"], x == CLEAN, x.get("was") == CLEAN)      # the note on the disk; a load writes it, whatever the copy holds
    seen, todo = set(), deque([(A, False, False, ())])
    while todo:
        F, given, stopped, course = todo.popleft() if short else todo.pop()
        for name, move in (down if stopped else up).items():
            if name in ("load", "last") and not F.O.copies:
                continue
            G, P = copy.copy(F), copy.copy(F.O)
            G.O, P.disk, P.copies, P.void, P.ears = P, twin(P.disk), [twin(D) for D in P.copies], set(P.void), {}
            if move(G) and name == last and given:
                return ", ".join((*course, name))
            new = given or name == "word", name.startswith("cut") or stopped and name in calm
            if (at := repr((look(P.disk), field(P.disk["note"]), [look(D) for D in P.copies], sorted(P.void), P.stopped, bool(G.owed), new))) not in seen:
                seen.add(at), todo.append((G, *new, (*course, name)[:99 * short]))
    return len(seen)


def faults(key):
    """Starts, loads of copies, tears of record, note and key, and each of these reading true again."""
    return dict(start=lambda F: F.O.restart(), load=lambda F: F.O.load(F.O.copies[0]), last=lambda F: F.O.load(F.O.copies[-1]), hole=lambda F: hole(F.O), refill=lambda F: refill(F.O), blur=lambda F: blur(F.O), clear_up=lambda F: clear_up(F.O),
                rot=lambda F: F.O.disk["key"] is not None and F.O.disk.update(key=Lin(0)), heal=lambda F: F.O.disk["key"] is not None and F.O.disk.update(key=key))


def tear_mark(F): F.O.marked() and F.O.disk.update(mark=dict(F.O.disk["mark"], sig=bytes(32), was=F.O.disk["mark"]))
def mend_mark(F): F.O.disk["mark"] and F.O.disk.update(mark=F.O.disk["mark"].get("was", F.O.disk["mark"]))


def walk(kind, drop=(), short=False, named=True, bare=True, wide=False):
    """All courses of the dealer on one dealing, which the word names, once a thief and the cheater have taken bytes: the last report or a refusal, mark, string, starts, two copies and their loads,
    tears of mark, record, note and key, a record, note or key that reads true again, the end of a stop with the word or without it, the word whole or cut. No taker may take the key after a whole word.
    named: the word names the leaked key. bare: a stop may end without this word, against the rule for the caller.
    wide: one copy only, but the kind tears too, and kind and mark may read true again."""
    A = born(Land(0, drop), 1, kind)
    h, kd = A.good[0], A.O.start()
    said = Four(A.n, [thief(A, h) if x is h else x for x in A.h], A.O).hand(tell=False)
    [A.O.hear(**a) for a in said[:3]]
    T, known = Taker(A.n, A.O.vk, A.h), A.shows() and A.O.pk
    def string(F): T.got = None; (m := F.O.publish()) and T.take(**m); return T.got and T.got[0] == known
    def word(F, cut): F.O.cut = cut; F.drop(kd, h.key if named else None, True); F.O.cut = False
    def unsaid(F): F.owed = []; F.lift()
    down = dict(faults(A.O.disk["key"]), tear=tear_mark)
    if wide:
        down.update(mend=mend_mark, unkind=lambda F: no_kind(id)(F.O), rekind=lambda F: F.O.disk.update(kind=closed(F.O.disk["kind"])))
    up = dict(down, mark=lambda F: F.O.mark(), report=lambda F: F.tell(A.h[3], "report", kd, said[3]["body"]), refuse=lambda F: F.refuse(kd), lift=Four.lift, bare=unsaid if bare else Four.lift, string=string,
              backup=lambda F: len(F.O.copies) < 2 - wide and F.O.backup(), word=lambda F: word(F, False), cut=lambda F: word(F, True))
    return courses(A, down, up, "string", ("tear", "hole", "refill", "blur", "clear_up", "rot", "heal", "mend", "unkind", "rekind"), short)


def walk_two(drop=(), short=False, copies=False):
    """All courses of the dealer of an import on two dealings, once a stranger on a wrong link and the cheater hold bytes of the first one, which the word names with this link: the moves of walk, the true list,
    reports of erasure and the next dealing with its reports. It allows tears of the key and no copy, or one copy and no tear of the key. No string may leave after a whole word."""
    A = born(Land(0, drop), 1, "import")
    S = Holder(A.n, "stranger", True)
    B = A.moved(A.good[0], S)
    kd, who = B.deal(tell=False), {h.key: h for h in [*A.h, S]}
    A.O.seed, known = A.n.rng.bytes(32), A.shows() and A.O.pk
    def string(F): return (m := F.O.publish()) and m["pk"] == known
    def word(F, cut): F.O.cut = cut; F.drop(kd, S.key, True); F.O.cut = False
    def unsaid(F): F.owed = []; F.lift()
    def clear(F): F.O.words(kd=kd, opens=[]) is None or [F.tell(x, "erased", kd) for x in B.h]
    def report(F, *js): p = F.O.disk["parts"].get(at := F.O.live(), {}); [F.tell(who[p["map"][j]], "report", at, p["sums"][j]) for j in js if "sums" in p]      # as after a handing
    down = {k: v for k, v in dict(faults(A.O.disk["key"]), tear=tear_mark).items() if k not in ("last", *("rot", "heal") * copies)}
    up = dict(down, mark=lambda F: F.O.mark(), three=lambda F: report(F, 0, 1, 2), report=lambda F: report(F, 3), refuse=lambda F: F.O.live() and F.refuse(F.O.live()), lift=Four.lift, bare=unsaid, string=string,
              list=Four.give, clear=clear, deal=lambda F: F.O.start(), backup=lambda F: len(F.O.copies) < copies and F.O.backup(), word=lambda F: word(F, False), cut=lambda F: word(F, True))
    return courses(A, down, up, "string", ("tear", "hole", "refill", "blur", "clear_up", "rot", "heal"), short)


def walk_early(drop=(), short=False):
    """All courses of the dealer of an import on two dealings, once a key of a link has leaked and before bytes leave on it: refusals, reports of erasure, the next dealing, starts, a copy and its load,
    tears of record, note and key, each of these reading true again, the word, which comes once, and the end of a stop, whole or cut before or after the word. No bytes may leave on this link after the word."""
    A = born(Land(0, drop), 1, "import")
    h, kd = A.good[0], A.O.start()
    A.hand([x for x in A.good if x is not h])
    A.O.seed, hello = A.n.rng.bytes(32), thief(A, h).hello(dealer=A.O.vk, key=h.key)
    def clear(F): F.O.words(kd=kd, opens=[]) is None or [F.tell(x, "erased", kd) for x in A.h]      # all erase and report, once the dealer sends words
    def word(F): F.said = getattr(F, "said", 0) or F.drop(kd, h.key) or 1
    down = {k: v for k, v in faults(A.O.disk["key"]).items() if k != "last"}
    up = dict(down, refuse=lambda F: F.O.live() and F.refuse(F.O.live()), clear=clear, deal=lambda F: F.O.start(),
              backup=lambda F: F.O.copies or F.O.backup(), word=word, lift=Four.lift, cut0=lambda F: F.lift(0), cut1=lambda F: F.lift(1), send=lambda F: F.O.send(number=A.h.index(h), **hello))
    return courses(A, down, up, "send", ("hole", "refill", "blur", "clear_up", "rot", "heal"), short)


def relayed(n, c, kind):
    """The cheater signs the fresh key of an honest holder as its own opening."""
    A = born(n, c, kind)
    h, X, kd = A.good[0], A.bad[0], A.O.start()
    e = h.hello(dealer=A.O.vk, key=h.key)["e"]
    h.take(**A.O.send(number=c, e=e, key=X.key, sig=n.sign(X.links[X.key], "hello", A.O.vk, X.key, e)))
    return h.files.get((A.O.vk, kd), {}).get("i") == c


def leaves(n, c):
    """An honest holder leaves, and the word does not reach it. It is read only if the dealer has counted it out."""
    A = born(n, c, "import")
    kd, h = A.deal(tell=False), A.good[0]
    A.O.word(kd=kd, shown=False), A.words(kd, [x for x in A.h if x is not h]), A.moved(h).run()
    if A.O.count_out(key=h.key):
        h.read()
    return A.shows()


def counted(n, c, kind, how):
    """A copy of the record that lacks the dealing is loaded, in the job or after its end."""
    A = born(n, c, kind)
    h = A.good[0]
    A.moved(h)
    old = copy.deepcopy(A.O.disk)
    A.give(), A.deal(tell=False) if how == "in" else A.run()
    A.O.load(old if how == "in" else dict(A.O.disk, rec=old["rec"]))
    if A.O.count_out(key=h.key):
        h.read()
    return A.shows()


def repeated(n, c, kind):
    """A holder cannot report its erasure, so the dealer repeats its word in each round, between the opening of a handing and its bytes. No message is lost. A dealer that sends the word outside its handings ends without the rule."""
    A = born(n, None, kind)
    kd, h = A.deal(tell=False), A.h[c]
    h.unsure = True
    A.O.word(kd=kd, shown=False), A.words(kd), A.O.start(), A.hand([x for x in A.h if x is not h])
    for _ in range(CAP + 1):
        hello = h.hello(dealer=A.O.vk, key=h.key)
        A.words(kd, [h])
        (a := A.take(h, A.O.send(number=c, **hello))) and A.O.hear(**a)
        if A.end():
            return False
    return True


def torn_record(n, c, kind, how):
    """A false mark stands on the disk after three reports, or the record tears after the mark."""
    A = born(n, c, kind)
    if how == "mark":
        A.O.disk["mark"] = A.O.public(A.deal(who=A.good[1:] + A.bad), Taker(n, A.O.vk, A.h).names) | dict(sig=bytes(32))
        A.O.restart()
        return A.O.disk.get("done") and A.stuck()
    A.O.start(), A.O.backup(), A.hand(), A.mark(), how == "late" and A.O.finish()
    A.O.disk["rec"]["count"] = 0
    out = A.O.publish()
    A.O.read()
    return not out or A.shows()


def honest(c, kind, how):
    def run(n):
        A = born(n, c, kind)
        B, old, said, ok = A, A.O.backup(), [], []
        if how == "retry":
            A.O.start(), A.hand(tell=False), A.O.crash(), [h.restart() for h in A.h]
        if how in ("false", "move"):
            kd = A.refused()
            A.clear(), said.append(A.words(kd, hold=True))      # repeated words, which come after the end
        if how == "move":
            B = A.moved(A.good[0])
        if how == "torn":
            A.O.disk["parts"][A.O.start()]["seed"] = bytes(32)
        if how == "slip":      # two keys stand under each other's names
            A.give(keys=[A.h[j].key for j in (1, 0, 2, 3)]), A.O.word(kd=A.deal(tell=False), shown=False, key=A.h[0].key), A.give()
        if how == "stop":      # the same slip, and the key reads false at the word and at the first end of the stop
            A.give(keys=[A.h[j].key for j in (1, 0, 2, 3)])
            kd, key = A.deal(tell=False), A.O.disk["key"]
            A.O.disk.update(key=Lin(0)), A.drop(kd, A.h[0].key), A.O.restart(), A.lift(), ok.append(A.O.halted()), A.O.disk.update(key=key), A.lift(0), A.O.restart(), A.lift(), A.give()
        if how == "load":
            A.deal(who=A.good), A.O.load(old)
            if kind == "import":
                return not A.run() and A.O.whole() and A.signs() and not A.shows()
            B = Four(n, A.h, Dealer(n, "next", kind))
            B.give(), A.O.copies.clear()
        out, T = B.run(), Taker(n, B.O.vk, B.h)
        if how == "move":
            ok.append(A.O.count_out(key=A.good[0].key)), A.good[0].read()
        [B.deliver(w, tell=False) for w in said], [h.restart() for h in B.h], T.take(**out), A.O.read(), B.O.read()
        [h.approve(at=(B.O.vk, out["kd"]), msg="later") for h in B.good]
        return all(ok) and T.got and B.sign((B.O.vk, out["kd"]), "later", B.good) == T.got[0] and not B.shows()
    return run


def both(play, *a, kinds=("import", "drawn"), at=(0, 1, 3)): return [lambda n, c=c, k=k: play(n, c, k, *a) for k in kinds for c in at]
def kept(play, *a): return [lambda n, c=c: play(n, c, *a) for c in (0, 1, 3)]
def blinks(tear, heal, kinds): return sum((both(blinked, how, tear, heal, kinds=kinds) for how in ("four", "open", "leak")), [])


IMPORT, DRAWN = dict(kinds=("import",)), dict(kinds=("drawn",))
TABLE = (("dealer from link", "the dealer comes from the link: the cap is used up", both(planted, "cap")),
         ("dealer from link, equal digest", "the same with no test of digests: no three sign", both(planted, "first")),
         ("dealer from link, once", "the same with keys that are replaced: no three sign", both(planted, "late")),
         ("once", "one taking, with one machine at two numbers: no three sign", both(twice, "end")),
         ("key for each job", "a holder's key of a link serves one job: the key shows, once a key of an ended job has leaked", both(reused)),
         ("store before report", "keys are stored first: no three sign", both(faulty, "crash")), ("report from store", "a report reads the store: the same", both(faulty, "torn") + both(faulty, "rest")),
         ("no own erasure", "no erasure at a restart: the same", both(faulty, "crash")), ("report at repeat", "a report at a repeat: the job never ends", both(unheard, "report")),
         ("approval by filing", "approvals lie with their keys: a forgery", both(crossed_lists, "list")), ("answer by filing", "the named keys answer: three honest holders do not sign", both(crossed_lists, "answer")),
         ("first word only", "only the first word ends handings, beside a holder that cannot report its erasure: the job never ends", both(repeated)),
         ("name in word", "a word names one dealing: no three sign", both(replayed)), ("word from filer", "it takes keys of this dealer only: the same", both(foreign, "other") + both(foreign, "generated")),
         ("signer goes", "the signer goes: a later read gives the key", kept(stays, "memory")), ("copies of keys go", "copies go: the same", kept(stays, "copy")), ("handings go", "open handings end: the same", kept(stays, "flight")),
         ("handings go, bar", "the bar, with handings kept: the same", kept(stays, "late")), ("erasure before report", "the erasure is written first: the same", kept(stays, "crash")),
         ("dealer in erasure report, key for each job", "its report names the dealer, with one key of a holder for two jobs: the same", kept(stays, "other")), ("name in erasure report", "and the dealing: the same", kept(stays, "name")),
         ("bar for dealer", "the bar holds for this dealer alone: beside a corrupt second dealer that knows each name in time, all dealings stall and the job never ends", both(barred)),
         ("erasure report at repeat", "a report at a repeated word: the same", both(unheard, "repeat", **IMPORT)), ("report if none filed", "a report with nothing filed: the same", both(unheard, "never", **IMPORT)),
         ("dealer signed", "the dealer's signature: an outsider takes a stranger's key", both(outsider, "stranger")),
         ("list signed", "the signature covers the list: after a slip in the list it takes a key that has shown", both(astray, "unseen")), ("list compared", "the list is compared: the same", both(astray, "unseen")),
         ("own link key, list signed", "the signature covers the list, with one key of the dealer for two jobs: it takes the key of another list", both(outsider, "list")),
         ("own link key, list compared", "the list is compared, with one key of the dealer for two jobs: the same", both(outsider, "list")),
         ("own link key", "the key of the links serves one job: no three sign", both(foreign, "same")),
         ("distinct", "four keys that differ: the key shows", both(two_strings, "list")), ("new name", "a new name, on a seed that repeats: the same", both(two_strings, "seed")),
         ("holders by key", "holders are told apart by their keys: a later read gives the key", kept(stays, "alias") + kept(stays, "heir")),
         ("drop names dealing", "a word to drop names its dealing: the cap is used up", both(burnt, "word")), ("no string once shown", "no string once the key has shown: an outsider takes it", both(found, "mark") + both(found, "four") + both(found, "copy")),
         ("start ends the word", "after a crash in this step the next start ends it: the same, once the record tears or a copy is loaded", both(found, "cut tear") + both(found, "cut copy")),
         ("start ends the word, no string once given up", "the same with no test at the string: with no further fault, or on a copy that shows the job given up", both(found, "cut") + both(found, "cut after")),
         ("word under the note", "no string beside a torn record or after a load: the same", both(found, "note") + both(found, "load")),
         ("word with no mark", "nor once the mark has torn too: the same", both(found, "load copy soon") + both(found, "first load copy soon") + both(found, "copy note", **IMPORT)),
         ("import not looked up", "for an import nothing is looked up in the mark: the same, on a word that names a void dealing", both(looked_up, "tear", **IMPORT) + both(looked_up, "load", **IMPORT)),
         ("draw looked up", "for a draw the word is looked up: no outsider gets the string of a key that has not shown", both(looked_up, "tear", **DRAWN) + both(looked_up, "load", **DRAWN)),
         ("kind apart", "the kind of job lies apart from the record: beside a torn record a draw counts as an import, and after a crash in the word an outsider takes a key that has shown", both(found, "copy note cut", **DRAWN)),
         ("kind apart, kind digest", "the same with no digest: an outsider takes a key that has shown; no three sign, and the dealer has no key", both(looked_up, "hole", **IMPORT) + kept(cast_out, "hole")),
         ("kind digest", "it has a digest: the same", both(looked_up, "kind", **IMPORT) + kept(cast_out, "kind")),
         ("torn note counts, note at torn note", "a torn note counts as the note, with no write at this read: an outsider takes a key that has shown", both(found, "four load blur", **IMPORT)),
         ("note at torn note", "the step that reads it writes the note, on a clean field that reads false during one word, for an import or a draw beside a torn kind: the same", blinks(blur, clear_up, **IMPORT) + blinks(no_kind(blur), clear_up, **DRAWN)),
         ("note at torn note, old draw goes", "the same for a draw that does not go at this read", blinks(blur, clear_up, **DRAWN)),
         ("note at torn record", "a step that reads a torn record writes it too, on a record that reads false during one word, for an import or a draw beside a torn kind: the same", blinks(hole, refill, **IMPORT) + blinks(no_kind(hole), refill, **DRAWN)),
         ("note at torn record, old draw goes", "the same for a draw that does not go at this read", blinks(hole, refill, **DRAWN)),
         ("no new mark on old", "no new mark under the note: the same", both(flicker) + both(found, "copy note", **IMPORT)),
         ("string goes", "the stored string goes with its copies: the same", both(found, "tear") + both(found, "copy") + both(found, "load copy soon") + both(found, "copy note", **IMPORT)),
         ("list goes at drop", "the list goes at a drop: the same", both(found, "list", **DRAWN)), ("drop names link", "a drop ends the live dealing on this link: the same", both(found, "next", **DRAWN)),
         ("stop stored", "a stop is stored: the same", both(found, "early", **IMPORT)), ("stop stored, given up at a stop", "the same with giving up in this write, once the key has shown", both(found, "torn", **IMPORT)),
         ("given up at a stop", "giving up in this write alone, on a word that names no key of a link, once a word ends the stop: the same", both(found, "torn lift bare", **IMPORT)),
         ("word at a stop", "a stopped dealer takes such a word: the same", both(found, "torn stop lift bare", **IMPORT)),
         ("carried from the failure", "the end of a stop carries the word on a leaked key that met the failure: the same", both(found, "early lift", **IMPORT) + both(found, "early lift heal", **IMPORT)),
         ("carried from the failure, given up at a stop", "the same with giving up in the write of the stop, once the key has shown", both(found, "torn lift", **IMPORT) + both(found, "torn lift heal", **IMPORT)),
         ("carried from the stop", "it carries the word that came in the stop: the same", both(found, "early stop lift", **IMPORT) + both(found, "early stop lift heal", **IMPORT)),
         ("carried from the stop, word at a stop", "the same with the word at a stop, once the key has shown", both(found, "torn stop lift", **IMPORT) + both(found, "torn stop lift heal", **IMPORT)),
         ("stop ends last", "the stop ends in the last write: the same, after a crash in this act, or on a second word behind one that fails again",
          both(found, "early crash lift", **IMPORT) + both(found, "early heal crash lift", **IMPORT) + both(found, "early stop heal crash lift", **IMPORT) + kept(behind)),
         ("other words end", "it carries no other word: three honest holders do not sign", kept(stalled, "report") + kept(stalled, "new")),
         ("no mark once given up, no string once given up", "no mark and no string once an import is given up: the same", both(astray, "later", **IMPORT)),
         ("no mark once given up", "no mark alone, once the record tears after it: the same", both(astray, "tear", **IMPORT)),
         ("keys in list", "the string holds the keys of links: the same", both(astray, "unseen")), ("holder in bytes", "bytes name their holder: an honest holder files the number of the cheater", both(relayed)),
         ("new key", "a new key at each draw: an outsider takes a key that has shown", both(astray, **DRAWN)), ("given up, no mark once given up, no string once given up", "an import is given up, at the deal, the mark and the string: the same", both(astray, **IMPORT)), ("given up on a void", "also on a void dealing: the same", both(astray, "first", **IMPORT)),
         ("count stored", "the count lasts: the cap is passed", both(burnt, "count")),
         ("wait", "a new dealing waits for erasures: a later read gives the key", kept(stays, "none")), ("all that stay", "from all that stay: the same", kept(stays, "three")), ("each void name", "on each void name: the same", kept(stays, "twice")),
         ("three of the same", "three on the same list: three honest holders do not sign again", kept(withheld)), ("not from leaver", "none from one that leaves: the job never ends", both(unheard, "left", **IMPORT)),
         ("dealing before bytes", "the dealing is stored first: a later read gives the key", kept(stays, "forgot")),
         ("record digest", "the digest of the record: a later read gives the key; an outsider takes a key that has shown", kept(stays, "hole") + both(astray, "hole", **IMPORT)), ("mark signed", "a mark passes its signature: no three sign", both(torn_record, "mark")), ("sealed bytes", "the test on sealed bytes, after a slip of the machine: the key shows", both(two_strings, "seal")),
         ("retry digest, sealed bytes", "the digest of the part, with this test: the same", both(two_strings, "torn")), ("link of number, sealed bytes", "the link of the number, with this test: the same", both(two_strings, "hello")),
         ("link of number", "the link of the number alone, after a leak and a slip: the same", both(two_strings, "stale")), ("retry digest", "the digest of the part alone, on a torn entry: no three sign", both(doubled)),
         ("map stays", "the map stays: the key shows", both(two_strings, "slip")), ("no retry after report", "no retry after a report: the same", both(two_strings, "leak")),
         ("link of report", "a report comes on its link: the cap is used up", both(burnt, "forged")), ("report names live", "it names the live dealing: the same", both(burnt, "old")),
         ("equal digest", "equal digests, with one machine at two numbers: no three sign", both(twice, "end")),
         ("key passes at void", "the stock key passes its tests at the void: no three sign, and the dealer has no key and no bytes", kept(torn_key, "void")), ("key passes at word", "and at a word: the same", kept(torn_key, "words")),
         ("import stays", "with no mark an imported key stays: no three sign, and the dealer has no key", both(found, "four kept", **IMPORT) + both(found, "cut copy kept", **IMPORT)),
         ("void before words", "the void is stored first: no three sign", both(crossed, "crash")), ("void only", "words on void names only: the same", both(crossed, "live")),
         ("no void on four", "no void on four matches: the same", both(crossed, "mark")), ("no void on four, live at mark", "the same with no test for a live dealing at the mark", both(crossed, "late")),
         ("no void on four, one act", "the same with test and mark apart", both(crossed, "between")), ("four reports", "four reports: the same", both(crossed, "few")),
         ("no void on four, no void after mark", "the same with a void after the mark", both(crossed, "after") + both(crossed, "torn")), ("part goes at void", "the part goes at the void: a later read of the dealer gives the key", both(theft, "void", **IMPORT)),
         ("mark before string", "the mark comes before the string: an outsider holds a void name", both(outsider, "early")), ("erasure before string", "so does the erasure: a later read of the dealer gives the key", both(theft, "soon")),
         ("key goes", "the key goes: the same", both(theft, "plain")), ("seed goes", "the seed goes: the same", both(theft, "plain", at=(0, 1), **IMPORT) + both(theft, "plain", **DRAWN)), ("bytes go", "the bytes go: the same", both(theft, "plain")), ("copies go", "copies go: the same", both(theft, "copy")),
         ("link key goes", "the key of the links goes: no three sign", both(foreign, "thief")),
         ("old import rests", "an old record of an import rests: a later read gives the key", kept(stays, "load")),
         ("old import rests, no report under the note, no new mark on old", "the same with reports that count and a new mark under the note: no three sign", both(crossed, "load", **IMPORT)),
         ("old draw goes", "an old record of a draw goes, after a crash in the word: an outsider takes a key that has shown", both(found, "copy note cut", **DRAWN)),
         ("old draw goes, no report under the note, no new mark on old", "the same with reports that count and a new mark under the note: no three sign", both(crossed, "load", **DRAWN)),
         ("each old start", "it goes at each start under the note, after a crash in the word: an outsider takes a key that has shown", both(found, "load copy cut", **DRAWN) + both(found, "first load copy cut", **DRAWN)),
         ("report of leaver", "a report before a holder is counted out: a later read gives the key", kept(leaves)), ("no count on old", "none is counted out on an old record: the same", both(counted, "in") + both(counted, "after")),
         ("off the list", "it is off the list: the key shows", both(returns, "on")), ("out stays out", "it stays off later lists: the same", both(returns, "back")),
         ("mark under the note", "a mark serves beside a torn record: no outsider gets the string", both(torn_record, "soon") + both(torn_record, "late")))
IDLE = (("bar", "the bar alone", kept(stays, "late")), ("holder in word", "the holder in a word", both(forwarded)), ("dealer in erasure report", "the dealer in a report of erasure alone", kept(stays, "other")),
        ("no report under the note", "the bar on reports under the note alone", both(crossed, "load")), ("torn note counts", "the rule that a torn note counts, alone", both(found, "four load blur", **IMPORT) + both(blinked, "four", blur, clear_up)),
        ("note at torn note", "the write of the note at a torn note alone, for a draw whose kind reads true", blinks(blur, clear_up, **DRAWN)), ("note at torn record", "the write of the note at a torn record alone, for a draw whose kind reads true", blinks(hole, refill, **DRAWN)),
        ("false report voids", "a void at a false report", both(twice, "on")), ("digests go", "the erasure of digests", both(theft, "plain")), ("erasure at start", "the erasure at a start alone", both(theft, "crash")),
        ("given up", "the test at the deal alone", both(astray, **IMPORT)), ("no string once given up", "the test at the string alone", both(found, "cut") + both(found, "cut after") + both(astray, "later", **IMPORT)),
        ("live at mark", "a live dealing at the mark alone", both(crossed, "late")), ("one act", "one act alone", both(crossed, "between")), ("no void after mark", "no void after the mark alone", both(crossed, "after") + both(crossed, "torn")))
OPENS = [(kind, rule) for rule in ("word with no mark", "no new mark on old") for kind in ("import", "drawn")] + [("import", rule) for rule in ("note at torn note", "note at torn record")]
OPENS += [("drawn", rule + ", old draw goes") for rule in ("note at torn note", "note at torn record")]
OPENS += [(kind, rule) for rule in ("no string once shown", "word under the note", "string goes") for kind in ("import", "drawn")]
STOPS = ("word at a stop", "given up at a stop", "no mark once given up")
WIDE, VOIDS = ("note at torn note", "word with no mark"), (("given up on a void", False), ("import not looked up", False), ("word with no mark", True))
LEAKS = ("stop stored", "carried from the failure", "carried from the stop", "stop ends last", "list goes at drop", "drop names link", "note at torn note", "note at torn record", "old import rests")

good = []
def check(text, ok): print("%s  %s" % ("ok  " if ok else "FAIL", text), flush=True); good.append(ok)
if __name__ == "__main__":
    runs = [honest(c, kind, how) for c in (None, 0, 1, 3) for kind in ("import", "drawn") for how in ("plain", "retry", "false", "move", "torn", "slip", "load") if c is not None or how in ("plain", "retry", "torn", "slip")]
    runs += [honest(c, "import", "stop") for c in (None, 0, 1, 3)]
    pool = ProcessPoolExecutor(4)
    whole, nameless = [pool.submit(walk, kind) for kind in ("import", "drawn")], [pool.submit(walk, kind, (), False, False) for kind in ("import", "drawn")]
    two, wide = [pool.submit(walk_two, (), False, copies) for copies in (True, False)], [pool.submit(walk, kind, (), False, True, True, True) for kind in ("import", "drawn")]
    voids, wider = [pool.submit(walk_two, (rule,), True, copies) for rule, copies in VOIDS], [pool.submit(walk, "drawn", (rule,), True, True, True, True) for rule in WIDE]
    stopped, carried = [pool.submit(walk, "import", (rule,), True, False) for rule in STOPS], [pool.submit(walk, "import", (rule,), False, True, False) for rule in STOPS]
    alone, early = [pool.submit(walk, "drawn", (rule,)) for rule in ("note at torn note", "note at torn record", "old draw goes")], pool.submit(walk_early)
    opened, leaks = [pool.submit(walk, kind, rules.split(", "), True) for kind, rules in OPENS], [pool.submit(walk_early, (rule,), True) for rule in LEAKS]
    controls(check, TABLE, IDLE, runs, Land)
    wins = lambda *hows: tuple(sum(bool(p(Land(i))) for i, p in enumerate(sum((both(found, how + more) for how in hows), []))) for more in ("", " again"))
    got = wins("cut hidden", "cut before", "load cut", "load copy cut soon", "cut blink")
    check("a limit: after a crash in the word that the key has shown, the note stands before a start has ended it, and an outsider takes the key in %d of 30 runs, or in %d if the word comes again" % got, got == (30, 0))
    got = wins("lost", "first lost")
    check("a limit: after the whole word a store that the host could not erase is loaded, and an outsider takes the key in %d of 12 runs, or in %d if the word comes again" % got, got == (12, 0))
    got = tuple(sum(bool(p(Land(i))) for i, p in enumerate(sum((both(blinked, how, w(tear), heal, True, **k) for how in ("four", "open", "leak") for tear, heal in ((blur, clear_up), (hole, refill))), [])))
                for k, w in ((IMPORT, lambda tear: tear), (DRAWN, lambda tear: tear), (DRAWN, no_kind)))
    check("a limit: beside a failed read in a word the store loses the write of the note unseen, and an outsider takes a known key in %d of 18 runs of an import, in %d of 18 of a draw, whose erasure lands, and in %d of 18 of a draw beside a torn kind" % got, got == (18, 0, 18))
    got = tuple(sum(p(Land(i)) for i, p in enumerate(kept(sound_key, how))) for how in ("", "word", "start", "note", "record"))
    check("a cost: under the note with a torn mark a copy gives out the sound key of a draw in %d of 3 runs, in %d after a word on a void dealing, in %d after a start, and in %d and %d after a failed read of note or record" % got, got == (3, 0, 0, 0, 0))
    got = tuple(sum(p(Land(i)) for how in hows for i, p in enumerate(kept(sound_key, how, True))) for hows in (("word", "start", "note", "record"), ("",)))
    check("the same: no new string follows and three honest holders keep the key in %d of these 12 runs, and in %d of the 3 in which the copy gives it out" % got, got == (12, 0))
    got = sum(bool(p(Land(i))) for i, p in enumerate(both(ended, blur, clear_up) + both(ended, hole, refill) + both(ended, no_kind(blur), clear_up, **DRAWN) + both(ended, no_kind(hole), refill, **DRAWN)))
    got = got, sum(bool(p(Land(i))) for i, p in enumerate(both(ended, id, id) + both(ended, no_kind(id), id, **DRAWN)))
    check("a cost: one failed read of note or record before the mark, at a request for the string, ends the job in %d of 18 runs, where an imported key stays and a drawn one goes, or stays beside a torn kind; in %d of 9 with no failed read" % got, got == (18, 0))
    got = tuple(sum(bool(p(Land(i))) for i, p in enumerate(kept(stalled, how))) for how in ("link", "new"))
    check("a cost: beside a torn key a carried word keeps the dealer stopped with its part, and three honest holders do not sign in %d of 3 runs, or in %d on a word that is not carried" % got, got == (3, 0))
    count, course = lambda x: isinstance(x.result(), int), lambda x: isinstance(x.result(), str)
    print("moves of the walks: hole, blur, rot, tear, unkind: the record, the field of the note, the key, the mark or the kind reads false; refill, clear_up, heal, mend: it reads true again; backup, load: a copy is made or loaded; word: the caller's word;")
    print("lift, cut0: the stop ends with the words that it carries, or the process stops before them; clear: all holders erase and report; list: the true list; three, report: three reports, the fourth; string, send: the string or bytes leave")
    check("a walk over %s states of an import and %s of a draw: no string leaves after a whole word" % tuple(x.result() for x in whole), all(map(count, whole)))
    for (kind, rules), x in zip(OPENS, opened):
        check("the walk finds such a string with '%s' dropped, %s: %s" % (rules.replace(", ", "' and '"), kind, x.result()), course(x))
    check("the walk of a draw finds none with only one of 'note at torn note', 'note at torn record' and 'old draw goes' dropped, over %s, %s and %s states" % tuple(x.result() for x in alone), all(map(count, alone)))
    check("the same walk on a word that names no key of a link, over %s states of an import and %s of a draw: no string leaves" % tuple(x.result() for x in nameless), all(map(count, nameless)))
    for rule, x in zip(STOPS, stopped):
        check("on such a word it finds a string with '%s' dropped, import: %s" % (rule, x.result()), course(x))
    check("on a word that names the leaked key, which each end of a stop carries, it finds none with one of these three rules dropped, over %s, %s and %s states" % tuple(x.result() for x in carried), all(map(count, carried)))
    check("the first walk with one copy, a kind that tears, and a kind and mark that read true again, over %s states of an import and %s of a draw: no string leaves" % tuple(x.result() for x in wide), all(map(count, wide)))
    for rule, x in zip(WIDE, wider):
        check("with these moves it finds a string with '%s' dropped, drawn: %s" % (rule, x.result()), course(x))
    check("a walk on two dealings of an import, over %s states with a copy and %s with tears of the key: no string leaves after a whole word on the first one" % tuple(x.result() for x in two), all(map(count, two)))
    for (rule, _), x in zip(VOIDS, voids):
        check("this walk finds such a string with '%s' dropped: %s" % (rule, x.result()), course(x))
    check("a walk over %s states of an import after a leak: no bytes leave on this link after the word" % early.result(), count(early))
    for rule, x in zip(LEAKS, leaks):
        check("this walk finds such bytes with '%s' dropped: %s" % (rule, x.result()), course(x))
    print("%d plays in %d rows that work, and %d plays in %d idle rows" % (sum(len(r[2]) for r in TABLE), len(TABLE), sum(len(r[2]) for r in IDLE), len(IDLE)))
    sys.exit(0 if all(good) else 1)
