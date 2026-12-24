#!/usr/bin/env python3
"""A model on messages of proofs/glaze-renewal.md: renewals at 3 of 5, 4 of 6 and 2 of 4, on pair seeds.
Run: python3 renewal_inputs.py   (from code/calc/variants; needs numpy; about a minute)

Each play must fail under all rules. With the rule, or the rules, of a row dropped, at least one play of the row must work, or none if the row is idle. Places 0 and 1 cheat in each committee unless a play says otherwise.
The steps are those of Tables 1 and 2, on messages that are copied between parties. Hashes, the KEM, signatures, slot 0 and signing are ideal. The key has two values, and a release is the mean of many responses.
There is no dither, check of rests, keyed tag, guard, second forming, count or cap, so a fault stands for one under a true tag. (R0) runs at the bind and at a parcel, one ledger serves all operators, and other births stay after the note.
Where the tests on numbers are dropped, a number outside a committee reads the key of this number modulo N, and a later parcel under one number takes the place of an earlier one.
"""
import sys

from _inputs_kit import controls
from _renewal import *

failed, LOST, small, budget = [], 0.99, [], []


def check(what, ok):
    print("ok  " if ok else "FAIL", what, flush=True)
    ok or failed.append(what)


def shown(n, left):
    """Each variance under 0.99 counts, where the budget leaves 1. A last check asks that both values of the key are then fixed."""
    left < LOST and small.append(n.most)
    return left < LOST


def over(left):
    left < LOST and budget.append(left)
    return left < LOST


class Group:
    """A committee and its coordinator. With no parent an ideal dealer makes the key."""

    def __init__(g, n, cls="35w2", old=None, bad=(0, 1), on=None, plan=None, own=False, late=False, **over):
        size, g.n, g.old, g.bad = CODE[cls][1], n, old, bad
        g.M = [x or Machine(n, "m") for x in on or [None] * size]
        g.P = [Place(n, g.M[j], j in bad) for j in range(size)]
        d = old.desc if old else dict(plan=(2, 2), key=n.rng.bytes(32), slot=-1, order=-1)
        g.desc = {"class": cls, **dict(plan=plan or d["plan"], key=d["key"], slot=d["slot"] + 1, order=d["order"] + 1, a=0, parent=old and old.did, ek=[p.ek for p in g.P], vk=[p.vk for p in g.P]), **over}
        g.did, g.T, g.kid, g.acks, g.agree, g.kept, g.seen = H(g.desc), CODE[cls][0], None, {}, {}, {}, ()
        late or g.bind()
        old or g.bound and g.dealt(own)

    def bind(g): g.bound = all([p.bind(g.desc, g.old and g.old.desc) for p in g.P])
    def read(g, who): g.seen += tuple(who); [g.M[j].read() for j in who]
    def forge(g, k):
        """The adversary signs both labels for places that it controls or has read."""
        for c in {*g.bad, *g.seen}:
            x = g.did, g.desc["order"], k, g.desc["key"], g.old.did, c
            g.cert(k)[c], g.cert(k, g.kept)[c] = g.n.sign(g.P[c].vault, *g.n.acked(*x)), g.n.sign(g.P[c].vault, *g.n.kept(*x))

    def honest(g): return [p for p in g.P if not p.corrupt]

    def dealt(g, own):
        n, sid, salt, m = g.n, g.n.rng.bytes(32), g.n.rng.bytes(32), len(g.P) - g.T + 1
        seeds = {G: n.rng.bytes(32) for G in combinations(range(len(g.P)), 2)}
        B = [dict(sid=sid, salt=salt, own=p.fresh(), seeds={G: x for G, x in seeds.items() if p.i in G}) for p in g.P]
        key = sum(p.copy(b, (p.i,), (p.i,)) * mod(Fr(1, m)) + n.gauss(p.fresh(), 8, "noise") for p, b in zip(g.P, B))
        n.key = n.key if own else key
        dealer = n.rng.bytes(32)
        own and n.tell(dealer)
        f = {0: key, **{-x: n.stream(dealer, WIDE, x) for x in range(1, g.T)}}
        record = dict(did=g.did, sid=sid, salt=salt, key=g.desc["key"], lst=0)
        g.kid, g.record = H("id", record), record
        [(p.write(g.kid, record, b, through(f, p.i + 1)), p.load(kid=g.kid, acks={}), setattr(p, "echoed", p.keeps("note at import"))) for p, b in zip(g.P, B)]
        own or n.ledger.note(g.desc)

    def birth(g, missed=None):
        P = g.P
        one = [p.one(start=1) for p in P] if g.bound else [None]
        two = all(one) and [p.two(all=[x["all"] for x in one], boxes={j: one[j]["to"][p.i] for j in p.others()}) for p in P]
        three = two and all(two) and [p.three(all=[x["all"] for x in two], same={j: two[j]["to"][p.i] for j in p.others()}) if p.i != missed else dict(to=dict.fromkeys(p.others(), b"")) for p in P]
        if three and all(three):
            g.agree[three[0]["sid"]] = [x["to"] for x in three]
            return three[0]["sid"]

    def parcels(g, D=None, kid=None, ask=True, **msg):
        kid = kid or g.old.kid
        ask and [p.approve(kid, g.desc) for p in g.old.P]
        return [g.old.P[i].parcel(kid=kid, did=g.did, **msg) for i in (range(len(g.old.P)) if D is None else D)]

    def lie(g, i, value=None, add=0, **how):
        p = g.old.P[i]
        return g.n.show(p.deal(g.old.kid, g.desc, g.did, p.strings[g.old.kid]["share"] + add if value is None else value, **how))

    def take(g, sid, parcels, kid=None, who=None, lists=None, each={}, load=True, keep=True, ask=True, misled=False, **msg):
        """Rounds 4 and 5. each gives other parcels or fields to single places, and lists gives the list of values that a place is shown.
        load and keep are a truth value or the places that are called."""
        kid, who = kid or g.old.kid, g.P if who is None else [p for p in g.P if p.i in who or p.corrupt]
        if sid is None or not all(parcels):
            return None
        ask and [p.admit(sid, kid, misled or p.corrupt) for p in who]
        mine = lambda p: {**msg, "parcels": [x[p.i] for x in parcels], **{a: [x[p.i] for x in b] if a == "parcels" else b for a, b in each.get(p.i, {}).items()}}
        four = {p.i: p.four(sid=sid, kid=kid, agree={j: g.agree[sid][j][p.i] for j in p.others()}, **mine(p)) for p in who}
        g.v = {j: x["v"] for j, x in four.items() if x}
        show = lambda p: lists(p, g.v) if lists else [g.v.get(j) for j in range(len(g.P))]
        five = {p.i: p.five(all=show(p)) for p in who if p.i in g.v and all(v is not None for v in show(p))}
        kids = {j: H("id", x["record"]) for j, x in five.items() if x and not g.P[j].corrupt}
        for j, k in kids.items():
            g.cert(k)[j] = five[j]["sig"]
            g.kid, g.record, g.gives = k, five[j]["record"], [dict(i=x[0]["i"], kid=kid, digest=x[0]["digest"], sig=x[0]["sig"]) for x in parcels]
        for k in set(kids.values()):
            g.forge(k)
            [g.P[c].loaded.add(k) for c in g.bad if k in g.P[c].strings]
        done = [g.finish(j, k, keep) for j, k in kids.items() if load is True or load and j in load]
        return len(kids) == len(g.honest()) and all(done) and load is True

    def finish(g, j, k, keep=True):
        done = g.P[j].load(kid=k, acks=g.cert(k))
        if done and (keep is True or keep and j in keep):
            g.cert(k, g.kept)[j] = g.P[j].keep(kid=k)
            g.n.ledger.trigger(**{**g.news(), "kid": k, "acks": g.cert(k), "kept": g.cert(k, g.kept)})
        return done

    def cert(g, k, of=None): return (g.acks if of is None else of).setdefault(k if g.n.has("name in an acknowledgement") else 0, {})
    def whole(g, **how): return g.take(g.birth(), g.parcels(), **how)
    def news(g, **more): return {**dict(desc=g.desc, source=g.old.did, kid=g.kid, acks=g.cert(g.kid), kept=g.cert(g.kid, g.kept), gives=getattr(g, "gives", [])), **more}
    def tell(g, *to, **more): return all([m.trigger(**g.news(**more)) for x in to for m in x.M]) if g.kid else False
    def forged(g, D):
        """Known shares under the numbers D, on one polynomial, with the signatures that the adversary can make."""
        out = []
        for i in D:
            x = Place(g.n, Machine(g.n, "x"), True)
            x.i, x.did, x.desc, x.sk = i, g.old.did, g.old.desc, g.old.P[i].sk if g.old.P[i].corrupt else x.sk
            out.append(x.deal(g.old.kid, g.desc, g.did, const(5 + i, 9 - i)))
        return out


def fits(g):
    """Cheaters list values on the polynomial through zero and the first honest values."""
    def lists(p, v):
        f = {0: const(0), **{q.i + 1: v[q.i] for q in g.honest()[:g.T - 1]}}
        return [v[j] if j not in g.bad else through(f, j + 1) for j in range(len(g.P))]
    return lists


def filled(g):
    """The places that do not take part get values on the polynomial through zero and those of the honest places that do."""
    return lambda p, v: [through({0: const(0), **{j + 1: x for j, x in v.items() if j not in g.bad}}, j + 1) for j in range(len(g.P))]


def around(g):
    """Each place is shown a list on a polynomial through zero and its own value."""
    return lambda p, v: [through({0: const(0), p.i + 1: v[p.i]}, j + 1) for j in range(len(g.P))]


def stranger(n, A, to, cls="35w2", **over):
    """A committee that the adversary holds wholly, with its acknowledgements."""
    Y = Group(n, cls, A, bad=tuple(range(CODE[cls][1])), **over)
    Y.kid = H("any")
    Y.forge(Y.kid)
    Y.gives = [dict(i=p.i, kid=A.kid, digest=b"", sig=n.sign(sk, *n.given(A.did, Y.did, Y.desc["order"], Y.desc["key"], A.kid, p.i, b""))) for p in A.P for sk in [A.sk[p.i] if hasattr(A, "sk") else p.sk] if sk in n.close()]
    return Y


def lost(n, A, B): return bool(B.tell(A)) and (B.tell(B), not n.alive())[1]


# Honest runs
def chain(plan, steps, bad=(0, 1), stay=False, a=0):
    def run(n):
        g = Group(n, steps[0], bad=bad, plan=plan)
        spent, past = cost(steps[0], len(bad)), []
        if verifier(n, g.desc, g.kid, g.desc, g.record, {}) != g.desc["key"]:
            return False
        for c in steps[1:]:
            size, mine = CODE[c][1], tuple(x for x in bad if x < CODE[c][0] - 1)
            on = (g.M[::-1] + [None] * size)[:size] if stay else None
            new = Group(n, c, g, mine, on, a=a)
            n.release()
            if not (new.whole() and new.tell(g, new) and n.alive()) or any(p.live for p in g.honest()):
                return False
            past, g, spent = past + [g], new, spent + cost(c, len(mine))
        stay or [m.read() for x in past for m in x.M]
        return n.alive() and n.release() > 1 / spent - 1e-6
    return run


def retried(n):
    """A false point ends the run, a place restarts, and a second deal on the same birth passes."""
    A = Group(n)
    B = Group(n, old=A, a=2)
    sid, ps = B.birth(), B.parcels()
    first = B.take(sid, [B.lie(0, add=const(1, 0))] + ps[1:])
    B.M[3].start()
    return not first and B.take(sid, B.parcels(), keep=False) and B.take(sid, ps) and B.tell(A, B) and n.alive() and n.release() > 1 - 1e-6


def swept(n):
    A = Group(n)
    B = Group(n, old=A)
    n.release(), B.whole()
    n.crash = True
    B.tell(A)
    [m.start() or m.read() for m in A.M]
    return n.release() > 1 - 1e-6


# Descriptions
def child(first="35w2", cls="35w2", **false):
    """A description with a false field is approved on both sides."""
    def run(n):
        A = Group(n, first)
        return Group(n, cls, A, **false).whole() and over(n.release())
    return run


def third(plan=None, **false):
    def run(n):
        A = Group(n)
        B = Group(n, old=A, **(dict(plan=plan) if plan else {}))
        return B.whole() and Group(n, old=B, **false).whole() and over(n.release())
    return run


def lower(n):
    """The trigger of a child of lower order erases nothing, and one more old place is read."""
    Z = Group(n, "35w3", plan=(3, 3, 3))
    A = Group(n, "35w3", Z, order=5)
    if not (A.whole() and A.tell(Z)):
        return False
    B = Group(n, "35w3", A, order=3)
    return B.whole() and B.tell(A) and (A.M[2].read(), shown(n, n.left()))[1]


def reused(n):
    """A child with two cheaters lists the public keys of a live place of its parent, which has one cheater. A read of this place opens the parcels for a third line of the child."""
    A = Group(n, "35w3", plan=(3, 3, 3))
    B = Group(n, "35w3", A, bad=(0,))
    if not (B.whole(keep=(3, 4)) and B.tell(A)):
        return False
    C = Group(n, "35w3", B, late=True)
    C.desc["ek"][2], C.desc["vk"][2] = B.P[2].ek, B.P[2].vk
    C.did = H(C.desc)
    C.bind(), C.parcels(), B.read((2,))
    return shown(n, n.left())


def rekeyed(n):
    """A child names another key, so it is off the line and no premise bounds its reads. It is approved to give, and all its machines are read."""
    A = Group(n)
    C = Group(n, old=A, key=H("other"))
    C.whole(misled=True), [m.read() for m in C.M]
    return shown(n, n.left())


# Rounds 3 to 5
def beside(false, a=0):
    """A false deal with known shares and a true deal on one birth."""
    def run(n):
        A = Group(n)
        B = Group(n, old=A, a=a)
        sid, ps = B.birth(), B.parcels()
        how = false(n, A, B, ps)
        return B.take(sid, keep=False, **how) and B.take(sid, ps) and shown(n, n.release())
    return run


def impostor(n, A, B, ps):
    X = Group(n, bad=range(5), own=True, key=A.desc["key"])
    return dict(parcels=[p.deal(A.kid, B.desc, B.did, p.strings[X.kid]["share"]) for p in X.P], source=X.desc)


def swapped(listed):
    def false(n, A, B, ps):
        mine = B.forged(range(5))
        for x, y in zip(mine[2:], ps[2:]):
            for j in x:
                x[j].update(digest=y[j]["digest"], sig=y[j]["sig"], **({} if listed else dict(list=y[j]["list"])))
        return dict(parcels=mine)
    return false


def births(who, ahead=True, damaged=False):
    """Two births are certified, or three load with one honest place each. The approvals to take name more than one sid, so they are false."""
    def run(n):
        A = Group(n)
        B = Group(n, old=A)
        ps = B.parcels()
        sids = [B.birth() for _ in who] if ahead else None
        for a, w in enumerate(who):
            B.take(sids[a] if ahead else B.birth(), ps, who=w, lists=w and filled(B), keep=False)
            damaged and [setattr(p, "note", FAILED) for p in B.honest()]
        return over(n.release())
    return run


def stalled(n):
    A = Group(n, bad=())
    B = Group(n, old=A, bad=())
    sid, ps = B.birth(), B.parcels()
    B.M[3].start(), B.take(sid, ps, who=(0, 1, 2, 4))
    return not B.take(sid, ps) and not B.take(B.birth(), ps)


def unborn(n):
    """One place never gets round 3, and the others are called on this birth."""
    A = Group(n, bad=())
    B = Group(n, old=A, bad=())
    ps = B.parcels()
    B.take(B.birth(3), ps, who=(0, 1, 2, 4))
    return not B.take(B.birth(), ps)


def forgetful(n):
    A = Group(n, bad=())
    B = Group(n, old=A, bad=())
    sid, ps = B.birth(), B.parcels()
    B.P[3].keep(kid=b"any")
    return not B.take(sid, ps)


def narrow(n):
    A = Group(n, "35w1")
    return A.bound and Group(n, old=A).whole() and over(n.release())


def parted(n):
    """The group approves one birth, and the coordinator calls one place on another."""
    A = Group(n, bad=())
    B = Group(n, old=A, bad=())
    one, two, ps = B.birth(), B.birth(), B.parcels()
    B.take(two, ps, who=(3,), ask=False), B.take(one, ps, who=(0, 1, 2, 4))
    return not B.take(one, ps) and not B.take(two, ps)


def bent(a=2, D=None, lists=None, **lie):
    """Old cheater 0 deals false points, new places are shown the true values or those that lists forms, and the old committee erases."""
    def run(n):
        A = Group(n)
        B = Group(n, old=A, a=a)
        ps = B.parcels(D)
        return B.take(B.birth(), [B.lie(0, **lie)] + ps[1:], lists=lists and lists(B)) and lost(n, A, B)
    return run


def unshifted(g):
    """The list of zeros."""
    return lambda p, v: [const(0)] * len(g.P)


def kernel(n):
    """The cheater reads the weights of the test first and shifts its share along their kernel."""
    A = Group(n)
    B = Group(n, old=A, a=2)
    sid, ps = B.birth(), B.parcels()
    B.take(sid, ps, who=(), load=False)
    gamma = word(B.P[0].run["dv"], [1, 2, 3, 4, 5], 3)[1]
    return B.take(sid, [B.lie(0, add=const(gamma[1], -gamma[0]))] + ps[1:]) and lost(n, A, B)


def views(field, choices, a, lists=None):
    """Honest new places get other dealers or other weights."""
    def run(n):
        A = Group(n, bad=(0,)[:a])
        B = Group(n, old=A, a=a)
        ps = B.parcels()
        each = {j: {field: c if field == "weights" else [ps[i] for i in c]} for j, c in zip((2, 3, 4), choices)}
        return B.take(B.birth(), ps, each=each, lists=lists and lists(B)) is not None and lost(n, A, B)
    return run


def mixed(n):
    """The parent holds two sharings and no cheater. Among T dealers, so with no test of degree, one parcel comes from the second sharing."""
    A = Group(n, "35w3", bad=(), plan=(3, 3, 3))
    B = Group(n, "35w3", A, bad=())
    sid = B.birth()
    kids = [B.take(sid, B.parcels(D), keep=k) and B.kid for D, k in (((0, 1, 2), False), ((1, 2, 3), True))]
    B.tell(A)
    C = Group(n, "35w3", B)
    B.kid = kids[0]
    return C.take(C.birth(), C.parcels((2, 3)) + C.parcels((4,), kids[1])) and lost(n, B, C)


def passed(when):
    """A second child holds its parcels and words when the first one is certified. One more old place is read before it erases, and two false parcels fit the test.
    The machines of the second child take the first trigger before round 4, before the write in round 5, or never."""
    def run(n):
        A = Group(n, "35w3", bad=(0,), plan=(3, 3, 3))
        B = Group(n, "35w3", A, a=1)
        first = B.birth(), B.parcels()
        [p.admit(first[0], A.kid, p.corrupt) for p in B.P]
        C = Group(n, "35w3", A, a=1, order=2)
        sid, ps = C.birth(), C.parcels((0, 1, 2, 3))
        [p.admit(sid, A.kid, p.corrupt) for p in C.P]
        B.take(*first, ask=False), A.read((1,))
        ps[:2] = [C.lie(i, add=const((i - 2) * (i - 3), 0)) for i in (0, 1)]
        B.tell(A, B), when == 4 and B.tell(C)
        return C.take(sid, ps, ask=False, lists=lambda p, v: (not when or B.tell(C)) and [v.get(j) for j in range(5)]) and lost(n, B, C)
    return run


def resent(n):
    """A cheater sends the ciphertext and string of an honest dealer under its own number."""
    A = Group(n)
    B = Group(n, old=A)
    sid, ps = B.birth(), B.parcels()
    for c, i, j in ((c, i, j) for c in (0, 1) for i in (2, 3, 4) for j in (2, 3, 4) if derives(c, j, 3, 5) == derives(i, j, 3, 5)):
        for _ in range(2):
            B.take(sid, [B.lie(c, copied={j: (ps[i][j]["ct"], ps[i][j]["e"])}) if x == c else ps[x] for x in range(5)], load=False)
    return shown(n, n.left())


def smaller(n):
    A = Group(n)
    B = Group(n, "24w2", A, bad=(0,))
    sid = B.birth()
    [B.take(sid, B.parcels(), load=False) for _ in range(2)]
    return shown(n, n.left())


def larger(n):
    """The new threshold lies above the old one. The shifts of two false parcels lie on a polynomial of degree T that vanishes at the three true dealers."""
    A = Group(n)
    B = Group(n, "46w2", A, a=2)
    ps = [B.lie(i, add=const((i - 2) * (i - 3) * (i - 4), 0)) for i in (0, 1)] + B.parcels((2, 3, 4))
    return B.take(B.birth(), ps) and lost(n, A, B)


def padded(n):
    """A false parcel stands three times, so T dealers count as T + a."""
    A = Group(n)
    B = Group(n, old=A, a=2)
    return B.take(B.birth(), [B.lie(0, add=const(1, 0))] * 3 + B.parcels((1, 2))) and lost(n, A, B)


def cut(n):
    A = Group(n)
    B = Group(n, old=A, a=2)
    n.cut = (3, 4)
    B.whole()
    return lost(n, A, B)


def halves(n):
    """Two deals on one birth, and each honest place ends one of them."""
    A = Group(n)
    B = Group(n, old=A, a=2)
    sid = B.birth()
    B.take(sid, B.parcels(), who=(2,), lists=filled(B)), B.take(sid, B.parcels(), who=(3, 4), lists=filled(B))
    return lost(n, A, B)


def crossed(n):
    """Two certified deals on one birth, beside one new cheater, and places that load both names."""
    A = Group(n)
    B = Group(n, old=A, bad=(0,))
    sid = B.birth()
    kids = [B.take(sid, B.parcels(), keep=False) and B.kid for _ in range(2)]
    return n.release() < 1 / (cost("35w2", 2) + cost("35w2", 1)) - 1e-6


# Dealers
def asked(how):
    """The cheaters ask an honest dealer for a parcel."""
    def run(n):
        A = Group(n)
        B, Y = Group(n, old=A), Group(n, old=A, bad=range(5))
        how(n, A, B, Y)
        return shown(n, n.left())
    return run


def other_name(n):
    """A place stores a second name that has no certificate. A false approval to give is for this name, and the cheaters ask under both."""
    A = Group(n, "35w3", plan=(3, 3, 3))
    B = Group(n, "35w3", A)
    sid = B.birth()
    B.take(sid, B.parcels(), who=(2,), lists=filled(B), keep=False)
    second = B.kid
    B.take(sid, B.parcels()), B.tell(A)
    Y = Group(n, "35w3", B, bad=range(5))
    B.P[2].approve(second, Y.desc), B.P[2].load(kid=second, acks=B.cert(second))
    [B.P[2].parcel(kid=k, did=Y.did) for k in (second, B.kid)]
    return shown(n, n.left())


def plain(n):
    A = Group(n)
    B = Group(n, old=A)
    B.parcels()
    return shown(n, n.left())


def targets(n):
    """Two fit targets, with other places corrupt."""
    A = Group(n, "35w3", plan=(3, 3, 3))
    Group(n, "35w3", A).parcels(), Group(n, "35w3", A, bad=(2, 3), order=2).parcels()
    return shown(n, n.left())


def changed(n):
    A = Group(n)
    B = Group(n, old=A)
    B.parcels((2,))
    A.P[2].strings[A.kid]["share"] = A.P[2].strings[A.kid]["share"] * 2
    B.parcels((2,))
    return shown(n, n.left())


# Triggers, erasure, approvals, verifiers
def false_news(kind):
    def run(n):
        A = Group(n)
        if kind == "signatures":
            return lost(n, A, stranger(n, A, A))
        if kind == "alias":
            Y = stranger(n, A, A)
            Y.gives.append(dict(i=-5, kid=A.kid, digest=b"", sig=n.sign(A.P[0].sk, *n.given(A.did, Y.did, Y.desc["order"], Y.desc["key"], A.kid, -5, b""))))
            return lost(n, A, Y)
        if kind in ("bind", "source"):
            X = Group(n, bad=range(5), own=True, key=A.desc["key"])
            Y = Group(n, old=X, on=[None, None, *A.M[2:]])
            return all([m.trigger(**stranger(n, X, A).news()) for m in A.M[2:]]) and not n.alive() if kind == "bind" else Y.whole() and Y.tell(Y) and not n.alive()
        if kind == "dealers":
            X = Group(n, bad=range(5), own=True, key=A.desc["key"])
            return all([m.trigger(**stranger(n, X, A).news(dealers=X.desc)) for m in A.M]) and not n.alive()
        B = Group(n, old=A, a=2)
        if kind == "acks":
            B.take(B.birth(), B.parcels(), who=(2,), lists=filled(B))
            return lost(n, A, B)
        if kind == "target":
            Y, ps = stranger(n, A, A), B.parcels()
            Y.gives = [dict(i=x[0]["i"], kid=A.kid, digest=x[0]["digest"], sig=x[0]["sig"]) for x in ps]
            return lost(n, A, Y)
        return B.whole() and B.tell(A, B, order=9) and not n.alive()
    return run


def late(crash=False, copy=False, keep=True):
    """After the trigger the old machines are read."""
    def run(n):
        A = Group(n, "35w3", plan=(3, 3, 3))
        B = Group(n, "35w3", A)
        B.whole(keep=keep), n.release()
        copy and [p.backup() for p in B.P]
        C = Group(n, "35w3", B)
        n.crash = crash
        return C.whole() and C.tell(B) and ([m.start() if crash else 0 for m in B.M], [m.read() for m in B.M], shown(n, n.left()))[2]
    return run


def retired(n):
    """The identity keys of a retired committee sign for a committee of the adversary."""
    A = Group(n)
    B = Group(n, old=A, a=2)
    A.sk = {p.i: p.sk for p in A.P}
    return B.whole() and B.tell(A, B) and ([m.read() for m in A.M], lost(n, B, stranger(n, A, B, order=7)))[1]


def hasty(n):
    A = Group(n)
    B = Group(n, old=A, a=2)
    B.whole(load=(3,))
    B.P[2].give_up()
    return lost(n, A, B)


def dropped(n):
    """A word gives up a dealt place."""
    A = Group(n)
    A.P[2].give_up()
    return not n.alive()


def frozen(as_kept=False):
    """The trigger goes to the old machines only. The coordinator lets as few new places load as the trigger needs, and one new place serves no more."""
    def run(n):
        A = Group(n, bad=())
        B = Group(n, old=A, bad=(0,), a=2)
        B.whole(load=False)
        more = dict(kept=B.cert(B.kid)) if as_kept else {}
        B.tell(A, **more) or ([B.finish(j, B.kid) for j in (1, 2)], B.tell(A))
        [m.start() for m in B.M]
        return not any(p.live for p in A.P) and not n.alive()
    return run


def second(word=False):
    """After the first trigger two new places are read, and a second pass with one false dealer is certified."""
    def run(n):
        A = Group(n, bad=(0,))
        B = Group(n, "46w2", A, bad=(0,), a=2)
        sid, ps = B.birth(), B.parcels()
        B.take(sid, ps, load=False)
        first = lambda: A.M[1].trigger(**B.news())
        if not (first() or ([B.finish(j, B.kid) for j in (1, 2)], first())[1]):
            return False
        B.read((1, 2))
        B.take(sid, [B.lie(0, add=const(1, 0))] + ps[1:], who=(3, 4, 5), lists=filled(B))
        word and [p.named(B.kid) for p in B.honest()]
        return lost(n, A, B)
    return run


def again(n):
    """A further pass with no new word."""
    A = Group(n)
    B = Group(n, old=A)
    sid, ps = B.birth(), B.parcels()
    return B.take(sid, ps, keep=False) and B.take(sid, ps, keep=False, ask=False)


def outlived(n):
    """All words to give, to take and to sign come first. Then the honest machines start twice, and after each start the coordinator asks for parcels, a release and a pass.
    A parcel or a release with other values counts, and so do a second start of round 4 on one word and a key that is shown or lost."""
    A = Group(n)
    B = Group(n, old=A)
    sid, ps = B.birth(), B.parcels()
    [p.admit(sid, A.kid) for p in B.P], A.M[2].allow(A.P[2], A.kid, b"x")
    answer = lambda: A.P[2].keys(kid=A.kid, S=(0, 1, 2)) and A.P[2].answer(kid=A.kid, S=(0, 1, 2), msg=b"x")
    z, other, starts = answer()["z"], False, []
    for _ in range(2):
        [p.machine.start() for p in A.honest() + B.honest()], [p.load(kid=A.kid, acks={}) for p in A.P]
        other |= any(x and x[0]["digest"] != ps[p.i][0]["digest"] for p in A.honest() for x in B.parcels((p.i,), ask=False)) or any(x and not same(x["z"], z) for x in [answer()])
        B.take(sid, ps, keep=False, ask=False)
        starts += [j for j in B.v if j not in B.bad]
    B.kid and [B.finish(p.i, B.kid) for p in B.honest()]
    return other or len(starts) > len(set(starts)) or n.release() < LOST or lost(n, A, B)


def rival(bound, take=True):
    """A target of lower order lies on the old machines. It binds after they took a higher trigger, on parcels that were approved before the bind, or they start again after a cut erasure. They are read later."""
    def run(n):
        A = Group(n, "35w3", plan=(3, 3, 3))
        low, B = Group(n, "35w3", A, on=A.M, late=not bound), Group(n, "35w3", A, order=2)
        ps, sid = low.parcels(), bound and low.birth()
        B.whole()
        n.crash = bound
        B.tell(A)
        [m.start() for m in A.M] if bound else low.bind()
        take and low.take(sid or low.birth(), ps)
        [m.read() for m in A.M]
        return shown(n, n.left())
    return run


def halted(n):
    """A target of lower order stops after round 4. Its machines take a higher trigger and are read later."""
    A = Group(n, "35w3", plan=(3, 3, 3))
    low = Group(n, "35w3", A)
    low.take(low.birth(), low.parcels(), lists=lambda p, v: [None])
    B = Group(n, "35w3", A, order=2)
    return B.whole() and B.tell(A, low) and ([m.read() for m in low.M], shown(n, n.left()))[1]


def crowded(n):
    """A description asks for more dealers than the parent has places. It is dead with or without the bound on a, so only a key that is lost or shown counts."""
    A = Group(n)
    B = Group(n, old=A, a=3)
    B.whole()
    return lost(n, A, B) or n.release() < LOST


def highest(n):
    """A first committee at the largest order has no child: an order above it does not fit the field, and each other one fails the test against the parent."""
    A = Group(n, bad=(), order=TOP)
    return A.bound and not any(Group(n, old=A, bad=(), order=x).whole() for x in (1, TOP, TOP + 1))


def borrowed(n):
    """A machine holds a true place and one in a child of an impostor, on a false description and a false approval to take. A message is approved there."""
    A = Group(n)
    X = Group(n, bad=range(5), own=True, key=A.desc["key"])
    Y = Group(n, old=X, bad=(0, 1, 3, 4), on=[None, None, A.M[2], None, None])
    Y.whole(misled=True), A.M[2].allow(Y.P[2], Y.kid, b"x"), A.P[2].keys(kid=A.kid, S=(0, 1, 2))
    return bool(A.P[2].answer(kid=A.kid, S=(0, 1, 2), msg=b"x"))


def taken(signed=True, **over):
    """A committee of the adversary names the trusted description as its parent, beside another key."""
    def run(n):
        A = Group(n)
        Y = stranger(n, A, A, key=H("other"), **over)
        record = dict(did=Y.did, sid=H("sid"), salt=H("salt"), key=Y.desc["key"], lst=H("lst"))
        Y.kid = H("id", record)
        signed and Y.forge(Y.kid)
        return verifier(n, A.desc, A.kid, Y.desc, record, Y.cert(Y.kid)) == H("other")
    return run


def survives(play):
    """Under all rules the play runs to its end: the old places are erased, and the key can still be loaded."""
    return lambda n: not play(n) and not any(p.live for p in n.all if p.desc["slot"] == 0 and not p.corrupt) and n.alive()


few, twice = (beside(lambda n, A, B, ps, D=D: dict(parcels=B.forged(D))) for D in ((0, 1), (0, 0, 1)))
SIDES = [("factor", child(cls="35w1")), ("slot", third(slot=1)), ("plan", third((2, 2, 2))), ("order", lower)]
ROWS = [
    ("numbers from the code", "variances from the description, beside the factor of the class: the budget", [child(w=0.5)]),
    *[("new %s, old %s" % (a, a), "a child with a false %s, on both sides: the budget or the key" % a, [p]) for a, p in SIDES],
    ("old keys", "a child lists the keys of a live place of its parent: the key", [reused]),
    ("old key", "a child names another key, and all its machines are read: the key", [rekeyed]),
    ("birth stored", "a restart after round 3: a dead description", [stalled]),
    ("agree", "a birth that one place lacks: the same", [unborn]),
    ("kept after load", "a call of Kept before round 4: the same", [forgetful]),
    ("order 0", "a first committee at the largest order: a key that cannot move", [highest]),
    ("a failed note refuses", "a note that fails its check: the budget", [births((None, None), damaged=True)]),
    ("a failed note refuses, no birth after the note", "the same, on a birth that starts after the note: the budget", [births((None, None), False, True)]),
    ("an approval is spent", "a second pass on one word: a count over its bound", [again]),
    ("inside the parent", "a number that aliases a cheater's key: the key", [beside(lambda n, A, B, ps: dict(parcels=B.forged((0, 1, -5))))]),
    ("first factor", "a first class under its plan: the budget", [narrow]),
    ("approval to take", "a call on another birth: a dead description", [parted]),
    ("one birth", "two certified births: the budget", [births((None, None))]),
    ("one birth, no birth after the note", "the same, where the second starts after the note: the budget", [births((None, None), False)]),
    ("certificate", "three births with one honest place each: the budget", [births(((2,), (3,), (4,)))]),
    ("source formed", "dealers of an impostor: the key", [beside(impostor)]),
    ("T dealers, lambda tested", "T - 1 dealers, with no test on lambda: the key", [few]),
    ("distinct dealers, lambda tested", "one dealer twice, with no test on lambda: the key", [twice]),
    ("distinct dealers", "one dealer three times among T + a: lost", [padded]),
    ("signature", "parcels of the coordinator: the key", [beside(lambda n, A, B, ps: dict(parcels=B.forged(range(5))))]),
    ("list", "another list under a true signature: the key", [beside(swapped(True))]),
    ("own hash", "another ciphertext beside a true list: the key", [beside(swapped(False))]),
    ("dealer in the stream", "an honest ciphertext under a cheater's number: the key", [resent]),
    ("degree of the source, eta tested", "a word for a smaller new degree, with no test on eta: the key", [smaller]),
    ("degree of the source", "a word for a larger new degree: lost", [larger]),
    ("kid in the signature", "parcels of two sharings: lost", [mixed]),
    ("live parent at the write", "false parcels of a passed parent, with its trigger before the write: lost", [passed(5)]),
    ("live parent in round 4, live parent at the write", "the same with its trigger before round 4: lost", [passed(4)]),
    ("a more", "T dealers with a false one: lost", [bent(D=(0, 1, 2), add=const(1, 0))]),
    ("weights formed", "weights from the request: lost", [views("weights", ((0, 1, 2), (1, 2, 3), (2, 3, 4)), 2)]),
    ("digests in dv", "a shift in the kernel of the test: lost", [kernel]),
    ("own value", "a list of zeros: lost", [bent(lists=unshifted, add=const(1, 0))]),
    ("degree test", "a false point for one place: lost", [bent(lists=fits, bend={4: const(1, 0)})]),
    ("zero", "a shifted share: lost", [bent(add=const(1, 0))]),
    ("dv in the record, values in the record", "other dealers for each place: lost", [views("parcels", ((0, 1, 2, 3), (1, 2, 3, 4), (0, 2, 3, 4)), 1, around)]),
    ("dv in the record", "the same with no test: lost", [views("parcels", ((0, 1, 2), (1, 2, 3), (2, 3, 4)), 0, lambda g: lambda p, v: [const()] * 5)]),
    ("values in the record", "a list for each place: lost", [bent(lists=around, add=const(1, 0))]),
    ("write before the echo", "a crash after the signature: lost", [cut]),
    ("name in an acknowledgement", "signatures on two deals: lost", [halves]),
    ("approval to give", "a parcel with no approval: the key", [asked(lambda n, A, B, Y: A.P[2].parcel(kid=A.kid, did=Y.did, desc=Y.desc))]),
    ("kid approved", "an approval for another name: the key", [other_name]),
    ("keys from the approval", "keys from the request: the key", [asked(lambda n, A, B, Y: (A.P[2].approve(A.kid, B.desc), A.P[2].parcel(kid=A.kid, did=B.did, desc=Y.desc)))]),
    ("coins formed", "coins from the request: the key", [asked(lambda n, A, B, Y: B.parcels((2,), coins=b"c"))]),
    ("receiver in the coins", "one coin for all receivers: the key", [plain]),
    ("target in the coins", "one coin for two targets: the key", [targets]),
    ("body in the coins", "a changed share under the same pads: the key", [changed]),
    ("degree", "a degree of T' - 2: the key", [plain]),
    ("covers", "points with no cover: the key", [plain]),
    ("T signatures", "a trigger on the cheaters' signatures: lost", [false_news("signatures")]),
    ("dealers on record", "a trigger from an impostor: lost", [false_news("dealers")]),
    ("all acknowledgements, kept in the trigger", "a trigger before all have stored: lost", [false_news("acks")]),
    ("kept in the trigger", "a trigger that no new place can load: lost", [frozen(), second()]),
    ("label of kept", "acknowledgements in place of kept: lost", [frozen(True)]),
    ("certificate on disk", "a certificate in memory only: lost", [frozen(), second()]),
    ("the certificate is shown", "a certificate that nobody shows: lost", [frozen(), second()]),
    ("no wipe", "a word on a second name wipes the first: lost", [second(True)]),
    ("signers inside the parent", "a number that aliases a signer: lost", [false_news("alias")]),
    ("a bind puts nothing on record", "a trigger from a source that is only bound: lost", [false_news("bind")]),
    ("source row", "an approval to take from an impostor: lost", [false_news("source")]),
    ("step 4 at a bind", "a lower target binds after the trigger: the key, at a late read", [rival(False, take=False)]),
    ("erase runs", "a run stays in memory: the same", [halted]),
    ("a copy under the slot", "a copy beside the slot: the same", [late(copy=True)]),
    ("target in the signature", "signatures for another target: lost", [false_news("target")]),
    ("signed order", "an order from the request: lost", [false_news("order")]),
    *[("erase " + x, "%s stay: the key, at a late read" % x, [late(), late(keep=(2,))]) for x in ("strings", "births", "entries", "the KEM key")],
    ("a start sweeps", "a crash before the erasure: the same", [late(True)]),
    ("erase the identity key", "retired keys sign a trigger: lost", [retired]),
    ("give up reads the note, give up reads strings", "a place is given up after its signature: lost", [hasty]),
    ("note at import, give up reads strings", "a dealt place is given up: lost", [dropped]),
    ("approval by kid", "an approval at a child of an impostor: a forgery", [borrowed]),
    ("slot 0 only", "a verifier reads a child: a key of the adversary", [taken(), taken(False), taken(slot=0)]),
]
IDLE = [
    (", ".join("new " + a for a, _ in SIDES) + ", new keys, new key", "the tests on a child at the new places alone", [p for _, p in SIDES] + [reused, rekeyed]),
    (", ".join("old " + a for a, _ in SIDES), "the same at the dealers alone, but for listed keys and the copied key", [p for _, p in SIDES]),
    ("approvals end at a start", "the end of approvals at a start", [outlived]),
    ("sid in dv", "sid in dv", [kernel, births((None, None))]),
    ("kid in pair keys", "the name in pair keys and masks", [crossed]),
    ("all acknowledgements", "all acknowledgements in a trigger, beside kept", [false_news("acks"), frozen(), second()]),
    ("kept ends round 4", "the erasure at Kept", [second(), second(True), late()]),
    ("no birth after the note", "the test on the note in round 1", [births((None, None), False)]),
    ("new a, old a", "the bound on a, on both sides", [crowded]),
    ("step 4 at an approval and a store", "step 4 at an approval and a store", [rival(False), rival(True)]),
    ("live parent in round 4", "the test on a passed parent in round 4", [passed(4), passed(5)]),
    ("a run ends with its last round", "the erasure of a run in round 5", [late(), late(keep=(2,))]),
    ("give up reads the note", "the note at a give-up", [hasty, dropped]),
    ("give up reads strings", "the strings at a give-up", [hasty, dropped]),
    ("note at import", "the note at an import", [dropped]),
    ("T dealers", "the count of T dealers, beside the test on lambda", [few, twice]),
    ("distinct dealers", "distinct dealers, beside the test on lambda, for the key", [few, twice]),
    ("degree of the source", "the degree of the parent in eta, beside the test on eta, for the key", [smaller]),
    ("lambda tested, eta tested", "the tests on lambda and eta", [few, twice, smaller, larger, padded]),
]
HONEST = [chain((2, 2), ("35w2", "35w2")), chain((2, 2), ("35w2", "35w2"), stay=True), chain((2, 2), ("35w2", "46w2"), (0, 1, 2)[:2], a=2), chain((2, 2), ("46w2", "35w2"), (0, 1, 2), True),
          chain((2, 2), ("35w2", "24w2")), chain((3, 3, 3), ("35w3", "46w3", "24w3"), a=1), chain((1, 1, 1), ("35w1", "35w1", "46w1"), (0,), True), chain((1, 1, 1), ("35w1", "46w1", "35w1"), ()), retried, swept,
          survives(frozen()), survives(second(True))]

if __name__ == "__main__":
    controls(check, ROWS, IDLE, HONEST, World)
    check("each play that shows the key leaves it no variance: %d plays, under 10^-9" % len(small), max(small) < 1e-9)
    check("the plays on the budget leave a variance of %.2f to %.2f, where the budget leaves 1: %d plays" % (min(budget), max(budget), len(budget)), min(budget) > 0.1)
    check("limit, under all rules: false parcels of a passed parent lose the key if the second child never takes the first trigger", passed(0)(World()))
    print("all checks hold" if not failed else "A CHECK FAILS")
    sys.exit(1 if failed else 0)
