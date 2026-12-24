"""A dealt key of Serac (proofs/serac-keys.md, section 5): holders, a dealer and takers that take messages by Tables A and B, the plays of Table 3, and the limits of a deal.

Run:  python3 serac_deal_inputs.py   (about five minutes)

The parties are in _serac_deal_parties.py. The key is one linear form, and the rank of the view decides whether it shows. Set-ups and generated keys are given, and KEM, signatures and checks are ideal.
Lists have 3, 4 or 5 holders, and the last f cheat unless a play says that none does. A fault at an honest party is a write into its state, which the play names.
The network sees all messages and may hold or repeat them. The adversary signs only under keys in its view, and a leak or a read of an honest party puts what it shows there.
In a play on progress the dealer deals anew after each refusal, and its operator drops a deal that is stuck once all holders have their words.
In a play on the cap the network loses no string, since one lost string in each deal uses the cap up under all rules (a limit).
"""
import sys
from itertools import combinations

from _serac_deal_parties import *


class List:
    def __init__(c, n, hosts, f):
        c.n, c.h, c.f, c.N = n, hosts, f, len(hosts)
        lines = [h.draw() for h in hosts]
        c.ek, c.links, c.keys = [x[0] for x in lines], {j: x[1] for j, x in enumerate(lines)}, {j: x[2] for j, x in enumerate(lines)}
        c.terms, c.asks = (c.N, f, H("holders", c.ek)), []      # asks holds the asks that the network has seen
        c.good, c.last = [j for j, h in enumerate(hosts) if not h.corrupt], c.N - 1
        c.set_up()

    def set_up(c):
        """A new set-up on these lines, given."""
        c.su, seeds = c.n.rng.bytes(32), {U: c.n.rng.bytes(32) for U in combinations(range(c.N), c.f)}
        for j, h in enumerate(c.h):
            h.forms[c.su] = dict(terms=c.terms, j=j, ek=c.ek[j], seeds={U: k for U, k in seeds.items() if j not in U})
            c.n.show(h.forms[c.su] if h.corrupt else None)

    def cheater(c):
        assert c.h[c.last].corrupt
        return c.h[c.last]

    def give(c, D, swap=None, **o):
        links = dict(c.links) | o.get("other", {})
        if swap:
            links[swap[0]], links[swap[1]] = links[swap[1]], links[swap[0]]
        D.give(terms=c.terms, su=c.su, links=links)

    def expect(c, D, who=None): [c.h[j].expect(dealer=D.me, terms=c.terms, su=c.su) for j in (range(c.N) if who is None else who)]

    def start(c, D, words=True):
        if (kid := D.start(terms=c.terms)) and words:
            c.expect(D)
        return kid

    def string(c, D, j, key=None, first=0, at=None):
        """The dealer's message for the machine at j. The network tries each number."""
        h = at or c.h[j]
        hello = c.n.show(h.hello(dealer=D.vk, key=key or c.links[j]))
        for i in range(c.N):
            if m := c.n.show(D.send(number=(first + i) % c.N, **hello)):
                return m
        h.hands.pop(hello["e"])

    def take(c, j, m, at=None):
        h = at or c.h[j]
        if h.corrupt:      # a cheater reads its string
            c.n.show(h.hands)
            c.n.tell(*c.n.close())
        return c.n.show(h.take(**m))

    def again(c, D, j):
        """An ask with no string, on a marked link of the machine at j."""
        for number in range(c.N):
            if (m := c.n.show(D.ask(number=number))) and any(m["key"] in x["links"] for x in c.h[j].lines.values()):
                c.asks.append(m)
                return c.n.show(c.h[j].asked(**m))

    def relink(c, *who): c.links.update({j: c.h[j].relink(c.ek[j]) for j in who})

    def hand(c, D, who=None, tell=True):
        out = {j: c.take(j, m) if m else c.again(D, j) for j in (range(c.N) if who is None else who) for m in [c.string(D, j)]}
        [D.hear(**a) for a in out.values() if a and tell]
        return out

    def words(c, D, kid, hold=False):
        w = c.n.show(D.words(kid=kid)) or {}
        return w if hold else c.deliver(w)

    def deliver(c, w, who=None, **change): [h.erase(**m | change) for j, h in enumerate(c.h) if who is None or j in who for k, m in w.items() if any(k in x["links"] for x in h.lines.values())]
    def sweep(c, D): [c.words(D, k) for k in list(D.disk["deals"]) if D.gone(k)]
    def refuse(c, D, kid): D.hear(**c.cheater().say("refuse", c.links[c.last], D.vk, kid))

    def seen(c, D, kid):
        """The strings of this deal that the adversary has opened."""
        c.n.close()
        return [x for b in sorted(c.n.opened) for x in [c.n.boxes[b][1]] if name(D.me, x) == kid]

    def claim(c, D, kid, number, key=None):
        """The last cheater reports for a number. It forms the digest from the strings of this deal that it has read, and puts other bytes where it lacks the string."""
        if seen := c.seen(D, kid):
            dig = next((handed(kid, x) for x in seen if x["j"] == number), None) or handed(kid, dict(seen[0], j=number))
            D.hear(**c.cheater().say("report", key or c.links[c.last], D.vk, body(dict(seen[0], kid=kid, origin=D.me)), dig))

    def clear(c, D, kid, wipe=True): wipe and not D.disk["clearance"] and D.wipe(); return c.n.show(D.clear(kid=kid) or D.tested and D.clear(kid=kid))
    def taker(c, D, who="taker"): return Taker(c.n, who, c.terms, c.keys, c.su, D.me if D else RUN)

    def use(c, T, kid, pk, clearance):
        """The taker asks all holders, and gets what the network has. A cheater with no share signs the fields of another report."""
        nonce = T.ask()
        reports = [r for h in c.h for r in [c.n.show(h.report(kid=kid, nonce=nonce, asker=T.name))] if r]
        lack = [j for j in range(c.N) if reports and j not in c.good and j not in [r["number"] for r in reports]]
        reports += [dict(number=j, body=reports[0]["body"], sig=signed(c.n, c.keys[j], "key", j, nonce, T.name, reports[0]["body"])) for j in lack]
        return T.take(pk=pk, reports=reports, **(clearance or {}))

    def ready(c, D):
        kid = c.start(D)
        c.hand(D)
        return kid

    def served(c, D, kid=None):
        """A deal that ends, and a taker that takes its key."""
        kid, T = kid or c.ready(D), c.taker(D)
        c.use(T, kid, D.keys[kid][0], c.clear(D, kid) or D.again())
        return kid, T

    def run(c, D, between=lambda kid: None, drop=True):
        """The honest course, up to the cap. The operator drops each deal that is stuck, unless drop is False. It gives the taker if a key serves. On a dealer that has cleared before the call it asks no taker and gives None."""
        for _ in range(CAP + 2):
            c.sweep(D)
            if kid := D.live() or c.start(D):
                c.expect(D), between(kid), c.hand(D)
                T = c.served(D, kid)[1]
                if T.taken:
                    return T
                drop and D.live() and D.drop()

    def made(c):
        """A generated key, given."""
        key, kid = c.n.secret(1)[0], c.n.rng.bytes(32)
        seed, T = c.n.rng.bytes(32), c.taker(None)
        for j, h in enumerate(c.h):
            h.recs[kid] = dict(kid=kid, pk=H("pk", key), origin=RUN, terms=c.terms, su=c.su, j=j, s=key + total(c.n.one(seed, i) * (j + 1) ** i for i in range(1, c.f + 1)))
            h.kids[kid] = c.su
            c.n.show(h.recs[kid] if h.corrupt else None)
        c.use(T, kid, H("pk", key), None)
        return kid, key, T

    def signs(c, kid, key):
        """All holders prepare each batch, so each must hold its share and the set-up. Releases leave only after the check."""
        run = c.n.rng.bytes(32)
        out = [h.release(kid=kid, run=run) for h in c.h]
        return all(x is not None for x in out) and fits({j: h.recs[kid]["s"] for j, h in enumerate(c.h)}, key, c.f) and bool(c.n.show(out))

    def stands(c, kid, key):
        """The key signs, or only a cheater lacks its part, which it can drop at any time."""
        have = all(kid in c.h[j].recs and c.h[j].recs[kid]["su"] in c.h[j].forms for j in c.good)
        return c.signs(kid, key) or have and fits({j: c.h[j].recs[kid]["s"] for j in c.good}, key, c.f)


def fits(points, key, f):
    """The points, at j + 1, lie on one polynomial of degree f with the key at 0."""
    first = sorted(points)[:f]
    for j in sorted(points)[f:]:
        nodes, out = {0: key} | {i + 1: points[i] for i in first}, Lin(0)
        for a, v in nodes.items():
            w = 1
            for b in nodes:
                w = w * (1 if a == b else (j + 1 - b) * pow(a - b, -1, PRIME)) % PRIME
            out = out + v * w
        if out != points[j]:
            return False
    return True


def signed(n, vk, *m):
    """A signature of the adversary under vk. If its view lacks the secret key, it puts other bytes."""
    return n.sign(n.sks[vk], *m) if n.sks[vk] in n.close() else n.rng.bytes(32)


def born(n, N, f, bad=None): A = List(n, [Holder(n, "h%d" % j, j >= N - (f if bad is None else bad)) for j in range(N)], f); D = Dealer(n, "dealer"); A.give(D); return A, D
def stranger(A): Z = Dealer(A.n, "stranger", True); A.give(Z); return Z
def thief(A, Z, vk, kid): A.deliver({k: dict(by=vk, key=k, kid=kid, sig=signed(A.n, vk, *Z.word(vk, k, kid))) for k in A.links.values()})      # words under the key vk
def opened(D): return [dict(by=D.vk, key=k, open=x["open"], cert=x["cert"]) for k, x in D.links.items()]      # the public part of the open links
def inside(A, Z, links, kid): [A.deliver({x["key"]: dict(x, kid=kid, sig=signed(A.n, x["open"], *Z.word(x["by"], x["key"], kid)))}) for x in links]      # words under keys of open links
def lost(A, D, T):
    """A key was taken, and an honest holder lacks its share, its set-up or a true point, also after the dealer has handed what it still has."""
    A.expect(D), A.hand(D)
    return any(k in D.keys and not A.stands(k, D.keys[k][1]) for k in T.taken)
def shows(A, D, T): return any(k in D.keys and A.n.reads(D.keys[k][1]) for k in T.taken)
def ended(A, D, *more):
    """After the honest course the dealer has cleared, and no taker takes a key. more holds takers with older records."""
    A.run(D)
    return bool(D.disk["clearance"]) and not any(A.use(T, k, pk, D.again()) for k, (pk, _) in D.keys.items() for T in (A.taker(D), *more))
def spent(A, D, *between): return not A.run(D, *between) and D.disk["count"] == CAP and not D.disk["clearance"]      # the cap is used up
def slip(A): return A.good[-1], A.last
def forge(A, Z, j, x, kid):
    """A cheating dealer hands the machine at j a string of its own making."""
    hello = A.h[j].hello(dealer=Z.vk, key=A.links[j])
    ct, ss = A.n.encaps(hello["e"], Z.fresh())
    box = A.n.seal(ss, x)
    return A.take(j, dict(e=hello["e"], by=Z.vk, kid=kid, ct=ct, box=box, sig=signed(A.n, Z.vk, *Z.string(A.links[j], hello["e"], kid, ct, box))))


def planted(n, N, f, how):
    """A stranger copies the group from a cheater, and hands holder 0 a false point first."""
    A, D = born(n, N, f)
    Z, kid = stranger(A), A.start(D)
    A.hand(D, [A.last])
    how == "named" and A.expect(Z, [0])
    forge(A, Z, 0, dict(A.seen(D, kid)[0], j=0, s=Lin(7)), kid)
    if how not in ("lost", "asked"):
        return kid in A.h[0].recs and A.h[0].recs[kid]["s"] == Lin(7)
    how == "asked" and A.string(D, 0)      # the true string is lost
    A.hand(D)
    return lost(A, D, A.served(D, kid)[1])


def faulty(n, N, f, how):
    """Holder 0 loses its share or its set-up before the end of the deal, or crashes after its reports. A lost set-up is followed by a new one on the same lines."""
    A, D = born(n, N, f, 0)
    kid = A.start(D)
    if how == "gone":
        A.hand(D, tell=False), A.h[0].recs.pop(kid)
        return ended(A, D)
    if how == "form":
        A.hand(D, tell=False), A.h[0].forms.pop(A.su), A.hand(D), A.clear(D, kid)
        T = A.taker(D)
        A.set_up(), A.give(D)
        return ended(A, D, T)
    A.hand(D)
    T = A.served(D, kid)[1]
    A.h[0].restart()
    return lost(A, D, T)


def bent(n, N, f):
    """The point of holder 0 changes between the tests on its string and the write."""
    A, D = born(n, N, f, 0)
    kid, unseal = A.start(D), n.unseal
    n.unseal = lambda k, b: (lambda x: dict(x, s=x["s"] + 1) if x["j"] == 0 else x)(unseal(k, b))
    A.hand(D)
    n.unseal = unseal
    return lost(A, D, A.served(D, kid)[1])


def early(n, N, f, how):
    """Strings come before the word of the operator, also where a word for an older list stands."""
    A, D = born(n, N, f, 0)
    if how == "stale":
        kid = A.start(D)
        A.hand(D, range(2, N)), D.drop(), A.words(D, kid)
        A = List(n, [Holder(n, "new")] + A.h[1:], f)
        A.give(D)
    for _ in range(CAP):
        D.live() or A.start(D, words=False)
        A.hand(D), A.sweep(D)
    return spent(A, D)


def twice(n, N, f, how):
    """A faulty source gives the same bytes again, to the same dealer or to the next one, after a refusal or after swapped links."""
    A, D = born(n, N, f)
    b = n.rng.bytes(64)
    D.repeat = [b, b]
    if how in ("same", "hole"):
        kid = A.ready(D)
        A.refuse(D, kid)
        w = A.words(D, kid, hold=True)
        how == "hole" and (D.disk["deals"].pop(kid), D.crash())      # the name of the dead deal is lost
        if not (kid := A.start(D) or A.start(D)):
            return False
        A.hand(D)
        T = A.served(D, kid)[1]
        A.deliver(w)
        return lost(A, D, T)
    if how == "next":
        A.give(D, slip(A)), A.start(D), A.hand(D, tell=False), D.load(D.disk)
    else:      # the first dealer is read after the mark, before it gives up
        kid = A.ready(D)
        A.refuse(D, kid), A.words(D, kid), D.read(), [A.deliver(w) for w in D.give_up()]
    E = Dealer(n, "next")
    E.repeat = [b]
    A.give(E)
    return shows(A, E, A.served(E)[1])


def replayed(n, N, f, how):
    """A word on a dead deal, or a clearance, serves as another message."""
    A, D = born(n, N, f)
    old = A.ready(D)
    A.refuse(D, old)
    w = A.words(D, old, hold=True)
    if how == "as clearance":
        T = A.taker(D)
        A.use(T, old, D.keys[old][0], dict(vk=D.vk, sig=w[A.links[0]]["sig"]))
        A.deliver(w)
        return lost(A, D, T)
    kid, T = A.served(D)
    if how == "name":
        A.deliver(w, kid=kid)
    if how == "as word":
        A.deliver(w, kid=kid, sig=D.again()["sig"])
    if how == "other deal":
        A.use(T, old, D.keys[old][0], D.again()), A.deliver(w)
    return lost(A, D, T)


def kept_ask(n, N, f):
    """The report of holder 0 is held back, so the dealer asks for it. The network keeps this ask on the live deal and delivers it as a word once the key is taken."""
    A, D = born(n, N, f, 0)
    kid = A.start(D)
    A.hand(D, [0], tell=False)
    m = n.show(D.ask(number=0))
    A.hand(D)
    T = A.served(D, kid)[1]
    A.h[0].erase(**m)
    return lost(A, D, T)


def foreign(n, N, f, how):
    """A word from a stranger, under keys of open links that leaked before the end, or from a thief of the dealer's store and memory after the end."""
    A, D = born(n, N, f)
    Z = stranger(A)
    if how in ("open", "leak"):
        old = A.start(D)
        D.drop(), A.words(D, old)
    links = opened(D)
    how == "leak" and n.show(D.links)
    kid, T = A.served(D)
    how in ("open", "thief") and D.read()
    A.words(Z, kid) if how == "other" else thief(A, Z, D.vk, kid) if how == "thief" else inside(A, Z, links, kid)
    return lost(A, D, T)


def twin(n, N, f, how):
    """A second honest dealer, which has the same key of links if the rule is dropped. Once the first key is taken, this dealer is read, or it deals on bytes that repeat and a cheater refuses."""
    A, D = born(n, N, f)
    E, Z = Dealer(n, "second", beside=D), stranger(A)
    D.repeat, E.repeat = [b := n.rng.bytes(64)], [b]
    kid, T = A.served(D)
    A.give(E)
    if how == "read":
        E.read(), thief(A, Z, D.vk, kid), thief(A, Z, E.vk, kid)
    else:
        other = A.ready(E)
        A.refuse(E, other), A.words(E, other)
    return lost(A, D, T)


def generated(n, N, f, how):
    """A generated key serves on the set-up. A word names it, or names a dead deal beside it."""
    A, D = born(n, N, f)
    kid, key, T = A.made()
    if how == "word":
        A.words(stranger(A), kid)
    else:
        old = A.ready(D)
        A.refuse(D, old), A.words(D, old)
    return bool(T.taken) and not A.stands(kid, key)


def late(n, N, f):
    """A string of a dead deal comes after the word, and takes the place of the next one."""
    A, D = born(n, N, f, 0)
    old = A.start(D)
    m = A.string(D, 0)
    D.drop(), A.words(D, old)
    kid = A.start(D)
    A.take(0, m), A.hand(D)
    return old in A.h[0].recs and kid not in A.h[0].recs


def echoed(n, N, f):
    """The network delivers each string twice."""
    A, D = born(n, N, f, 0)
    def both(kid):
        if m := A.string(D, 0):
            [D.hear(**a) for a in (A.take(0, m), A.take(0, m)) if a]
    return spent(A, D, both)


def barred(n, N, f):
    """The network holds the string of holder 0, and a stranger sends a word on the name beside it first."""
    A, D = born(n, N, f, 0)
    Z = stranger(A)
    def first(kid):
        if m := A.string(D, 0):
            A.words(Z, m["kid"])
            (a := A.take(0, m)) and D.hear(**a)
    return spent(A, D, first)


def unsure(n, N, f):
    A, D = born(n, N, f, 0)
    T = A.served(D)[1]
    A.h[0].restart()
    return lost(A, D, T)


def forgot(n, N, f):
    """The dealer crashes after a cheater has its string. More keys than the cap are seen."""
    A, D = born(n, N, f)
    for _ in range(CAP + 2):
        (kid := D.live()) and A.refuse(D, kid)
        A.start(D), A.hand(D, [A.last], tell=False), D.crash()
    return len(A.h[A.last].recs) > CAP


def two_points(n, N, f, how):
    """A cheater gets the string of an honest number: by a torn map with a torn mark, by swapped links that are set right on new keys while the refusal is held, or by a slip in one send."""
    A, D = born(n, N, f)
    x, c = slip(A)
    if how == "slip":
        A.give(D, (x, c))
        kid = A.start(D)
        A.hand(D, tell=False), A.relink(x, c), A.give(D)
        return shows(A, D, A.run(D) or A.taker(D))
    if how in ("send", "crash"):      # it stays silent, and then asks for its own string
        D.slip = {c: x}
        kid = A.start(D)
        A.hand(D, range(c)), A.hand(D, [c], tell=False)
        how == "crash" and D.crash()
        A.hand(D, [c])
        return shows(A, D, A.served(D, kid)[1])
    kid = A.start(D)
    A.hand(D, tell=False)
    D.disk["deals"][kid]["links"][x] = A.links[c]
    D.disk["deals"][kid]["marks"].discard(A.links[c])
    (m := A.string(D, c, first=x)) and A.take(c, m)
    A.hand(D, [j for j in range(N) if j not in (x, c)]), A.claim(D, kid, x), A.claim(D, kid, c)
    return shows(A, D, A.served(D, kid)[1])


def burnt(n, N, f, how):
    """After one slip the honest course follows, first with no drop, or the network repeats the refusal at each deal."""
    A, D = born(n, N, f, 0)
    A.give(D, (0, 1)), A.start(D)
    no = A.hand(D)[0]
    A.give(D)
    if how == "again":
        return spent(A, D, lambda kid: D.hear(**no))
    return not A.run(D, drop=False) and bool(D.live()) and bool(A.run(D))


def misread(n, N, f, how):
    """One read gives the form of a dead deal under the name of the live one, or a torn number of holders."""
    A, D = born(n, N, f, None if how == "name" else 0)
    if how == "terms":
        kid = A.start(D)
        A.hand(D, [0])
        D.disk["deals"][kid]["terms"] = (1,) + A.terms[1:]
        A.clear(D, kid)
        return ended(A, D)
    old = A.ready(D)
    A.refuse(D, old), A.words(D, old)
    kid = A.ready(D)
    true, seen = D.disk["deals"][kid], copy.deepcopy(D.disk["deals"][old])
    D.disk["deals"][kid], was = seen, seen["digest"]
    w = A.words(D, kid, hold=True)
    if seen["digest"] == was:      # a read that wrote nothing leaves the true form in place
        D.disk["deals"][kid] = true
    D.crash()
    T = A.served(D, kid)[1]
    A.deliver(w)
    return lost(A, D, T)


def relay(A, D, key):
    """The last cheater opens a handing on its own link with the fresh key of holder 0, and passes the string on."""
    e = A.h[0].hello(dealer=D.vk, key=A.links[0])["e"]
    (m := D.send(number=0, e=e, key=key, sig=signed(A.n, key, "hello", D.vk, key, e))) and A.take(0, m)


def doubled(n, N, f, how):
    """One key of a link stands at two numbers. It is the key of a cheater, or nobody cheats and a word sets it right in the end."""
    A, D = born(n, N, f, 0 if how == "honest" else None)
    A.give(D, other={0: A.links[A.last]})
    if how == "honest":
        A.run(D, drop=False), A.give(D)
        return spent(A, D)
    if not (kid := A.start(D)):
        return False
    [(m := A.string(D, A.last, first=first)) and A.take(A.last, m) for first in (A.last, 0)]
    relay(A, D, A.links[A.last])
    A.hand(D, range(1, A.last)), A.claim(D, kid, 0), A.claim(D, kid, A.last)
    return shows(A, D, A.served(D, kid)[1])


def crossed(n, N, f, how):
    """All have reported, and a cheater refuses. Words and a clearance on one deal cross."""
    A, D = born(n, N, f)
    kid = A.ready(D)
    old, w, got = D.backup() if how in ("copy", "cut") else None, {}, None
    if how == "between":
        got = D.wipe() or D.clear(kid=kid)
    if how == "left":
        got = A.clear(D, kid)
        D.crash()
    if how in ("after", "torn after"):
        got = A.clear(D, kid)
    if how == "torn after":      # the stored deal fails its digest after the clearance
        D.disk["deals"][kid]["reports"] = set()
    elif how == "flip":      # one read shows a mark that was never written
        D.disk["deals"][kid]["dead"] = True
    elif how != "live":
        A.refuse(D, kid)
    w = A.words(D, kid, hold=True)
    if how == "crash":
        D.crash()
    if how in ("torn", "flip"):
        D.disk["deals"][kid]["dead"] = False
        D.crash()
    if how in ("copy", "cut"):
        D.load(old, how == "cut")
    T = A.taker(D)
    A.use(T, kid, D.keys[kid][0], got or A.clear(D, kid))
    A.deliver(w)
    return lost(A, D, T)


def tardy(n, N, f, how):
    """A cheater keeps its report until the words on its deal are signed, which the network holds back."""
    A, D = born(n, N, f)
    kid = A.start(D)
    A.hand(D, range(A.last))
    late = A.hand(D, [A.last], tell=False)[A.last]
    how == "live" or D.drop()
    w = A.words(D, kid, hold=True)
    how == "crash" and D.crash()
    D.hear(**late)
    T = A.served(D, kid)[1]
    A.deliver(w)
    return lost(A, D, T)


def slipped(n, N, f):
    """After a slip in one send a cheater has the string of an honest number in the place of its own, and reports. A key is taken whose point at this number shows."""
    A, D = born(n, N, f)
    x, c = slip(A)
    D.slip = {c: x}
    kid = A.start(D)
    A.hand(D, range(c)), A.hand(D, [c], tell=False), A.claim(D, kid, c)
    return kid in A.served(D, kid)[1].taken and n.reads(A.h[x].recs[kid]["s"])


def counted(n, N, f, how):
    """The dealer ends on reports of an older deal, on too few, or on one report that comes N times. Or an old report comes at each deal."""
    A, D = born(n, N, f, 0)
    kid = A.start(D)
    if how in ("old", "again"):
        said = A.hand(D)
        D.drop(), A.words(D, kid)
        if how == "again":
            return spent(A, D, lambda kid: D.hear(**said[0]))
        kid = A.start(D)
        [D.hear(**a) for a in said.values()]
    else:
        said = A.hand(D, [0])
        [D.hear(**said[0]) for _ in range(N - 1 if how == "one" else 0)]
    A.clear(D, kid)
    return ended(A, D)


def theft(n, N, f, how):
    """The dealer's store, copies and memory are read after the end."""
    A, D = born(n, N, f)
    kid = A.start(D)
    if how == "left":      # a dealer that never clears
        A.hand(D), D.backup(), A.refuse(D, kid), D.give_up(), D.read()
        T = A.taker(D)
        A.use(T, kid, D.keys[kid][0], dict(vk=D.vk, sig=signed(n, D.vk, *T.cleared(body(A.h[A.last].recs[kid])))))
        return shows(A, D, T)
    how == "hole" and (D.backup(), D.disk["places"].clear())
    how == "unnamed" and (D.backup(), D.crash())
    how == "lost answer" and A.hand(D, tell=False)
    A.hand(D)
    if how == "copy":      # a copy is made after the others have gone
        D.wipe(), D.backup(), A.clear(D, kid, wipe=False)
    T = A.served(D, kid)[1]
    D.read()
    return shows(A, D, T)


def loaded(n, N, f, how):
    """A copy from the time of a live deal takes the place of the record."""
    A, D = born(n, N, f)
    kid = A.start(D)
    how == "word" and A.hand(D)
    old = D.backup()      # for "string" the copy holds no mark on a link
    how == "string" and A.hand(D, tell=False)
    if how == "word":      # after the end
        A.clear(D, kid, wipe=False)
        T = A.served(D, kid)[1]
        if not D.copies:
            return False
        D.load(old), A.refuse(D, kid), A.words(D, kid)
        return lost(A, D, T)
    leak, other = A.links[0], Holder(n, "other", True)      # the key of a link leaks, and the deal is dropped
    other.lines["x"] = dict(links={leak: A.h[0].link(leak)})
    n.tell(A.h[0].link(leak))
    D.drop(), A.words(D, kid, hold=True), D.load(old)
    (m := A.string(D, 0, at=other)) and A.take(0, m, at=other)
    A.hand(D)
    return shows(A, D, A.served(D, kid)[1])


def taken(n, N, f, how):
    """A key is taken with no clearance, or with one under the key of a cheater, and a refusal follows."""
    A, D = born(n, N, f)
    kid, Z = A.ready(D), stranger(A)
    T = A.taker(D)
    A.use(T, kid, D.keys[kid][0], dict(vk=Z.vk, sig=signed(n, Z.vk, *Z.cleared(body(A.h[A.last].recs[kid])))) if how == "own" else None)
    A.refuse(D, kid), A.words(D, kid)
    return lost(A, D, T)


def retired(n, N, f, how):
    """All holders of a list have retired, their keys for reports fall, and the record of a taker is stale. The reports name a false key, another name, or a key that was cleared on another list."""
    A, D = born(n, N, f)
    B = A if how != "list" else List(n, [Holder(n, "g%d" % j, j >= N - f) for j in range(N)], f)
    B.give(D)
    kid, first = B.served(D)
    pk = H("pk", Lin(5)) if how == "tr" else D.keys[kid][0]
    b = body(B.h[B.last].recs[kid]) | dict(tr=H("tr", pk), terms=A.terms, su=A.su, kid=n.rng.bytes(32) if how == "kid" else kid)
    held = {(k, r["pk"]) for h in A.h for k, r in h.recs.items()}
    [(h.retire(ek=A.ek[j]), n.tell(h.lines[A.ek[j]]["rsk"])) for j, h in enumerate(A.h)]
    T = A.taker(D, "late")
    nonce = T.ask()
    T.take(pk=pk, reports=[dict(number=j, body=b, sig=signed(n, A.keys[j], "key", j, nonce, T.name, b)) for j in range(N)], **D.again())
    return bool(first.taken) and any(x not in held for x in T.taken.items())      # a name and key that no holder of this list held


def wrong_link(n, N, f, how):
    """The list of the dealer holds the link of a cheater at number 0. The cheater reads this string. It may also have the dealer send it to holder 0, or hand it on as a stranger."""
    A, D = born(n, N, f)
    key = A.h[A.last].relink(A.ek[A.last])
    A.give(D, other={0: key})
    kid = A.start(D)
    A.hand(D, range(1, N))
    (m := A.string(D, A.last, key)) and A.take(A.last, m)
    how == "relay" and relay(A, D, key)
    how == "plant" and forge(A, stranger(A), 0, next(x for x in A.seen(D, kid) if x["j"] == 0), kid)
    A.claim(D, kid, 0, key)
    return shows(A, D, A.served(D, kid)[1])


def limit(n, N, f, how, same=True):
    """The moves that section 5 and the specification state as limits. They run under all rules. With same False the next dealer has fresh bytes."""
    A, D = born(n, N, f, 0 if how in ("lose", "false", "record", "late", "share", "form") else None)
    stay = lambda kid: all(kid in h.recs for h in A.h) and not any(h.retire(ek=A.ek[j]) or kid in h.recs for j, h in enumerate(A.h))      # the shares stand, and go when the lines retire
    if how == "refuse":
        return spent(A, D, lambda kid: A.refuse(D, kid))
    if how == "lose":
        return spent(A, D, lambda kid: A.string(D, 0))
    if how == "false":      # the dealer draws a point off the polynomial
        x = D.disk["deals"][kid := A.start(D)]
        D.put(x, strings=[dict(y, s=y["s"] + (y["j"] == 0)) for y in x["strings"]])
        A.hand(D)
        return lost(A, D, A.served(D, kid)[1])
    if how == "record":
        kid = A.ready(D)
        D.load(D.backup())
        return not A.served(D, kid)[1].taken and not A.run(D) and stay(kid)
    if how == "dead":      # the network loses all words on the dead deal
        old = A.ready(D)
        A.refuse(D, old), A.words(D, old, hold=True)
        T = A.served(D)[1]
        [h.restart() for h in A.h]
        return bool(T.taken) and stay(old)
    if how == "late":      # the word to erase has not reached holder 0
        old = A.start(D)
        m = A.string(D, 0)
        D.drop(), A.words(D, old, hold=True)
        kid = A.start(D)
        A.take(0, m), A.hand(D)
        return old in A.h[0].recs and kid not in A.h[0].recs and bool(A.run(D))
    if how in ("share", "form"):      # the loss comes after the report to the dealer
        kid = A.ready(D)
        A.h[0].recs.pop(kid) if how == "share" else A.h[0].forms.pop(A.su)
        return ended(A, D)
    E = Dealer(n, "next")
    D.repeat, E.repeat = [b := n.rng.bytes(64)], [b] * same
    if how in ("second", "swap"):      # the first key serves, and holders refuse the second deal
        T = A.served(D)[1]
        A.give(E, slip(A) if how == "swap" else None)
        kid = A.start(E)
        how == "second" and E.backup()
        A.hand(E)
        how == "second" and E.read()
        return (E.gone(kid) or not same) and shows(A, D, T)
    if how == "erased":      # a cheater has the string of an honest number, by swapped links, and words erase the shares of this deal
        A.give(D, slip(A)), A.start(D), A.hand(D)
    else:      # a copy of the first record is read after the mark
        kid = A.ready(D)
        D.backup(), A.refuse(D, kid), D.read()
    [A.deliver(w) for w in D.give_up()]
    A.give(E)
    return shows(A, E, A.served(E)[1])


def walk(n, N, f, steps=250):
    """A random order of all steps, with held and repeated messages, cheaters, a stranger, leaks of open links, wrong links and faults at honest parties. Bytes repeat at one dealer only.
    At the end each dealer that has cleared or erased its key is read, and so is a second dealer beside it. Then the adversary tries to clear each deal, and each signature that was seen or can be made is tried as a word on each key in use.
    It gives the dealt keys taken, and True if a key in use is lost or shows."""
    A, D = born(n, N, f)
    Z, T, all_, strings, said, words, got, used, links, made = stranger(A), {}, [D], [], [], [], [None], [], [], A.made()
    twins, wrong, unseal = [Dealer(n, "second", beside=D)], None, n.unseal
    pick = lambda xs: xs[n.rng.integers(len(xs))] if len(xs) else None
    coin = lambda k=2: n.rng.integers(k) == 0
    kids = lambda: [k for E in all_ for k in E.keys] + [made[0]]
    moves = 34 if coin() else 36      # half of the orders have whole rounds of the honest course among their moves
    for _ in range(steps):
        a, j, kid = n.rng.integers(moves), int(n.rng.integers(N)), pick(list(D.keys)[-2:])
        if a < 2:
            b = used[-1] if used and coin(3) else n.rng.bytes(64)
            D.repeat = [b]
            used.append(b), A.start(D)
        elif a < 9:
            for i in (range(N) if a < 5 else [j]):
                if m := A.string(D, i, first=int(n.rng.integers(N))):
                    strings.append((i, m))
                if a != 8 and (out := A.take(i, m) if m else A.again(D, i)):
                    said.append(out)
                    a % 2 and D.hear(**out)
        elif a == 9 and strings:
            said.append(A.take(*pick(strings)) or pick(said) or None)
            said = [x for x in said if x]
        elif a == 10 and said:
            D.hear(**pick(said))
        elif a == 11 and kid:
            if coin():
                A.claim(D, kid, pick([j, A.last]))
            else:      # a refusal, words that are held, and then nothing, a crash or a load
                old = D.backup() if coin(4) else None
                A.refuse(D, kid), words.append(A.words(D, kid, hold=True))
                D.load(old, coin()) if old else coin() and D.crash()
        elif a == 12 and kid:
            words.append(A.words(D, kid, hold=True))
            coin(3) and D.crash()
        elif a == 13 and words and coin(3):
            A.deliver(pick(words), [j], **({} if coin() else dict(kid=pick(kids()))))
        elif a in (14, 15, 16) and kid:
            a == 14 or D.disk["clearance"] or D.wipe()
            got.append(n.show(D.clear(kid=kid)) or D.again())
        elif a == 17:
            A.h[j].restart() if coin() else D.crash()
        elif a == 18:
            A.expect(D) if coin() else D.backup()
        elif a == 19 and D.copies and coin():
            D.load(pick(D.copies), coin())
        elif a == 20:
            coin(3) and A.relink(*slip(A))
            A.give(D, slip(A) if coin() else None)
        elif a == 21 and kid in D.disk["deals"] and coin():
            x = D.disk["deals"][kid]
            if coin(4):
                D.disk["deals"].pop(kid) if x["dead"] else D.disk["places"].clear()
            else:
                x.update(dead=False) if x["dead"] else (x["links"].update({j: A.links[A.last]}), x["marks"].discard(A.links[A.last]))
            D.crash()
        elif a == 22 and kid:
            A.words(Z, pick(kids()))
        elif a in (23, 24) and kid:
            E = pick(all_)
            if k := pick(list(E.keys)):
                A.use(T.setdefault(E.me, A.taker(E)), k, E.keys[k][0], pick(got[-3:]))
        elif a == 25 and (D.disk["clearance"] or D.disk["lsk"] is None or D.disk["count"] >= CAP and not D.live()):
            words.extend(w for w in (D.disk["lsk"] and not D.disk["clearance"] and D.give_up() or []) if w)
            D.read(), links.extend(opened(D))
            D, used, wrong = Dealer(n, "next"), [], None
            A.give(D), all_.append(D), twins.append(Dealer(n, "second", beside=D))
        elif a == 26 and coin():
            D.slip.update({A.last: j}) if coin() else D.drop()
        elif a == 27 and coin(3):
            n.show(D.links), links.extend(opened(D))
        elif a == 28 and kid and (x := pick(A.seen(D, kid))):      # a stranger hands on a string that was read, or a false point under its group
            forge(A, Z, x["j"], x, kid) if coin() else forge(A, Z, j, dict(x, j=j, s=Lin(7)), kid)
        elif a == 29 and coin():      # the link of a cheater at number 0, or equal links
            wrong = A.links[A.last] if coin(3) else A.cheater().relink(A.ek[A.last])
            A.give(D, other={0: wrong})
        elif a == 30 and wrong and kid:
            (m := A.string(D, A.last, wrong)) and A.take(A.last, m)
            coin() and relay(A, D, wrong)
            A.claim(D, kid, 0, wrong)
        elif a == 31 and coin(3) and (m := A.string(D, 0)):      # the point changes before the write
            n.unseal = lambda k, b: (lambda x: dict(x, s=x["s"] + 1))(unseal(k, b))
            said.append(A.take(0, m))
            n.unseal, said = unseal, [x for x in said if x]
        elif a == 32 and kid and (x := pick(A.seen(D, kid))):      # another signature in the place of a clearance
            b = body(dict(x, kid=kid, origin=D.me))
            sigs = [m["sig"] for m in A.asks] + [m["sig"] for w in words for m in w.values() if m["kid"] == kid]
            tries = [dict(vk=vk, sig=signed(n, vk, *Z.cleared(b))) for vk in (Z.vk, D.vk)] + [dict(vk=D.vk, sig=s) for s in sigs[-3:]]
            [A.use(T.setdefault(D.me, A.taker(D)), kid, x["pk"], y) for y in tries]
        elif a == 33 and coin() and kid in D.disk["deals"] and (old := pick([k for k, x in D.disk["deals"].items() if k != kid and x["dead"]])):      # one read gives another deal
            true, other = D.disk["deals"][kid], copy.deepcopy(D.disk["deals"][old])
            D.disk["deals"][kid], was = other, other["digest"]
            words.append(A.words(D, kid, hold=True))
            if other["digest"] == was:
                D.disk["deals"][kid] = true
        elif a > 33 and (k := D.live() or coin() and (A.give(D) or A.start(D))):      # one round of the honest course
            A.expect(D), A.hand(D), got.append(A.clear(D, k))
            A.use(T.setdefault(D.me, A.taker(D)), k, D.keys[k][0], got[-1]) or coin() and D.drop()
    [(E.read(), links.extend(opened(E))) for E in all_ + twins if E in twins or E.disk["clearance"] or E.disk["lsk"] is None]
    [A.use(T.setdefault(E.me, A.taker(E)), k, x["pk"], dict(vk=E.vk, sig=signed(n, E.vk, *Z.cleared(body(dict(x, kid=k, origin=E.me)))))) for E in all_ for k in E.keys for x in A.seen(E, k)[:1]]
    [A.deliver(w) for w in words]
    out = [(E, T[E.me]) for E in all_ if E.me in T]
    for E, k in [(E, k) for E, t in out for k in t.taken] + [(D, made[0])]:
        [A.deliver(w, kid=k) for w in words], [A.deliver({m["key"]: m}) for m in A.asks], A.words(Z, k), thief(A, Z, E.vk, k), inside(A, Z, links, k)
        [A.deliver({key: dict(by=y["vk"], key=key, kid=k, sig=y["sig"]) for key in A.links.values()}) for y in got if y]
    return sum(len(t.taken) for _, t in out), any(lost(A, E, t) or shows(A, E, t) for E, t in out) or not A.stands(*made[:2])


def walks(count, drop=(), at=((3, 1),)):
    out = [walk(World(1000 + i, drop), *at[i % len(at)]) for i in range(count)]
    return sum(k for k, _ in out), sum(w for _, w in out)


def honest(N, f, how):
    def run(n):
        A, D = born(n, N, f)
        B, E, said = A, D, []
        other = A.made()
        D.backup()
        if how == "retry":
            A.start(D), A.hand(D, tell=False), D.crash(), [h.restart() for h in A.h]
        if how == "slip":
            A.give(D, (0, 1)), A.start(D), A.hand(D), A.give(D)
        if how == "lost":
            A.start(D), A.string(D, 0), D.crash()
        if how == "send":
            D.slip = {A.last: 0}
        if how == "test":
            D.fails = 1
        if how == "torn":
            kid = A.start(D)
            A.hand(D, [0])
            D.disk["deals"][kid]["links"][1] = A.links[0]
        if how == "move":
            kid = A.ready(D)
            D.drop(), said.append(A.words(D, kid, hold=True))
            B = List(n, [Holder(n, "new")] + A.h[1:], f)
            B.give(D)
        if how == "load":
            A.start(D), A.hand(D, [0, 1]), D.load(D.backup())
            E = Dealer(n, "next")
            A.give(E)
        if how == "give up":
            A.start(D), A.hand(D, [0, 1]), said.extend(D.give_up())
            E = Dealer(n, "next")
            A.give(E)
        T = B.run(E)
        [A.deliver(w) for w in said], [h.restart() for h in B.h], E.crash(), D.read(), E.read()
        (kid, pk), = T.taken.items()
        callers = [B.use(B.taker(E, h.name), kid, pk, E.again()) for h in B.h]
        return all(callers) and B.signs(kid, E.keys[kid][1]) and A.signs(*other[:2]) and not shows(B, E, T) and E.disk["count"] == 1 + (how in ("lost", "slip", "send", "test", "torn", "move")) and bool(other[2].taken)
    return run


def sizes(play, *a): return [lambda n, N=N, f=f: play(n, N, f, *a) for N, f in ((3, 1), (4, 1), (5, 2))]


TABLE = (("dealer from link", "the dealer comes from the link (Table 2a): a false share under the true name", sizes(planted, "false")),
         ("dealer from link", "this rule, with the link of a cheater at an honest number: a key that shows is taken", sizes(wrong_link, "plant")),
         ("dealer from link, digest beside report", "a false share with no digest beside a report, at an ask: the key is lost", sizes(planted, "asked")),
         ("dealer from link, digest beside report, same vectors", "the same where the true string arrives, with no test of the vectors", sizes(planted, "lost")),
         ("digest beside report", "this digest, on a point that changes before the write: the same", sizes(bent)),
         ("digest beside report", "this digest, after a slip in one send: a key is taken while a cheater has the point of an honest number", sizes(slipped)),
         ("share stands, digest beside report", "a report at an ask needs a share, with this digest: the dealer ends and no key serves", sizes(faulty, "gone")), ("share fits", "and its set-up: the same", sizes(faulty, "form")),
         ("share before report", "the share is stored before each report: the key is lost", sizes(faulty, "crash")),
         ("silent with no word", "no refusal before the word of the operator (Table 2a): the cap is used up", sizes(early, "none")), ("silent on other terms", "nor beside a word for another list: the same", sizes(early, "stale")),
         ("silent off a handing", "nor at a string that comes twice: the same", sizes(echoed)),
         ("one record", "one record for a public key, on bytes that repeat at the next dealer: the key shows", sizes(twice, "next")),
         ("kid in word", "a word names one deal: the key is lost", sizes(replayed, "name")), ("signed word", "it is signed under the key of the dealer: the same, after a leak of keys of open links", sizes(foreign, "leak")),
         ("signed word, open links go", "the same after a read of its memory, if these keys stay at the clearance", sizes(foreign, "open")),
         ("origin names dealer", "the origin names the dealer of the link: the same, also for a generated key", sizes(foreign, "other") + sizes(generated, "word")),
         ("name is listed", "the name is listed: a dead share takes the place of the next", sizes(late)),
         ("listed for dealer", "it is listed for this dealer alone: the cap is used up", sizes(barred)), ("set-ups stay", "set-ups stay: another key is lost", sizes(generated, "beside")),
         ("no own erasure", "no erasure at a restart: the key is lost", sizes(unsure)),
         ("new kid", "a name that the record lacks, on bytes that repeat: the same", sizes(twice, "same")), ("stored before string", "the deal is stored first: the cap is passed", sizes(forgot)),
         ("digest", "the digest at each read: the key shows (torn map with a torn mark on a link), is lost (a mark that is torn, or read where none stands) or never serves (torn N)", sizes(two_points, "torn") + sizes(crossed, "torn") + sizes(crossed, "flip") + sizes(misread, "terms")),
         ("name inside", "the name inside is the one asked for: the key is lost", sizes(misread, "name")),
         ("head", "the digest of the head: the key shows (places of copies) or is lost (a name, on bytes that repeat)", sizes(theft, "hole") + sizes(twice, "hole")),
         ("map stays", "the deal keeps its map of links (Table 2b): the key shows", sizes(two_points, "slip")),
         ("one string", "one string on each link, after a slip in one send: the same", sizes(two_points, "send")), ("link mark on disk", "its mark is stored, after such a slip and a restart: the same", sizes(two_points, "crash")),
         ("ends in string, one string", "both ends in a string, with the link of a cheater at an honest number: the same", sizes(wrong_link, "relay")),
         ("links differ, ends in string, one string", "the same with one key of a cheater at two numbers", sizes(doubled, "relay")), ("links differ", "keys of links differ: the cap is used up", sizes(doubled, "honest")),
         ("refusal marks", "a refusal marks the deal: it stalls until a drop", sizes(burnt, "once")),
         ("refusal names live", "a refusal names the live deal: the cap is used up", sizes(burnt, "again")),
         ("secrets go at mark", "secrets go at the mark, on bytes that repeat at the next dealer and a read of the first one before it gives up: the key shows", sizes(twice, "read")),
         ("mark before words", "the mark is stored first: the key is lost, also on a late report", sizes(crossed, "crash") + sizes(tardy, "crash")), ("dead only", "words on dead deals only: the same", sizes(crossed, "live") + sizes(tardy, "live")),
         ("live at clearance", "no clearance of a dead deal: the same", sizes(crossed, "late")), ("one act", "test and write are one act: the same", sizes(crossed, "between")),
         ("write before clearance", "the clearance leaves after the write: the same", sizes(crossed, "left")),
         ("report names live", "a report names the live deal: the cap is used up", sizes(counted, "again")),
         ("report names live, digest beside report", "the same with no digest beside it: the dealer ends and no key serves", sizes(counted, "old")), ("all reports", "N reports: the same", sizes(counted, "few")), ("distinct links", "one for each number: the same", sizes(counted, "one")),
         ("bytes go", "the fresh bytes go: a later read gives the key", sizes(theft, "plain")), ("key goes", "the key goes: the same", sizes(theft, "plain")), ("strings go", "strings go: the same", sizes(theft, "plain")),
         ("handing ends at report, handing keys go", "keys of handings go, at the report and at the clearance: the same", sizes(theft, "plain")), ("no copy", "the record names no copy: the same", sizes(theft, "copy")), ("copy named first", "the place of a copy is stored first: the same", sizes(theft, "unnamed")),
         ("link key goes", "the key of the links goes: the key is lost", sizes(foreign, "thief")), ("link key goes, no mark after, no word after", "the same by the dealer itself, with marks and words after the clearance, at a torn read", sizes(crossed, "torn after")),
         ("link key goes, refusal names live, no mark after, no word after", "the same at a late refusal, if a refusal need not name the live deal", sizes(crossed, "after")),
         ("own link key", "the key of the links serves one key (Table 2b): the key is lost, by a read of the second dealer or on bytes that repeat there", sizes(twin, "read") + sizes(twin, "repeat")),
         ("load erases", "a load erases all secrets: the key is lost, or shows", sizes(crossed, "copy") + sizes(loaded, "string")), ("note first", "the note is read first: the key is lost", sizes(crossed, "cut")),
         ("giving up erases", "a dealer that gives up erases all: a key that shows is taken", sizes(theft, "left")), ("load erases, no copy", "a load erases all secrets, and the record names no copy, on a load after the end: the key is lost", sizes(loaded, "word")),
         ("clearance", "a taker waits for the clearance: the key is lost", sizes(taken, "none")), ("key of origin", "under the key that the origin names: the same", sizes(taken, "own")),
         ("kid in clearance, tr in clearance", "on this name and this tr: the same", sizes(replayed, "other deal")), ("tr in clearance", "on this tr: a false key is taken", sizes(retired, "tr")),
         ("kid in clearance", "on this name: the key is taken under a name that no holder held", sizes(retired, "kid")),
         ("rest in clearance", "on the other fields: the key is taken for a list that never held it", sizes(retired, "list")),
         ("label", "an ask and a word have other labels: the key is lost, with nobody corrupt", sizes(kept_ask)),
         ("label, ends in word, tr in clearance, rest in clearance", "a word and a clearance have other forms: the key is lost", sizes(replayed, "as word") + sizes(replayed, "as clearance")),
         ("all holders report", "N reports at a taker (Table 2b): a key that shows is taken", sizes(wrong_link, "read")))
IDLE = (("same vectors", "the test of the vectors alone", sizes(planted, "lost") + sizes(doubled, "honest")), ("named kid", "the name on the link equals the formed one", sizes(planted, "lost") + sizes(planted, "named")),
        ("share stands", "the test that a share stands alone", sizes(faulty, "gone") + sizes(late)), ("ends in string", "both ends in a string alone", sizes(wrong_link, "relay")),
        ("handing ends at report", "the end of a handing at the report alone", sizes(theft, "plain") + sizes(theft, "lost answer")), ("handing keys go", "the erasure of keys of handings at the clearance alone", sizes(theft, "plain") + sizes(theft, "lost answer")),
        ("open links go", "that of keys of open links alone", sizes(foreign, "open")),
        ("no mark after", "the bar on marks after the clearance alone", sizes(crossed, "after") + sizes(crossed, "torn after")), ("no word after", "the bar on words after it alone", sizes(crossed, "after") + sizes(crossed, "torn after")),
        ("ends in word", "both ends in a word alone", sizes(replayed, "as word")))
LIMITS = (("refuse", "one cheater refuses each deal, and the cap is used up"), ("lose", "the network loses one string in each deal: the same"), ("false", "a key on a false point is cleared and taken, and does not sign"),
          ("record", "the record is lost before the clearance: the key never serves, and its shares stay until their set-up retires"), ("dead", "dead shares that no word reached stay as long"),
          ("erased", "bytes repeat at the next dealer, and no share of the first deal stands: a key that shows is taken"),
          ("copy", "bytes repeat at the next dealer, and a copy of the first record was read: the same"), ("second", "bytes repeat, the second deal is refused, and a copy of its record is read: the first key, which serves, shows"),
          ("swap", "the same with no read, on swapped links in the second deal"), ("late", "a late string of a dead deal spends a word, and a later deal serves"),
          ("share", "a holder loses its share after its report: the dealer ends and no key serves"), ("form", "or its set-up: the same"))
OTHER = ("one record", "secrets go at mark", "tr in clearance", "kid in clearance", "rest in clearance", "name is listed", "share stands, digest beside report", "share fits", "report names live, digest beside report", "all reports", "distinct links",
         "silent with no word", "silent on other terms", "silent off a handing", "listed for dealer", "refusal names live", "report names live", "links differ", "refusal marks", "stored before string")      # rows on bytes that repeat at the next dealer, on retired lists, or with another gain than a key in use that is lost or shows

good = []
def check(text, ok): print("%s  %s" % ("ok  " if ok else "FAIL", text), flush=True); good.append(ok)
if __name__ == "__main__":
    controls(check, TABLE, IDLE, [honest(N, f, how) for N, f in ((3, 1), (4, 1), (5, 2)) for how in ("plain", "retry", "lost", "slip", "send", "test", "torn", "move", "load", "give up")], World)
    short = [(rules, kept) for rules, _, plays in TABLE if ", " in rules for kept in rules.split(", ") if any(p(World(i, set(rules.split(", ")) - {kept})) for i, p in enumerate(plays))]
    check("each row of several rules fails with any one of them kept%s" % "".join(" [%s: %s]" % x for x in short), not short)
    work = [(rule, text) for rule, _, _ in IDLE for _, text, plays in TABLE if any(p(World(i, [rule])) for i, p in enumerate(plays))]
    check("no play of the table works without an idle rule alone%s" % "".join(" [%s: %s]" % x for x in work), not work)
    won = sum(bool(p(World(i, ["live at clearance"]))) for i, p in enumerate(sizes(tardy, "dead")))
    check("a late report on a dead deal does not count, also where a dead deal may be cleared: the key is lost in %d of 3" % won, won == 0)
    for how, text in LIMITS:
        won = sum(bool(p(World(i))) for i, p in enumerate(sizes(limit, how)))
        check("a limit, under all rules: %s: %d of 3" % (text, won), won == 3)
    won = sum(bool(p(World(i))) for how in ("erased", "copy", "second", "swap") for i, p in enumerate(sizes(limit, how, False)))
    check("the four moves on bytes that repeat, on fresh bytes: %d of 12" % won, won == 0)
    keys, won = walks(450, at=((3, 1), (4, 1), (5, 2)))
    check("450 random orders under all rules: %d keys were taken, and %d orders lost or showed one" % (keys, won), keys > 0 and won == 0)
    rows = list(dict.fromkeys(rules for rules, _, _ in TABLE if rules not in OTHER))
    found = {rules: walks(150, rules.split(", "))[1] for rules in rows if ", " not in rules or not set(rules.split(", ")) & set(rows)}      # a bracket counts if none of its rules stands here alone
    [print("      150 random orders among three without '%s': %d lost or showed a key" % x) for x in found.items()]
    check("random orders find a loss in %d of these %d rows" % (sum(map(bool, found.values())), len(found)), any(found.values()))
    print("%d plays in %d rows that work, and %d plays in %d idle rows" % (sum(len(r[2]) for r in TABLE), len(TABLE), sum(len(r[2]) for r in IDLE), len(IDLE)))
    sys.exit(0 if all(good) else 1)
