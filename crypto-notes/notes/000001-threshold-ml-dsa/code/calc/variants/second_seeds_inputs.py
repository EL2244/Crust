"""Signers on seeds beside second committees (proofs/second-committees-seeds.md): parties that take messages, and plays on many rows of Tables 2a, 2b and 6a.

Run:  python3 second_seeds_inputs.py   (under one minute)

The parties are in _second_seeds_parties.py. The first list of a play has 3, 4 or 5 holders (6 in one play), of which the last f or none cheat at the start, and f + 1 sign. Some plays add a wider list with strangers, of up to 8 holders. The network sees all messages but the reports to a dealer on what a holder stored, which go on a private link. It gives all words that keep (D1) to (D3) of the note, but in the plays on progress.
"""
import sys

from _second_seeds_parties import *


class List:
    def __init__(c, n, hosts, f, lines=None, digest=None):
        c.n, c.h, c.f, c.N = n, hosts, f, len(hosts)
        c.lines = [x or h.draw() for h, x in zip(hosts, lines or [None] * c.N)]
        c.keys, c.links, c.rvk = [x[0] for x in c.lines], [x[1] for x in c.lines], [x[2] for x in c.lines]
        got = [h.take_list(N=c.N, f=f, keys=c.keys, **({"digest": digest} if digest else {})) for h in hosts]
        c.terms = next(t for h, t in sorted(zip(hosts, got), key=lambda x: x[0].corrupt) if t)
        [h.lists.update({c.terms: h.lists[t]}) for h, t in zip(hosts, got) if h.corrupt]
        c.good = [j for j, h in enumerate(hosts) if not h.corrupt]

    def setup(c):
        salts = [h.start(terms=c.terms, word=True) for h in c.h]
        if None in salts:
            return None
        out = [h.two(salt=x, salts=c.n.show(salts)) for h, x in zip(c.h, salts)]
        for name, field in (("three", "cts"), ("four", "parts"), ("five", "macs")):
            if None in c.n.show(out):
                return None
            out = [getattr(h, name)(**{"salt": x, field: {l: m[j] for l, m in enumerate(out) if l != j}}) for j, (h, x) in enumerate(zip(c.h, salts))]
        return out[0]

    def joined(c, salts):
        if None in salts.values():
            return None
        macs = c.n.show({j: c.h[j].join(salt=x, salts=salts) for j, x in salts.items()})
        out = c.n.show({j: c.h[j].go(salt=x, macs={l: m[j] for l, m in macs.items() if l != j}) for j, x in salts.items()})
        return None if None in out.values() else out

    def generate(c, su, origin=RUN, terms=None, pk=None, hold=()):
        salts = {j: h.generate(terms=terms or c.terms, origin=origin, su=su) for j, h in enumerate(c.h)}
        if not (rids := c.joined(salts)):
            return None, None
        true = c.n.true_key(rids[0], c.N, c.f)
        c.open = salts
        return next((k for k in [h.passed(salt=salts[j], pk=pk or true) for j, h in enumerate(c.h) if j not in hold] if k), None), pk or true

    def batch(c, kid, su=None, among=None):
        among = list(among or range(c.N))
        for h in (c.h[j] for j in among if c.h[j].corrupt and su):      # a stranger stands beside the record with no share
            h.recs[kid] = dict(h.recs.get(kid, dict(s=Lin(0), K={})), su=su)
        salts = {j: c.h[j].batch(kid=kid, set=among, **({"su": su} if su else {})) for j in among}
        return salts if c.joined(salts) else None

    def signs(c, kid, msg, among=None):
        among = list(among or range(c.N))
        salts = c.batch(kid, among=among)
        [c.h[j].approve(kid=kid, pk=r["pk"], terms=r["terms"], msg=msg) for j in among[:c.f + 1] if (r := c.h[j].recs.get(kid))]
        return bool(salts) and all(c.h[j].release(salt=salts[j], msg=msg) for j in among[:c.f + 1])

    def reports(c, T, kind, what, who=None):
        q = c.n.show(T.ask())
        out = [(j, c.h[j].report(kind=kind, what=what[j] if isinstance(what, dict) else what, **q)) for j in (range(c.N) if who is None else who)]
        return c.n.show([x for x in out if x[1]])

    def taker(c, **o): return Taker(c.n, "taker", c.terms, c.rvk, **o)
    def dealer(c, name="dealer", corrupt=False, terms=None): return Dealer(c.n, name, terms or c.terms, c.keys, c.rvk, c.links, corrupt)

    def hand(c, D, j, to=None, hold=False):
        h, ek = to or (c.h[j], c.keys[j])
        for key in sorted(h.lines[ek]["links"] or (), key=lambda k: k != (D.deal or D.__dict__)["links"].get(j)):      # the network tries each public key of a link
            if m := (hello := c.n.show(h.hello(dealer=D.vk, ek=ek, key=key))) and c.n.show(D.send(number=j, **hello)):
                return m if hold else h.take(**m)
            h.hands.pop(hello["e"])      # a timeout

    def give(c, D, name, skip=(), silent=()):
        got = [c.hand(D, j) for j in range(c.N) if j not in skip]
        for j in set(range(c.N)) - set(skip) - set(silent):
            D.deal and (m := c.h[j].stored(dealer=D.vk, ek=c.keys[j], key=D.deal["links"][j], name=name)) and D.reported(number=j, **m)
        return all(got)

    def drop(c, D, who=None):
        for j, w in c.n.show(D.refused()):
            if (who is None or j in who) and (sig := c.n.show(c.h[j].erase(ek=c.keys[j], **w))) and D.dead:
                D.erased(key=w["key"], kid=w["kid"], sig=sig)

    def clear(c, D, su): D.deal and not D.corrupt or [h.clear(name=su, by=D.vk, sig=sig) for sig in [c.n.show(D.clearance(name=su))] for h in c.h]

    def dealt(c, D, **o):
        su = D.deal_setup()
        c.give(D, su, **o), c.clear(D, su)
        return su

    def deal(c, D, su, origin=RUN, word=None, key=None, pk=None, words=True, profile=None, **o):
        out = D.deal_key(origin=origin, profile=profile or c.terms[:2], reports=c.reports(D, "setup", su), su=su, key=key, pk=pk)
        if not out:
            return None, None
        [h.expect(dealer=D.me, **(dict(terms=c.terms, origin=origin, pk=None if key is None else out[1]) | (word or {}))) for h in c.h if words]
        c.give(D, out[0], **o)
        return out

    def retire(c, who=None): [c.h[j].retire_line(ek=c.keys[j]) for j in (c.good if who is None else who)]
    def read(c, who=None): [c.h[j].read() for j in (c.good if who is None else who)]


def born(n, N, f, bad=None): return List(n, [Host(n, "h%d" % j, j >= N - (f if bad is None else bad)) for j in range(N)], f)
def strangers(A, j, digest=None, fresh=False): return List(A.n, [h if l == j else Host(A.n, "z", True) for l, h in enumerate(A.h)], A.f, [A.lines[j] if l == j and not fresh else None for l in range(A.N)], digest)
def made(n, N, f, bad=None): A = born(n, N, f, bad); su = A.setup(); return (A, su, *A.generate(su))
def shows(n, pk): return bool(pk) and n.reads(n.keys[pk])
def seen(n, pk): return n.close() and next(n.boxes[b][1] for b in n.opened if n.boxes[b][1].get("pk") == pk)      # the string of a cheater
def false_key(A): return any(r["meant"] == A.terms and shows(A.n, r["pk"]) for j in A.good for r in A.h[j].recs.values())


def copied(n, N, f, how):
    """A list with strangers comes under the digest of the true list, for a run or for an honest dealer. Hosts are given it with this digest, and then with none."""
    A = born(n, N, f, 0)
    X = strangers(A, 0, A.terms[2])
    [h.take_list(N=N, f=f, keys=X.keys) for h in X.h]
    D = X.dealer(terms=A.terms)
    X.generate(*((X.setup(), RUN) if how == "run" else (X.dealt(D), D.me)), A.terms)
    return false_key(A)


def picked(n, N, f, how):
    """The request names a set-up with strangers, or a form from a stranger, for a key generation on the list of the word."""
    A = born(n, N, f, 0)
    X = strangers(A, 0) if how == "terms" else A
    Z = A.dealer("stranger", True)
    if how == "link":
        D = A.dealer()
        Z.me = D.me
    X.generate(X.setup() if how == "terms" else A.dealt(Z), D.me if how == "link" else RUN, A.terms)
    return false_key(A)


def planted(n, N, f):
    """A cheater copies salt and dealer of the true string, on its own link."""
    A = born(n, N, f)
    su, D, Z = A.setup(), A.dealer(), A.dealer("stranger", True)
    kid, pk = A.deal(D, su, skip=[0])
    Z.begin(kid, [dict(seen(n, pk), j=0, s=Lin(0))])
    return A.hand(Z, 0) == kid


def planted_form(n, N, f):
    """The same move on a dealt form."""
    A = born(n, N, f)
    D, Z = A.dealer(), A.dealer("stranger", True)
    su = D.deal_setup()
    A.give(D, su, skip=A.good), Z.deal_setup()
    true = n.close() and next(n.boxes[b][1] for b in n.opened)
    Z.begin(su, [dict(x, dealer=true["dealer"], salt=true["salt"]) for x in Z.deal["strings"]])
    return A.hand(Z, 0) == su


def other_list(n, N, f):
    A = born(n, N, f, 0)
    X = strangers(A, 0)
    X.deal(X.dealer(), X.setup(), word=dict(terms=A.terms))
    return false_key(A)


def unsound(n, N, f, how, start=False):
    """An honest dealer is led to a form from a stranger under the true terms, or to a run on a wider list. With start the start of the deal counts."""
    A = born(n, N, f, 0)
    X = A if how == "form" else List(n, A.h + [Host(n, "z", True) for _ in range(f + 1)], f, A.lines + [None] * (f + 1))
    kid, pk = A.deal(A.dealer(), su := A.dealt(A.dealer("stranger", True)) if how == "form" else X.setup())
    return bool(kid) and (start or bool(X.batch(kid, su)) and shows(n, pk))


def unheld(n, N, f, how="old"):
    """A dealer starts on a set-up that a holder has erased. The report of this holder is old, or names another set-up."""
    A = born(n, N, f)
    su, D = A.setup(), A.dealer()
    reports = A.reports(D, "setup", su)
    A.h[1].retire(name=su), D.ask()
    if how == "name":
        reports = A.reports(D, "setup", dict.fromkeys(range(N), su) | {1: A.setup()})
    return bool(D.deal_key(origin=RUN, profile=(N, f), reports=reports, su=su))


def low(n, N, f):
    """An owner splits its key under a profile with a lower degree than the list has."""
    A = born(n, N, f)
    key = n.secret(1)[0]
    A.deal(A.dealer("owner"), A.setup(), key=key, profile=(N, f - 1))
    return n.reads(key)


def elsewhere(n, N, f):
    """The request for a batch names a form from a stranger, under the true terms."""
    A, su, kid, pk = made(n, N, f, 0)
    A.batch(kid, A.dealt(A.dealer("stranger", True)))
    return shows(n, pk)


def second_use(n, N, f):
    A, su, kid, pk = made(n, N, f, 0)
    [n.show(A.h[j].unwrap(ek=e, ct=c)) for e, c in list(n.kem) for j in A.good if A.keys[j] == e]
    return shows(n, pk)


def capped(n, N, f, how):
    A = born(n, N, f)
    for i in range(CAP + 1):
        salt = A.h[0].start(terms=A.terms, word=how != "word")
        salt and A.h[0].two(salt=salt, salts=[salt] + [b"any"] * (N - 1))
        how == "restart" and A.h[0].restart()
    return not A.setup() if how == "word" else n.toward[A.keys[0], A.keys[1]] > CAP


def crossed(n, N, f, how):
    """An approval for another list or key serves the true share: by the name, by the public key beside an impostor, or after one."""
    A = born(n, N, f)
    su, X = A.setup(), List(n, A.h, f - 1, A.lines) if how == "lower" else A if how == "key" else strangers(A, 0)
    kid, pk = A.generate(su, hold=[0] if how == "after" else [])
    false = kid if how in ("name", "lower", "key") else X.generate(sx := X.setup(), pk=pk)[0]
    A.h[0].approve(kid=false, pk=A.generate(su)[1] if how == "key" else pk, terms=X.terms, msg="m")
    if how == "after":
        A.h[0].retire(name=sx), A.h[0].passed(salt=A.open[0], pk=pk)
    salts = A.batch(kid)
    return bool(salts and A.h[0].release(salt=salts[0], msg="m"))


def link(n, N, f, how):
    """A string of an honest dealer goes to a stranger at an honest number."""
    A = born(n, N, f)
    su, D, z = A.setup(), A.dealer(), Host(n, "z", True)
    ek, vk, _ = z.draw()
    if how == "new":
        A.deal(D, su, skip=[N - 1]), A.drop(D), D.new_link(number=0, key=vk, word=False)
    kid, pk = A.deal(D, su, skip=[0])
    if how in ("inside", "kept"):      # holder 0 retires with no string, and its machine falls
        A.retire([0]), A.read([0])
        how == "inside" and D.new_link(number=0, key=A.h[0].relink(A.keys[0]), word=True)
    if how == "silent":      # holder 0 has its string and retires before its report, and its machine falls
        A.deal(D := A.dealer("second"), su, silent=[0]), A.retire([0]), A.read([0])
        pk = D.deal["strings"][0]["pk"]
    A.hand(D, 0, (z, ek) if how in ("new", "hello") else None, True)
    return shows(n, pk)


def two_lines(n, N, f, fall=False):
    """The string for one line of a host comes under the key of a link of its other line."""
    A = born(n, N, f)
    su, D, (ek, vk, _) = A.setup(), A.dealer(), A.h[0].draw()
    D.new_link(number=0, key=vk, word=True)
    kid, pk = A.deal(D, su, skip=[0])
    fall and (A.retire([0]), A.read([0]))
    A.hand(D, 0, (A.h[0], ek)), A.batch(kid)
    return shows(n, pk)


def stalled(n, N, f, how):
    """A new key of a link inside an open deal, or a held string of a dropped split. The holder gets no share."""
    A = born(n, N, f)
    su, O, key = A.setup(), A.dealer("owner"), n.secret(1)[0]
    kid, pk = A.deal(O, su, key=key, skip=[0])
    if how == "relink":
        A.h[0].relink(A.keys[0])
        return not A.hand(O, 0)
    held = A.hand(O, 0, hold=True)
    A.drop(O), A.h[0].take(**held)
    return A.deal(O, su, key=key)[0] not in A.h[0].recs


def hasty(n, N, f):
    """Nobody cheats. The word to erase comes late to holder 0, and the owner starts its next split as soon as it may."""
    A = born(n, N, f, 0)
    su, O, key = A.setup(), A.dealer("owner"), n.secret(1)[0]
    A.deal(O, su, key=key, skip=[N - 1])
    words = O.refused()
    give = lambda who: [O.erased(key=w["key"], kid=w["kid"], sig=A.h[j].erase(ek=A.keys[j], **w)) for j, w in words if j in who]
    give(range(1, N))
    kid = A.deal(O, su, key=key)[0]
    give([0])
    kid = kid or A.deal(O, su, key=key)[0]
    O.deal and A.hand(O, 0)
    return kid not in A.h[0].recs


def early(n, N, f, how):
    """Machines are read before they draw their lines, which is free. A forged report serves a taker, or ends a deal."""
    hosts = [Host(n, "h%d" % j, j >= N - f) for j in range(N)]
    n.show([h.lasting for h in hosts])
    A = List(n, hosts, f)
    su, D, T = A.setup(), A.dealer(), A.taker()
    if how == "take":
        A.generate(su)
        return T.take(pk=b"pk", reports=[(j, lie(A, T, h.lasting[0], j)) for T.q in [T.ask()] for j, h in enumerate(hosts)])
    kid, pk = A.deal(D, su, skip=[0])
    guess = handed(kid, dict(seen(n, pk), j=0, s=Lin(0)))      # holder 0 got no string, and the view does not fix its point
    D.reported(number=0, digest=guess, sig=n.sign(hosts[0].lasting[0], "stored", D.vk, hosts[0].lasting[1], kid, guess))
    if D.deal:
        return False
    D.read(), D.begin(kid, [dict(seen(n, pk), j=0, s=Lin(0))])
    return A.hand(D, 0) == kid


def lie(A, T, sk, j):
    b = dict(su=b"su", terms=A.terms, origin=RUN, kid=b"kid", tr=H("tr", b"pk"), shares=RUN)
    return dict(body=b, nonce=T.q["nonce"], sig=A.n.sign(sk, "report", "key", j, b, T.q["nonce"], T.name))


def redealt(n, N, f, how):
    """A dealer falls late with its key and deals again, on new words or on words that still stand."""
    A = born(n, N, f)
    su, D = A.setup(), A.dealer()
    A.deal(D, su), D.read()
    kid, pk = A.deal(D, su, words=how == "taker")
    T = A.taker(shares=D.me)
    T.live = False
    return T.take(pk=pk, reports=A.reports(T, "key", kid)) and shows(n, pk)


def reopened(n, N, f):
    """A handing opens after the retirement, and a held report then ends the deal."""
    A = born(n, N, f)
    su, D = A.setup(), A.dealer()
    kid, pk = A.deal(D, su, silent=[0])
    m = A.h[0].stored(dealer=D.vk, ek=A.keys[0], key=A.links[0], name=kid)
    A.h[0].retire(name=su), A.hand(D, 0, hold=True), D.reported(number=0, **m), A.h[0].timeout(), A.read([0])
    return not D.deal and shows(n, pk)


def late_link(n, N, f):
    """Holder 0 retires, falls free and gives a dealer of set-ups a new key of a link. A second dealer, with the old key in its list, deals a key on the new set-up."""
    A = born(n, N, f)
    E, D = A.dealer("first"), A.dealer()
    A.retire([0]), A.read([0]), E.new_link(number=0, key=A.h[0].relink(A.keys[0]), word=True)
    kid, pk = A.deal(D, su := A.dealt(E), E.me)
    return bool(kid) and bool(A.batch(kid, su)) and shows(n, pk)


def held_form(n, N, f):
    """Holder 0 retires while the string of a dealt form is held back. After the fall the adversary plays its number."""
    A = born(n, N, f)
    D = A.dealer()
    su = A.dealt(D, skip=[0])
    held = A.hand(D, 0, hold=True)
    A.retire([0]), A.read([0]), A.h[0].take(**held)
    A.good = A.good[1:]
    A.generate(su, D.me)
    return false_key(A)


def held_share(n, N, f):
    """Holder 0 retires from the set-up, a handing of an import opens and its string is held back. The split is dropped, holder 0 reports the erasure and leaves its line, and the machine falls."""
    A = born(n, N, f)
    su, O, key = A.setup(), A.dealer("owner"), n.secret(1)[0]
    A.deal(O, su, key=key, skip=[0])
    A.h[0].retire(name=su), A.hand(O, 0, hold=True), A.drop(O), A.retire([0]), A.read([0])
    return n.reads(key)


def unpaired(n, N, f):
    """(D1) fails: the list of an honest dealer of a set-up holds the link of a stranger at an honest number."""
    A, z = born(n, N, f), Host(n, "z", True)
    (ek, vk, _), D = z.draw(), A.dealer()
    D.new_link(number=0, key=vk, word=True)
    su, z.lists[A.terms] = D.deal_setup(), dict(keys=A.keys, j=0, ek=ek)
    A.hand(D, 0, (z, ek)), A.give(D, su, skip=[0]), D.reported(number=0, **z.stored(dealer=D.vk, ek=ek, key=vk, name=su))
    A.h[0], A.good = z, A.good[1:]
    A.clear(D, su)
    kid, pk = A.generate(su, D.me)
    T = A.taker(su=D.me)
    return false_key(A) and len(reports := A.reports(T, "key", kid)) == N and not T.take(pk=pk, reports=reports)


def late(n, N, f, how, dealt=False):
    """All honest holders retire, and their machines fall. One that keeps its line falls alone, which is free once the deal has ended."""
    A = born(n, N, f)
    su, D = A.setup(), A.dealer()
    kid, pk = A.deal(D, su, skip=[0] if how == "twice" else []) if dealt else A.generate(su, hold=[0] if how == "open" else [])
    how == "twice" and (A.hand(D, 0, hold=True), A.give(D, kid, skip=range(1, N)))      # one handing stays open
    A.batch(kid)
    for j in A.good if how in ("alone", "twice") and not D.deal else ():
        m = World.__new__(World)
        m.__dict__ = dict(n.__dict__, known=set(n.known), forms=list(n.forms), opened=set(n.opened))
        A.h[j].retire(name=su), m.show([A.h[j].lines, A.h[j].forms, A.h[j].recs, kept(A.h[j])])
        if m.reads(n.keys[pk]):
            return True
    A.retire(), A.read()
    return shows(n, pk)


def kept(h): return [h.procs, h.gens, h.hands, h.spare]


def again(n, N, f, how):
    """The dealer of a key falls after all reports, and deals a false share under the true name."""
    A = born(n, N, f)
    E, D = A.dealer("first"), A.dealer()
    su = A.dealt(E, silent=[0]) if how == "name" else A.setup()
    kid, pk = A.deal(D, su, E.me if how == "name" else RUN)
    D.read(), D.begin(kid, []), A.drop(D, [0]), A.h[0].expect(dealer=D.me, terms=A.terms, origin=E.me if how == "name" else RUN, pk=None)
    if how == "name":
        A.h[0].retire(name=su), A.hand(E, 0)
    D.begin(kid, [dict(seen(n, pk), j=0, s=Lin(0))])
    return A.hand(D, 0) == kid and kid in A.h[0].recs


def taken(n, N, f, how):
    """A party with no share takes a key from reports."""
    A = born(n, N, f)
    T, z, c = A.taker(), [Host(n, "z", True) for _ in range(N)], A.h[-1]
    if how in ("repeat", "keys", "retired"):
        if how == "retired":
            A.generate(A.setup()), A.retire(), A.read()
            T.live = False
        T.q = T.ask()
        who = [(N - 1, c.lasting[0])] * N if how == "repeat" else list(enumerate([h.lasting[0] for h in z] if how == "keys" else [h.lines[k]["rsk"] for h, k in zip(A.h, A.keys)]))
        return T.take(pk=b"pk", reports=[(j, lie(A, T, sk, j)) for j, sk in who], keys=[h.lasting[1] for h in z] if how == "keys" else A.rvk)
    if how == "tr":
        return T.take(pk=b"pk", reports=A.reports(T, "key", A.generate(A.setup())[0]))
    if how == "mixed":
        su, D, key = A.setup(), A.dealer(), n.secret(1)[0]
        first, pk = A.deal(D, su, key=key, skip=[N - 1])
        A.drop(D, range(1, N))
        second = A.deal(D, su, key=key)[0]
        T.shares = D.me
        return T.take(pk=pk, reports=A.reports(T, "key", dict.fromkeys(range(N), second) | {0: first}))
    X = dict(wider=lambda: List(n, A.h + z[:f + 1], f, A.lines + [None] * (f + 1)), lower=lambda: List(n, A.h, f - 1, A.lines), other=lambda: List(n, A.h, f, A.lines[:-1] + [None])).get(how, lambda: A)()
    Z = A.dealer("stranger", True)
    kid, pk = X.generate(A.dealt(Z), Z.me) if how == "form" else A.deal(Z, A.setup()) if how == "shares" else X.generate(X.setup())
    return T.take(pk=pk, reports=A.reports(T, "key", kid)) and (how == "other" or shows(n, pk))


def vouched(A, kid, su, who=None, name=None):
    """The MACs of all holders. A cheater forms its own on any name."""
    mine = lambda h, j: {l: h.vouches(h.forms[h.recs[kid]["su"]], kid, j, l, su, h.recs[kid]["moves"]) for l in range(A.N) if l != j}
    return A.n.show({j: mine(A.h[j], j) if A.h[j].corrupt else A.h[j].vouch(kid=kid, name=su) for j in (range(A.N) if who is None else who)})


def marks(A, kid, su, macs, who=None, **o): return [A.h[j].mark(kid=kid, name=su, macs={l: m[j] for l, m in macs.items() if m and j in m}, **o) for j in (A.good if who is None else who)]
def signed(A, kid, su, who=None): return A.n.show({j: x for j in (range(A.N) if who is None else who) if (x := A.h[j].marked(kid=kid, name=su))})


def turn(A, kid, su, j, reports=None):
    """A switch on a free word, or on the word of an honest operator, who tests the reports under the keys of the list A."""
    r = A.h[j].recs.get(kid)
    ok = r and (reports is None or A.taker().ready(kid=kid, old=r["su"], name=su, moves=r["moves"], reports=reports))
    return bool(A.h[j].switch(kid=kid, name=su, word=dict(moves=r["moves"], reports=reports) if ok else None))


def moved(A, kid, su, who=None, macs=None, free=True, **o):
    marks(A, kid, su, macs or vouched(A, kid, su), who, **o)
    reports = None if free else signed(A, kid, su)
    return [turn(A, kid, su, j, reports) for j in (A.good if who is None else who)]


def apart(n, N, f, how):
    """Holders are led, one by one, to runs on new keys with strangers at all other numbers."""
    A, su, kid, pk = made(n, N, f, f if how == "few" else 0)
    good = how == "name" and vouched(A, kid, List(n, A.h, f).setup())
    for j in range(1 if how == "few" else f + 1):
        X = strangers(A, j, fresh=True)
        sx = X.setup()
        own = vouched(A, kid, sx, [j] + list(range(N - f, N)) * (how == "few"))
        macs = dict(ends=lambda: {l: {j: m} for l, m in own[j].items()}, name=lambda: good, few=lambda: own, old=lambda: {l: {j: X.h[l].vouches(X.h[l].forms[sx], kid, l, j, sx, 0)} for l in range(N) if l != j})[how]()
        moved(A, kid, sx, [j], macs, **({"old": sx} if how == "old" else {}))
        X.batch(kid, sx)
    return shows(n, pk)


def together(n, N, f, how):
    """All holders are led to one set-up that cheaters can read."""
    A, su, kid, pk = made(n, N, f)
    X = List(n, A.h + [Host(n, "z", True) for _ in range(2 * (how == "wider"))], f - (how == "lower"))
    sx = X.dealt(X.dealer("stranger", True)) if how == "dealt" else X.setup()
    moved(A, kid, sx), X.batch(kid, sx)
    return shows(n, pk)


def shifted(n, N, f, how="vouch"):
    """A stranger stands at the number of an honest holder m, which stands at the number of a cheater."""
    A, su, kid, pk = made(n, N, f)
    m = N - f - 1
    old, X = A.batch(kid), List(n, A.h[:m] + [Host(n, "z", True)] + A.h[m + 1:-1] + [A.h[m]], f)
    sx = X.setup()
    moved(A, kid, sx), X.batch(kid, sx, range(N - 1))
    A.h[m].approve(kid=kid, pk=pk, terms=A.terms, msg="m")
    tag = A.h[m].recs[kid]["own"]
    n.show(A.h[m].release(salt=old[m], msg="m", tag=tag if n.reads(tag) else Lin(1)))
    return shows(n, pk)


def split(n, N, f, how):
    """Operators are honest. Holder 0 switches, cheaters then fall silent, and all honest holders try to follow. The key is lost if no batch among them passes."""
    A, su, kid, pk = made(n, N, f)
    X, Y = List(n, A.h, f), List(n, A.h, f)
    sx, sy = X.setup(), Y.setup()
    if how in ("back", "stale"):      # a move and a move back leave old reports and words
        marks(A, kid, sx, vouched(A, kid, sx), range(N))
        old = signed(A, kid, sx)
        [turn(A, kid, sx, j, old) for j in range(N)], moved(X, kid, su, range(N), free=False)
    mx, my = vouched(A, kid, sx), vouched(A, kid, sy)
    if how in ("held", "back", "stale"):      # a cheater gives its MAC to holder 0 alone
        mx[N - 1] = {0: mx[N - 1][0]}
    marks(A, kid, sx, mx), how == "two" and marks(A, kid, sy, my)
    rx, ry = old if how == "back" else signed(A, kid, sx), signed(A, kid, sy)
    how == "retire" and A.h[1].retire(name=sx)
    first = A.h[0].switch(kid=kid, name=sx, word=dict(moves=0, reports=old)) if how == "stale" else turn(A, kid, sx, 0, rx)
    how == "two" and turn(A, kid, sy, 1, ry)
    [h.restart() for h in A.h]
    for j in A.good[1:]:
        for s in list(A.h[j].recs[kid]["marks"]):
            [turn(A, kid, s, j, p) for p in [A.h[l].hand_on(kid=kid) for l in A.good] + [signed(A, kid, s, A.good)] if p and A.h[j].recs[kid]["marks"]]
    return first and not A.batch(kid, among=A.good)


def barred(n, N, f, how="back"):
    """Nobody cheats. Old MACs mark a form that another holder has erased. They come from a move of this key before a move back, or from a move of another key on its set-up."""
    A, su, kid, pk = made(n, N, f, 0)
    X, k = List(n, A.h, f), kid if how == "back" else A.generate(su)[0]
    old = vouched(A, k, sx := X.setup())
    assert all(moved(A, k, sx, range(N), old, False)) and all(moved(X, k, su if how == "back" else List(n, A.h, f).setup(), range(N), free=False))
    X.retire([1]), A.h[0].vouch(kid=kid, name=sx), marks(A, kid, sx, old, [0])
    return not any(moved(A, kid, List(n, A.h, f).setup(), range(N), free=False))


def unvouched(n, N, f):
    """Nobody cheats. The operator of holder 0 gives no word for a set-up, the others vouch for it, and one of them erases it when this move fails."""
    A, su, kid, pk = made(n, N, f, 0)
    X = List(n, A.h, f)
    marks(A, kid, sx := X.setup(), vouched(A, kid, sx, range(1, N)), [0]), X.retire([1])
    return not any(moved(A, kid, List(n, A.h, f).setup(), range(N), free=False))


def misfit(n, N, f, how):
    """Nobody cheats. All holders mark a set-up of other sizes, to which no record can switch."""
    A, su, kid, pk = made(n, N, f, 0)
    X = List(n, A.h + [Host(n, "y") for _ in range(2 * (how == "wider"))], f - (how == "lower"))
    moved(A, kid, X.setup(), range(N), free=False)
    return not any(moved(A, kid, List(n, A.h, f).setup(), range(N), free=False))


def twice(n, N, f):
    """A dealt key moves, holder 0 retires from the new form, and the dealer falls late."""
    A = born(n, N, f)
    su, D = A.setup(), A.dealer()
    kid, pk = A.deal(D, su)
    moved(A, kid, sx := List(n, A.h, f).setup(), range(N), free=False)
    A.h[0].retire(name=sx), A.h[0].expect(dealer=D.me, terms=A.terms, origin=RUN, pk=None), D.read(), D.begin(kid, [dict(seen(n, pk), j=0, s=Lin(0))])
    return A.hand(D, 0) == kid


def honest(N, f):
    def run(n):
        A, su, kid, pk = made(n, N, f)
        T, D, E, O, key = A.taker(), A.dealer(), A.dealer("first"), A.dealer("owner"), n.secret(1)[0]
        ok = [A.signs(kid, "a"), T.take(pk=pk, reports=A.reports(T, "key", kid))]
        sd = A.dealt(E)
        (k2, p2), (k3, p3), (k4, p4) = A.generate(sd, E.me), A.deal(D, su), A.deal(O, sd, E.me, key=key, skip=[0])
        O.new_link(number=0, key=A.h[0].relink(A.keys[0]), word=True), A.drop(O)
        k4 = A.deal(O, sd, E.me, key=key)[0]
        [h.restart() for h in A.h]
        ok += [A.signs(k, "b") for k in (k2, k3, k4)] + [D.deal is E.deal is O.deal is None]
        ok += [T.take(pk=p, reports=A.reports(T, "key", k)) for T, k, p in ((A.taker(su=E.me), k2, p2), (A.taker(shares=D.me), k3, p3), (A.taker(su=E.me, shares=O.me), k4, p4))] + [not n.refused]
        X, Z = strangers(A, 0), A.dealer("stranger", True)      # a stranger's list, and keys of strangers on the true set-up
        ok += [X.signs(X.generate(X.setup())[0], "c"), A.signs(A.deal(Z, su)[0], "d")]
        for last in (A, None):      # two moves, each with the retirement of the old lines
            last, Y = last or Y, List(n, A.h, f)
            sy = Y.setup()
            ok += [x for k in (kid, k2, k3, k4) for x in moved(last, k, sy, range(N), free=False)]
            last.retire(range(N))
            ok += [Y.signs(k, "e") for k in (kid, k2, k3, k4)]
        return all(ok) and not any(shows(n, p) for p in (pk, p2, p3, p4))
    return run


def free_falls(N, f, how, dealt): return lambda n: not late(n, N, f, how, dealt)
def sizes(play, *a, at=((3, 1), (4, 1), (5, 2)), **o): return [lambda n, N=N, f=f: play(n, N, f, *a, **o) for N, f in at]


FOUR, FIVE = ((4, 1),), ((5, 2),)
SIZES = sizes(together, "wider") + sizes(together, "lower", at=FIVE)
TABLE = (("keys apart", "keys are drawn apart: late falls give the key", sizes(late, "all")), ("setups only", "only the set-up reads the ML-KEM key: the key shows", sizes(second_use)),
         ("digest at dealer, digest test at dealer", "a dealer forms the digest, with the test of the base on it: strangers know a key of the list", sizes(copied, "dealt")), ("digest, digest test", "the same at a host", sizes(copied, "run")),
         ("word", "a word starts a set-up: strangers use up the count", sizes(capped, "word")), ("cap", "the cap on processes: it is passed", sizes(capped, "cap")),
         ("count first", "the count is raised before the salt: the same", sizes(capped, "first")), ("count on disk", "the count lies with the key: the same", sizes(capped, "restart")),
         ("dealer from link, cleared", "the dealer of a form comes from the link, with the clearance: strangers know a key of the list", sizes(picked, "link")), ("dealer from link", "the dealer of a share comes from the link: a false share under the true name", sizes(planted)), ("dealer from link", "that of a form, alone: a false form under the true name", sizes(planted_form)),
         ("gen terms", "key generation on the terms of the word: strangers know a key of the list", sizes(picked, "terms")), ("gen origin", "on the origin of the word: the same", sizes(picked, "origin")),
         ("share terms", "a share on the terms of the word: the same", sizes(other_list)),
         ("share origin, dealer origin", "both tests of the origin at a deal: the key shows", sizes(unsound, "form")), ("share origin, dealer waits", "the same with no reports", sizes(unsound, "form")),
         ("own form", "a record serves on its own form: the key shows", sizes(elsewhere)),
         ("approve key", "an approval names the public key: a forgery", sizes(crossed, "key")), ("approve profile", "it names the profile: the same", sizes(crossed, "lower", at=FIVE)), ("approve holders", "it names the holders: the same", sizes(crossed, "name")), ("by kid", "an approval goes with its record: a forgery after an impostor", sizes(crossed, "after")), ("by kid, one record", "the same beside an impostor", sizes(crossed, "beside")),
         ("erase records", "records go: late falls give the key", sizes(late, "all")), ("erase form", "the form goes: the same", sizes(late, "all")), ("erase open runs", "an open key generation goes: the same", sizes(late, "open")),
         ("erase d", "the ML-KEM seed goes: the same", sizes(late, "all")), ("erase handings, handings at erase", "keys of handings go with the line, with their end at a word to erase: an imported key shows", sizes(held_share)), ("erase handings, cleared", "the same with the clearance: strangers know a later key of the list", sizes(held_form)),
         ("handings with stake, one string", "they go with a stake, with one string for each link: one late fall gives the key", sizes(late, "twice", True)), ("erase link", "keys of links go: a dealer sends late", sizes(link, "kept")),
         ("erase coins", "the bytes of a run go: one late fall gives the key", sizes(late, "alone")), ("fresh link", "a handing under fresh keys: the same", sizes(late, "alone", True)),
         ("kid kept", "the name of an erased share stays: a false share under the true name", sizes(again, "kid")), ("names kept, cleared, one string", "a dealt name stays, with the clearance and one string for each link: the same", sizes(again, "name")),
         ("timeout, one string", "keys of a handing go at a timeout, with one string for each link: one late fall gives the key", sizes(reopened)), ("dead listed, handings at erase", "a word to erase lists its name and ends handings: a holder misses the new split", sizes(stalled, "dead")), ("old links stay", "earlier keys of links stay: an open deal stalls", sizes(stalled, "relink")), ("owner waits", "the wait of an owner: a holder misses the new split", sizes(hasty)),
         ("report key of line", "a key for reports serves one line: a stranger's key is taken after free reads", sizes(early, "take")), ("report key of line, end on link, end on digest", "the same with reports to a dealer off its link and with any digest: a false share under the true name", sizes(early, "end")),
         ("link key", "the key of a link from the list: the key shows", sizes(link, "hello")), ("link word", "a new key of a link by a word: the same", sizes(link, "new")), ("links fixed", "a deal keeps its keys of links: the same, after a free fall", sizes(link, "inside")),
         ("one string, erase link", "one string for each link, with the erasure of keys of links: the same", sizes(link, "silent")),
         ("profile fits", "the profile of a split fits the list: the key shows", sizes(low, at=FIVE)), ("nonce", "the own nonce: a deal starts on an erased set-up", sizes(unheld)),
         ("one name", "one name at a dealer: the same", sizes(unheld, "name")), ("dealer waits", "the reports at a dealer: the same", sizes(unheld)),
         ("dealer origin", "the origin there: a deal starts on a set-up that strangers read", sizes(unsound, "form", True)), ("dealer terms", "the terms there: the same", sizes(unsound, "wider", True)),
         ("each number", "one report for each number: a stranger's key is taken", sizes(taken, "repeat")), ("report keys", "keys for reports from the list: the same", sizes(taken, "keys")),
         ("live", "no report after a retirement: the same", sizes(taken, "retired")), ("live", "none after the fall of a dealer: the same", sizes(redealt, "taker")), ("live, word once", "the same on words that stand", sizes(redealt, "word")), ("tr", "tr is formed: the same", sizes(taken, "tr")), ("holders, profile", "holders and profile: the same", sizes(taken, "wider")), ("profile", "the profile: the same", sizes(taken, "lower", at=FIVE)),
         ("setup origin", "the origin of the set-up: the same", sizes(taken, "form")), ("shares origin", "the origin of the shares: the same", sizes(taken, "shares")), ("holders", "the holders: a key of another list is taken", sizes(taken, "other")), ("one name, owner waits", "one name, with the wait of an owner for reports of erasure: a key on two splits is taken", sizes(taken, "mixed")),
         ("vouch origin", "a vouch for a run only: the key shows", sizes(together, "dealt")), ("vouch sizes, sizes fit", "for the old sizes, with the test of the base on sizes: the same", SIZES), ("vouch number", "for the old number: the same", sizes(shifted, at=FOUR + ((6, 2),))),
         ("ends in MAC", "the MAC names its ends: the same", sizes(apart, "ends")), ("name in MAC", "it names the set-up: the same", sizes(apart, "name")), ("old keys", "its keys are formed: the same", sizes(apart, "old")), ("all vouch", "MACs of all others: the same", sizes(apart, "few")),
         ("one mark", "one mark: the key is lost", sizes(split, "two", at=FOUR)), ("mark on disk", "the mark is stored: the same", sizes(split, "restart", at=FOUR)), ("switch word", "reports before a switch: the same", sizes(split, "held", at=FOUR)),
         ("hand on", "reports are handed on: the same", sizes(split, "some", at=FOUR)), ("moves in report", "they name the number of switches: the same", sizes(split, "back", at=FOUR)), ("moves in word", "so does the word: the same", sizes(split, "stale", at=FOUR)), ("moves in MAC", "so does the MAC: no further move", sizes(barred)), ("kid in MAC", "it names kid: the same", sizes(barred, "kid")), ("noted", "the note at a mark: the same", sizes(unvouched)), ("vouch sizes", "the old sizes in a vouch, alone: the same", sizes(misfit, "wider") + sizes(misfit, "lower", at=FIVE)),
         ("kid with each form", "the name stays with each form: a false share under the true name", sizes(twice)), ("marked form stays", "a marked form stays: the key is lost", sizes(split, "retire", at=FOUR)))
IDLE = (("digest", "the forming of the digest at a host alone", sizes(copied, "run") + sizes(copied, "dealt")), ("digest test", "the test on it there alone", sizes(copied, "run")),
        ("digest at dealer", "the forming at a dealer alone", sizes(copied, "dealt")), ("digest test at dealer", "the test there alone", sizes(copied, "dealt")),
        ("link of line", "the line of a link at the host", sizes(two_lines)), ("share origin", "the origin at a share alone", sizes(unsound, "form")),
        ("one record", "one record for a public key alone", sizes(crossed, "beside")), ("word once", "one string for a word alone", sizes(redealt, "word")),
        ("end on link", "the link of a report alone", sizes(early, "end")), ("end on digest", "its digest alone", sizes(early, "end")), ("end on link, end on digest", "both", sizes(early, "end")), ("report key of line, end on link", "the link, with the key for reports", sizes(early, "end")),
        ("dead listed", "the listing at a word to erase alone", sizes(stalled, "dead")), ("handings at erase", "the end of handings there alone", sizes(stalled, "dead") + sizes(held_share)), ("sizes fit", "the test of the base on sizes alone", SIZES),
        ("one string", "one string for each link alone", sizes(link, "silent") + sizes(late, "twice", True) + sizes(reopened) + sizes(again, "name")),
        ("handings with stake", "the end of handings with a stake alone", sizes(late, "twice", True)), ("erase handings", "their end with a line alone", sizes(held_share) + sizes(held_form)), ("timeout", "their end at a timeout alone", sizes(reopened)),
        ("cleared", "the clearance alone", sizes(picked, "link") + sizes(held_form) + sizes(again, "name")), ("names kept", "a dealt name stays, alone", sizes(again, "name")),
        ("one name", "one name at a taker alone", sizes(taken, "mixed")))

good = []
def check(text, ok): print("%s  %s" % ("ok  " if ok else "FAIL", text), flush=True); good.append(ok)
if __name__ == "__main__":
    check("without (D1) at a dealer strangers know a key of a fit list, so the premise is needed, and a taker refuses the report of the stranger", all(p(World(0)) for p in sizes(unpaired)))
    check("with a key of a link from another line of the machine a free fall gives the key, so this part is needed too", all(p(World(0)) for p in sizes(two_lines, True)))
    check("a key of a link from a fallen machine gives the keys on a later dealt set-up, so its line counts for them", all(p(World(0)) for p in sizes(late_link)))
    controls(check, TABLE, IDLE, [honest(N, f) for N, f in ((3, 1), (4, 1), (5, 2))] + [free_falls(N, f, *d) for N, f in ((3, 1), (4, 1), (5, 2)) for d in (("alone", False), ("alone", True))], World)
    less = [(r, x) for r, _, plays in TABLE if ", " in r for x in r.split(", ") if any(p(World(i, set(r.split(", ")) - {x})) for i, p in enumerate(plays))]
    check("each row of several rules fails if one of them is kept%s" % "".join(" [%s: %s]" % x for x in less), not less)
    print("%d plays in %d rows that work, and %d plays in %d idle rows" % (sum(len(r[2]) for r in TABLE), len(TABLE), sum(len(r[2]) for r in IDLE), len(IDLE)))
    sys.exit(0 if all(good) else 1)
