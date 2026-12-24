"""An import on seeds (proofs/second-committees-seeds.md): holders and an owner that take messages, and plays for most tested rows of Tables 5a and 5b.

Run:  python3 import_words_inputs.py   (about a minute)

The parties are in _import_words_parties.py. Lists have 3, 4 or 5 holders, with 3, 3 or 5 online (6 with 5 in two plays), and the last f cheat unless a play says that none does.
The network sees all messages and may hold, repeat or change them. A play on progress ends with an honest network, or makes its move in each round of the honest course, with no cheater that refuses and an operator who drops each split that is stuck.
Three rows end with a release beside a cheater that holds the string of another number. What such a run gives on the crates is played in code/experiments/attacks-nunatak/tests/cores_swapped.rs and code/experiments/attacks-yedoma/tests/swapped.rs.
"""
import sys
from itertools import combinations

from _import_words_parties import *


class Land(World):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.points, n.signed = {}, set()


class List:
    def __init__(c, n, hosts, f):
        c.n, c.h, c.f, c.N, c.T = n, hosts, f, len(hosts), 2 * f + 1
        lines = [h.draw() for h in hosts]
        c.ek, c.links, c.keys = [x[0] for x in lines], {j: x[1] for j, x in enumerate(lines)}, {j: x[2] for j, x in enumerate(lines)}
        c.terms, c.su, seeds = (c.N, f, H("holders", c.ek)), n.rng.bytes(32), {U: n.rng.bytes(32) for U in combinations(range(c.N), f)}
        pairs = {U: n.rng.bytes(32) for U in combinations(range(c.N), 2)}
        for j, h in enumerate(hosts):
            h.forms[c.su] = dict(terms=c.terms, j=j, ek=c.ek[j], seeds={U: k for U, k in seeds.items() if j not in U}, pair={sum(U) - j: k for U, k in pairs.items() if j in U})
            n.show(h.forms[c.su] if h.corrupt else None)
        c.good, c.bad = [j for j, h in enumerate(hosts) if not h.corrupt], [j for j, h in enumerate(hosts) if h.corrupt]

    def give(c, O, swap=None, **o):
        links = dict(c.links)
        if swap:
            links[swap[0]], links[swap[1]] = links[swap[1]], links[swap[0]]
        O.give(terms=c.terms, su=c.su, ek=c.ek, links=links, keys=c.keys, **o)

    def expect(c, O, who=None): [c.h[j].expect(owner=O.me, terms=c.terms, pk=O.pk) for j in (range(c.N) if who is None else who)]

    def start(c, O, words=True):
        if (kid := O.start(terms=c.terms)) and words:
            c.expect(O)
        return kid

    def string(c, O, j, key=None):
        """The owner's message for the machine at j. The network tries each number."""
        if not (hello := c.n.show(c.h[j].hello(owner=O.vk, key=key or c.links[j]))):
            return None
        for number in range(c.N):
            if m := c.n.show(O.send(number=number, **hello)):
                return m
        c.h[j].timeout(e=hello["e"])

    def take(c, j, m):
        out = c.n.show(c.h[j].take(**m))
        if c.h[j].corrupt:      # a cheater reads its string
            c.n.tell(*c.n.close())
        return out

    def again(c, O, j):
        """An ask with no string, on a marked link of the machine at j."""
        for number in range(c.N):
            if (m := c.n.show(O.again(number=number))) and any(m["key"] in x["links"] for x in c.h[j].lines.values()):
                return c.n.show(c.h[j].asked(**m))

    def hand(c, O, who=None, tell=True):
        out = {j: c.take(j, m) if m else c.again(O, j) for j in (range(c.N) if who is None else who) for m in [c.string(O, j)]}
        [O.hear(**a) for a in out.values() if a and tell]
        return out

    def words(c, O, kid, who=None, tell=True, hold=False):
        w = c.n.show(O.words(kid=kid)) or {}
        return w if hold else c.deliver(O, w, who, tell)

    def deliver(c, O, w, who=None, tell=True, **change):
        out = [c.n.show(h.erase(**m | change)) for j, h in enumerate(c.h) if who is None or j in who for k, m in w.items() if any(k in x["links"] for x in h.lines.values())]
        [O.hear(**a) for a in out if a and tell]
        return out

    def clear(c, O, who=None): [c.words(O, k, who) for k in list(O.disk["splits"]) if O.gone(k)]

    def sign(c, O, kid, msg, among):
        ct = c.n.rng.bytes(32)
        [c.h[j].approve(kid=kid, msg=msg) for j in among[:c.f + 1]]
        [c.h[j].join(kid=kid, msg=msg, ct=ct, approver=i <= c.f) for i, j in enumerate(among)]
        if all(x is not None for x in c.n.show([c.h[j].release(kid=kid, ct=ct) for j in among])) and fits(c.n.points[ct], O.key, c.f):
            c.n.signed.add((O.pk, msg, ct))
        return ct

    def released(c, O, j, kid, msg, ct): return c.n.show(c.h[j].released(by=O.vk, key=c.links[j], kid=kid, ct=ct, sig=(c.n.show(O.request(msg=msg, ct=ct)) or {}).get(c.links[j])))

    def trials(c, O, kid, who=None, skip=()):
        """Sets of T in turn sign one trial, and the named holders give their words."""
        (msg, shown), ring = O.trial() or (None, {}), [j for j in range(c.N) if j not in skip]
        [c.h[j].tried(**m) for j, m in c.n.show(shown).items()]
        for i in range(len(ring) - c.T + 1) if msg else ():
            ct = c.sign(O, kid, msg, ring[i:i + c.T])
            for j in ring[i:i + c.T] if who is None else who:
                (w := c.released(O, j, kid, msg, ct)) and O.count(msg=msg, ct=ct, word=w)
        return msg and (msg, ct)

    def ready(c, O, **o):
        kid = c.start(O)
        c.hand(O), c.trials(O, kid, **o)
        return kid

    def run(c, O, between=lambda kid: None, after=lambda kid: None, drop=True):
        """The honest course from any state, up to the cap. The operator drops each split that is stuck, unless drop is False. True if the owner ends."""
        for _ in range(CAP + 2):
            if O.waits(c.terms):
                c.ask(O)
            c.clear(O)
            if kid := O.live() or c.start(O):
                c.expect(O), between(kid), c.hand(O), after(kid), c.trials(O, kid)
                if end(O):
                    return True
                if drop and O.live():
                    O.drop(kid=O.live())
        return False

    def ask(c, O, who=None, tell=True):
        O.ask()
        out = [c.n.show(c.h[j].question(**O.asks(c.links[j]))) for j in (range(c.N) if who is None else who)]
        [O.hear(**a) for a in out if tell]
        return out

    def refuse(c, O, kid, j=None): O.hear(**c.h[c.N - 1 if j is None else j].say("refuse", c.links[c.N - 1 if j is None else j], O.vk, kid))

    def signs(c, O, among=None):
        """True if some set of T of these can still sign."""
        for S in combinations(range(c.N) if among is None else among, c.T):
            for kid in c.h[S[0]].recs:
                r = {j: c.h[j].recs.get(kid) for j in S}
                if all(x and x["su"] in c.h[j].forms for j, x in r.items()) and fits({j: x["s"] for j, x in r.items()}, O.key, c.f):
                    return True
        return False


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


def end(O): return bool(O.finish() or O.tested and O.finish())
def born(n, N, f, bad=None, **o): A = List(n, [Holder(n, "h%d" % j, j >= N - (f if bad is None else bad)) for j in range(N)], f); O = Owner(n, "owner", **o); A.give(O); return A, O
def moved(A, O, out):
    """A new list, on new lines, with new machines at these numbers."""
    B = List(A.n, [Holder(A.n, "new%d" % j) if j in out else h for j, h in enumerate(A.h)], A.f)
    B.give(O)
    return B
def lost(A, O, among=None): return O.disk["key"] is None and not O.copies and not A.signs(O, among)
def shows(O): return O.net.reads(O.key)
def beside(A): return any(A.N - 1 in who and ct in A.h[j].said for (_, ct), who in A.n.joined.items() for j in A.good)      # an honest holder released in a run with the last cheater
def stalls(A, O): return not A.run(O, drop=False) and A.run(O)      # no end until the operator drops the split
def spent(A, O, *a, **o): return not A.run(O, *a, **o) and O.disk["count"] >= CAP      # no end, and the cap is used up
def stranger(A, **o): Z = Owner(A.n, "stranger", True, **o); A.give(Z); return Z
def done(n, N, f, bad=None, **o): A, O = born(n, N, f, bad, **o); kid = A.ready(O); return A, O, kid, end(O)


def foreign(n, N, f, how):
    """A word on the true name after the end, from a stranger, from a thief of the owner's disk after the end, or from a thief of the disk of a second owner before it."""
    A, O = born(n, N, f)
    Z, P = stranger(A), Owner(n, "second", beside=O)
    steal = lambda X: (X.read(), Z.disk.update(lsk=X.disk["lsk"]), setattr(Z, "vk", X.vk))
    kid = A.ready(O)
    how == "same" and steal(P), end(O), how == "thief" and steal(O)
    A.words(Z, kid, tell=False)
    return lost(A, O)


def barred(n, N, f):
    """Nobody cheats. A stranger reads the name in a report and sends its word ahead of the string."""
    A, O = born(n, N, f, 0)
    Z = stranger(A)
    return not A.run(O, lambda kid: (A.hand(O, [1]), A.words(Z, A.h[1].question(**Z.asks(A.links[1], O.pk))["m"][1]["kid"], [0], False)))


def stays(n, N, f, how):
    """The cheaters refuse and leave. One holder that stayed is read once the new split has started, or after the end. In the play "late" they stay, and an old string comes late."""
    A, O = born(n, N, f)
    kid = A.start(O)
    A.hand(O, A.bad)
    held = A.string(O, 0) if how in ("flight", "late") else A.hand(O, [0])
    A.refuse(O, kid)
    B = A if how == "late" else moved(A, O, A.bad)
    if how != "unsent":
        B.deliver(O, {k: m for k, m in B.words(O, kid, hold=True).items() if k in B.links.values()})
    if how == "crash":
        A.h[0].restart()
    if how == "late":
        B.start(O), A.take(0, held), B.expect(O), B.hand(O)
        return O.started == 2 and not O.live()
    if not (new := B.start(O)):      # the network holds all further words
        return False
    if how in ("memory", "flight"):
        B.hand(O), B.trials(O, new)
        if not end(O):
            return False
    A.h[0].read()
    return shows(O)


def unheard(n, N, f, how):
    """Nobody cheats. A split is dropped, and one report of an erasure is lost, or one holder never got its string, or has left."""
    A, O = born(n, N, f, 0)
    kid = A.start(O)
    A.hand(O, range(1, N) if how == "never" else None), O.drop(kid=O.live())
    if how == "repeat":
        A.words(O, kid, tell=False)
    return not (moved(A, O, [0]) if how == "left" else A).run(O)


def replayed(n, N, f):
    A, O = born(n, N, f)
    kid = A.start(O)
    A.hand(O), A.refuse(O, kid)
    w = A.words(O, kid, hold=True)
    A.run(O)
    A.deliver(O, w, tell=False, kid=list(O.disk["splits"])[-1])
    return lost(A, O)


def unsure(n, N, f):
    A, O = born(n, N, f)
    A.ready(O)
    [h.restart() for h in A.h]
    return end(O) and lost(A, O)


def faulty(n, N, f, how):
    """One point is wrong under true digests, or one share is lost, at an honest holder."""
    A, O = born(n, N, f)
    if how == "old":
        kid = A.start(O)
        A.hand(O)
        msg, ct = A.trials(O, kid)
        A.refuse(O, kid), A.clear(O)
    O.fault = None if how in ("crash", "gone") else 0
    kid = A.start(O)
    out = A.hand(O, tell=how != "gone")
    if how == "crash":
        A.h[0].restart()
    if how == "gone":
        del A.h[0].recs[kid], A.h[0].procs[kid]
        A.hand(O)
    if how == "old":
        [A.h[j].tried(**m) for j, m in (O.trial() or (0, {}))[1].items()]
        [(w := A.released(O, j, kid, msg, ct)) and O.count(msg=msg, ct=ct, word=w) for j in range(N)]
    else:
        A.trials(O, kid, **(dict(who=range(N), skip=[0]) if how == "absent" else {}))
    return end(O) and lost(A, O, A.good if how == "absent" else None)


def other_run(n, N, f):
    """The point of holder 0 is wrong. Its true word on a run that gave no signature is counted for a run without it."""
    A, O = born(n, N, f)
    O.fault = 0
    kid = A.start(O)
    A.hand(O)
    msg, shown = O.trial()
    [A.h[j].tried(**m) for j, m in shown.items()]
    a, b = A.sign(O, kid, msg, list(range(A.T))), A.sign(O, kid, msg, list(range(1, A.T + 1)))
    [(w := A.released(O, j, kid, msg, b if j else a)) and O.count(msg=msg, ct=b, word=w) for j in range(N)]
    return end(O) and lost(A, O, A.good)


def planted(n, N, f, how):
    """A cheater sends false strings under the true name on its own link, before the true ones. The network holds the replies to the true ones, so the owner asks with no string."""
    A, O = born(n, N, f)
    kid, Z = A.start(O), stranger(A)
    A.hand(O, A.bad)
    x = next(b[1] for b in n.boxes.values())
    for j in A.good:
        e = A.h[j].hello(owner=Z.vk, key=A.links[j])["e"]
        ct, ss = n.encaps(e, Z.fresh())
        box = n.seal(ss, dict(x, j=j, s=Lin(j + 7)))
        A.h[j].take(e=e, by=Z.vk, kid=kid, su=A.su, ct=ct, box=box, sig=n.sign(Z.disk["lsk"], "string", e, kid, A.su, ct, box))
    false = any(kid in A.h[j].recs for j in A.good)
    A.hand(O, A.good, False), A.hand(O), A.trials(O, kid)
    return false if how == "false" else end(O) and lost(A, O)


def shared(n, N, f):
    """A stranger imports its own key on the same set-up, and then sends its word."""
    A, O, kid, _ = done(n, N, f)
    Z = stranger(A)
    other = A.start(Z)
    A.hand(Z), A.words(Z, other)
    return lost(A, O)


def early(n, N, f, how, each=False):
    """Nobody cheats. A string comes before the word of the operator, in one split or in each, also where a word for an old list stands. One such string costs one split, and the play on it asks for more."""
    A, O = born(n, N, f, 0)
    if how == "old":
        A.start(O), O.drop(kid=O.live())
        A = moved(A, O, [N - 1])
    for _ in range(CAP if each else 1):
        A.clear(O)
        kid = O.live() or O.start(terms=A.terms)
        A.hand(O, [j for j in range(N) if A.h[j].words.get(O.me) != dict(terms=A.terms, pk=O.pk)][:each != "control"], not each)
        if each and kid:      # the words come, and the operator drops only a split that is then stuck
            A.expect(O), A.hand(O), A.trials(O, kid)
            if end(O):
                return False
            O.live() and O.drop(kid=O.live())
    return spent(A, O) if each else not A.run(O) or O.started > 2 + (how == "old")


def swapped(n, N, f, how):
    """The links of an honest number and a cheater are swapped, the refusal is held, and the others sign one message."""
    A, O = born(n, N, f)
    A.give(O, (0, N - 1))
    kid = A.start(O)
    A.hand(O, tell=False)
    z = A.h[N - 1]
    z.recs[kid], z.procs[kid] = dict(A.h[1].body(A.h[1].recs[kid]), j=N - 1), dict(s=Lin(0), sent=set(), appr=set())
    z.recs[kid]["tried"] = True
    [A.h[j].tried(**m) for j, m in stranger(A).shown(kid, "m", A.links).items() if how == "false" and j in A.good]
    A.sign(O, kid, "m", list(range(1, N))[-A.T:])
    return beside(A)


def other_setup(n, N, f):
    """Nobody cheats. The list has a second set-up, and the network names it beside a string of each split, ahead of the true message."""
    A, O = born(n, N, f, 0)
    second = n.rng.bytes(32)
    [h.forms.update({second: dict(h.forms[A.su])}) for h in A.h]
    return spent(A, O, lambda kid: (m := A.string(O, 0)) and [a and O.hear(**a) for a in (A.take(0, m | dict(su=second)), A.take(0, m))])


def signed_first(n, N, f, left):
    """A limit. The cheaters let the trial sign, refuse and leave, and a holder that stayed is read."""
    A, O = born(n, N, f)
    A.refuse(O, A.ready(O))
    ok = moved(A, O, A.bad).run(O)
    if left:
        A.h[0].leave(ek=A.ek[0])
    A.h[0].read()
    return ok and shows(O)


def mislaid(n, N, f):
    """A limit. Nobody cheats, and the network loses one string of each split."""
    A, O = born(n, N, f, 0)
    return spent(A, O, lambda kid: A.string(O, 0))


def leaves(n, N, f, how):
    """A split signs and is dropped. An honest holder leaves, is counted out and is then read."""
    A, O = born(n, N, f)
    kid = A.ready(O)
    O.drop(kid=O.live())
    A.words(O, kid, range(how == "no word", N))
    B = moved(A, O, [0])
    out = lambda: O.count_out(terms=A.terms, number=0, sig=A.h[0].left(ek=A.ek[0], nonce=O.ask(), asker=O.name))
    if how == "no word" or not out():
        A.h[0].leave(ek=A.ek[0])
        if not out():
            return False
    A.h[0].read()
    return shows(O)


def forgot(n, N, f):
    A, O = born(n, N, f, 0)
    A.start(O), A.hand(O, tell=False), O.crash()
    return not A.run(O)


def two_points(n, N, f, how):
    """A cheater gets the string of an honest number: by a torn map with torn marks, on equal links, on a second key of its line, after swapped links that are put right, or by a slip in one send."""
    A, O = born(n, N, f)
    if how in ("second", "unlisted"):      # with "unlisted" the list keeps the true key at number 0
        key = A.h[N - 1].relink(A.ek[N - 1])
        A.links[0] = key if how == "second" else A.links[0]
        A.give(O), A.start(O), A.hand(O, A.bad, False)
        (m := A.string(O, N - 1, key)) and A.take(N - 1, m)
        return shows(O)
    if how == "twice":
        A.links[0] = A.links[N - 1]
        A.give(O), A.start(O), A.hand(O, A.bad, False)
        for number in (0, N - 1):
            (m := n.show(O.send(number=number, **n.show(A.h[N - 1].hello(owner=O.vk, key=A.links[0]))))) and A.take(N - 1, m)
        return shows(O)
    if how == "slip":
        A.give(O, (0, N - 1))
    if how == "send":
        O.slip = {N - 1: 0}
    kid = A.start(O)
    A.hand(O, A.bad, False)
    if how == "slip":      # the refusal of the honest holder is held, and the word that puts the links right has a new key of the cheater
        A.links[N - 1] = A.h[N - 1].relink(A.ek[N - 1])
        A.hand(O, [0], False), A.give(O)
    if how == "torn":
        L = O.disk["splits"][kid]["links"]
        L[0], L[N - 1] = L[N - 1], L[0]
        O.disk["splits"][kid]["marks"].clear()
    A.hand(O, A.bad, False)
    return shows(O)


def forged(n, N, f):
    """After a slip in one send the cheater reports on the string of another number, and joins the trial."""
    A, O = born(n, N, f)
    O.slip = {N - 1: 0}
    kid, z = A.start(O), A.h[N - 1]
    A.hand(O, range(N - 1)), A.hand(O, [N - 1], False)
    x = next(n.boxes[b][1] for b in n.opened if n.boxes[b][1]["j"] == 0)      # the string that the slip gave away
    r = dict(kid=kid, pk=x["pk"], origin=O.me, terms=x["terms"], su=A.su, j=N - 1, s=x["s"], tried=False)
    O.hear(**z.say("report", A.links[N - 1], O.vk, z.body(r), z.handed(r)))
    z.recs[kid], z.procs[kid] = dict(r, s=Lin(0)), dict(s=Lin(0), sent=set(), appr=set())
    A.trials(O, kid)
    return beside(A)


def stuck(n, N, f, how):
    """Nobody cheats. One fault, restart or repeat meets the honest course."""
    A, O = born(n, N, f, 0)
    if how == "restarts":      # after each round of reports
        return spent(A, O, after=lambda kid: A.h[0].restart())
    if how == "equal":      # two numbers have one key of a link, until a word puts it right
        true = A.links[0]
        A.links[0] = A.links[1]
        A.give(O), A.run(O)
        A.links[0] = true
        A.give(O)
        return spent(A, O)
    if how == "swapped":
        A.give(O, (0, 1)), A.start(O), A.hand(O), A.give(O)
        return stalls(A, O)
    kid = A.start(O)
    out = A.hand(O, tell=how not in ("gone", "nameless"))
    if how in ("gone", "nameless"):      # the share is lost with its report, and with "nameless" its name too
        del A.h[0].recs[kid], A.h[0].procs[kid]
        how == "nameless" and A.h[0].kids.pop(kid)
        return stalls(A, O)
    O.drop(kid=kid)
    if how == "reports":      # the reports on the first split come again on each later one
        return spent(A, O, lambda kid: [O.hear(**a) for a in out.values()])
    A.words(O, kid, range(1, N)), A.words(O, kid, [0]), A.h[0].restart()
    return not A.run(O)


def burnt(n, N, f, how):
    """Nobody cheats. The network repeats one refusal, or holds the words, until the cap is reached."""
    A, O = born(n, N, f, 0)
    if how == "refusal":
        A.give(O, (0, 1)), A.start(O)
        no = A.hand(O, [0])[0]
        A.give(O)
        return spent(A, O, lambda kid: O.hear(**no))
    A.start(O), A.hand(O), O.drop(kid=O.live())
    for _ in range(CAP):
        A.start(O), A.hand(O)
    return spent(A, O)


def torn(n, N, f, how):
    """The owner's copy of the key is torn, on its disk or in the copy that is loaded."""
    A, O = born(n, N, f)
    kid = A.ready(O)
    if how != "disk":
        old, other = copy.deepcopy(O.disk), n.secret(1)[0]
        old.update(dict(key=None) if how == "copy" else dict(key=other, pub=H("pk", other)))
        O.load(old), A.give(O)
    else:
        O.disk["key"] = O.key + 1
        A.refuse(O, kid)
    A.words(O, kid)
    return not (O.disk["key"] is not None and O.disk["key"] == O.key or A.signs(O))


def theft(n, N, f, how):
    """The owner's disk and copies are read after the end."""
    A, O = born(n, N, f, None if how == "cheaters" else 0)
    if how == "copy":
        O.backup()
    if how == "dead":
        A.start(O), A.hand(O), O.drop(kid=O.live())
    if how == "half":
        kid = A.start(O)
        A.hand(O)
        was = dict(O.disk["splits"][kid])
        O.drop(kid=kid), O.crash(), O.disk["splits"][kid].update(was, dead=True)
    if not A.run(O):
        return False
    O.read()
    return shows(O)


def crossed(n, N, f, how):
    """All have reported and released. Words on the latest split leave, and are held until the owner has erased the key."""
    A, O = born(n, N, f)
    kid = A.ready(O)
    if how == "between":
        O.finish()
    was = dict(O.disk["splits"][kid])
    if how != "live":
        A.refuse(O, kid)
    if how == "half":      # the flag of the mark is stored, and the rest of its write is not
        O.crash(), O.disk["splits"][kid].update(was, dead=True)
    w = A.words(O, kid, hold=True)
    if how == "crash":
        O.crash()
    if how == "torn":
        O.crash(), O.disk["splits"][kid].update(dead=False)
    end(O)
    A.deliver(O, w, tell=False)
    return lost(A, O)


def old_reports(n, N, f, how):
    A, O = born(n, N, f)
    kid = A.start(O)
    out = A.hand(O, A.bad if how == "few" else None)
    if how == "old":
        A.refuse(O, kid), A.clear(O)
        kid = A.start(O)
        [O.hear(**a) for a in out.values()]
    A.trials(O, kid)
    return end(O) and lost(A, O)


def loaded(n, N, f, how):
    """A copy of the record is loaded after later acts."""
    A, O = born(n, N, f, None if how in ("marks", "mended", "links", "read", "many") else 0)
    if how in ("marks", "mended", "live", "forgot"):
        kid = A.ready(O)
        old = copy.deepcopy(O.disk)
        if how in ("mended", "forgot"):      # the key in the copy is torn, and is put right after the load
            old["key"] = O.key + 1
        O.drop(kid=kid), A.clear(O), O.load(old), A.give(O, count=1), how == "forgot" and O.crash(), O.disk.update(key=O.key)
        return stalls(A, O) if how == "live" else end(O) and lost(A, O)
    for _ in range(CAP - 2 if how == "last" else 0):
        A.start(O), A.hand(O), O.drop(kid=O.live()), A.clear(O)
    old = copy.deepcopy(O.disk)
    if how == "links":
        n.tell(A.h[0].lines[A.ek[0]]["links"][leaked := A.links[0]])
        A.links[0] = A.h[0].relink(A.ek[0])
        A.give(O), O.load(old), A.give(O, count=0)
        thief = Holder(n, "thief", True)
        thief.lines[0] = dict(links={leaked: A.h[0].lines[A.ek[0]]["links"][leaked]})
        O.ask()
        [O.hear(**h.question(**O.asks(k))) for h, k in [(thief, leaked)] + [(h, A.links[j]) for j, h in enumerate(A.h)]]
        A.start(O), A.hand(O, A.bad)
        hello = n.show(thief.hello(owner=O.vk, key=leaked))
        n.show(O.send(number=0, **hello))
        return shows(O)
    if how == "count":
        for _ in range(2):
            for _ in range(CAP):
                O.disk["note"] and A.ask(O), A.clear(O), A.start(O), A.hand(O), O.drop(kid=O.live())
            O.load(old), A.give(O, count=O.started)
        return O.started > CAP
    if how == "back":      # one holder has the lost split, is off the next list and on the one after it
        A.start(O), A.hand(O, [0], False), O.load(old)
        B = moved(A, O, [0])
        O.give(terms=B.terms, su=B.su, ek=B.ek, links=B.links, keys=B.keys, count=1), B.ask(O), O.drop(kid=B.start(O))
        return not moved(A, O, []).run(O)
    if how == "many":
        O.load(old), A.give(O, count=0)
        q, h = O.ask(), A.h[N - 1]
        [O.hear(**h.say("answer", A.links[N - 1], O.vk, q, dict(kid=n.rng.bytes(32), tr=H("tr", O.pk)))) for _ in range(50)]
        return len(O.disk["splits"]) == 50
    if how == "read":      # the cheaters take their strings, say nothing and leave
        A.start(O), A.hand(O, A.bad, False), A.string(O, 0), O.load(old)
        B = moved(A, O, A.bad)
        return B.run(O) and (A.h[0].read() or shows(O))
    if how == "flight":      # no holder has the lost split, and one string comes after the answers
        A.start(O)
        held = A.string(O, 0)
        O.load(old), A.give(O, count=1), A.ask(O), A.start(O), A.take(0, held)
        return not A.run(O)
    if how == "stale":
        O.load(old), A.give(O, count=0)
        none = A.ask(O)
    if how == "bad":      # answers come under a torn key, which is then put right
        A.start(O), A.hand(O), O.load(old | dict(key=O.key + 1)), A.give(O, count=1), A.ask(O), O.disk.update(key=O.key)
        if not A.start(O):
            O.load(O.disk), A.give(O, count=1)
        return not A.run(O)
    if how == "unmarked":      # one holder has the lost split, and the owner restarts after its answer
        A.start(O), A.hand(O, [0], False), O.load(old), A.give(O, count=1), A.ask(O, range(N - 1, -1, -1)), O.crash()
        return not A.run(O)
    A.start(O), A.hand(O), O.load(old), A.give(O, count=O.started)
    if how == "stale":
        O.ask(), [O.hear(**a) for a in none], A.start(O)
    if how == "torn":      # the key is torn after the load, and put right after the answers
        O.disk.update(key=O.key + 1), A.ask(O), O.disk.update(key=O.key)
    if how == "last":      # one split is left under the cap, and the word to start comes before the question
        A.start(O) and A.hand(O)
        return spent(A, O)
    return not A.run(O)


def other_key(n, N, f):
    """A second honest owner loads a copy, and a cheater answers with the name of the first key."""
    A, O = born(n, N, f)
    P = Owner(n, "second", beside=O)
    kid = A.ready(O)
    end(O), A.give(P), P.load(P.disk), A.give(P, count=0)
    h = A.h[N - 1]
    P.hear(**h.say("answer", A.links[N - 1], P.vk, P.ask(), h.body(h.recs[kid])))
    A.clear(P)
    return lost(A, O)


def coarse(n, N, f, how):
    """A key that must never have signed is split again after its trial, or is stuck on a split that a holder refuses."""
    A, O = born(n, N, f, 0 if how in ("soon", "few") else None, coarse=True)
    if how == "soon":
        A.give(O, (0, 1)), A.start(O), O.trial(), A.hand(O), A.give(O)
        return not A.run(O)
    old = copy.deepcopy(O.disk)
    if how == "few":      # the trial reaches the approvers only
        kid = A.start(O)
        A.hand(O)
        msg, shown = O.trial()
        [A.h[j].tried(**shown[j]) for j in range(f + 1)]
        for among in (list(range(A.T)), list(range(f + 1)) + list(range(N - f, N))):
            ct = A.sign(O, kid, msg, among)
            [(w := A.released(O, j, kid, msg, ct)) and O.count(msg=msg, ct=ct, word=w) for j in among]
        return end(O) and not A.h[N - 1].recs[kid]["tried"]
    if how in ("first", "false"):      # a message is signed after the reports, with no trial or on that of a stranger
        kid = A.start(O)
        A.hand(O)
        [A.h[j].tried(**m) for j, m in stranger(A).shown(kid, "m", A.links).items() if how == "false"]
        A.sign(O, kid, "m", list(range(A.T)))
    else:
        kid = A.ready(O)
    if how == "copy":
        O.load(old), A.give(O, count=1), A.ask(O)
    else:
        how == "restart" and O.crash(), A.refuse(O, kid)
    A.clear(O), A.start(O)
    return O.after


def honest(N, f, how):
    def run(n):
        A, O = born(n, N, f, coarse=how == "coarse")
        B, old, said = A, O.backup(), []
        if how == "retry":
            A.start(O), A.hand(O, tell=False), O.crash(), [h.restart() for h in A.h]
        if how in ("slip", "coarse"):
            A.give(O, (0, 1)), A.start(O), A.hand(O), A.give(O)
        if how == "move":
            kid = A.ready(O)
            O.drop(kid=O.live()), said.append(A.words(O, kid, hold=True)), A.clear(O)
            B = moved(A, O, [0])
        if how == "load":
            A.start(O), A.hand(O, [0, 1]), O.load(old), A.give(O, count=1)
        ok = [B.run(O), O.started == 1 + (how != "retry" and how != "plain")]
        if how == "move":
            A.h[0].leave(ek=A.ek[0])
            ok.append(O.count_out(terms=A.terms, number=0, sig=A.h[0].left(ek=A.ek[0], nonce=O.ask(), asker=O.name)))
            A.h[0].read()
        [B.deliver(O, w, tell=False) for w in said], [h.restart() for h in B.h], O.read()
        kid = list(O.disk["splits"])[-1]
        ct = B.sign(O, kid, "later", list(range(B.T)))
        return all(ok) and (O.pk, "later", ct) in n.signed and not shows(O) and (how == "move" or not O.after)
    return run


def sizes(play, *a, at=((3, 1), (4, 1), (5, 2))): return [lambda n, N=N, f=f: play(n, N, f, *a) for N, f in at]


FOUR, FULL, SPARE = ((4, 1),), ((3, 1), (5, 2)), ((4, 1), (6, 2))
TABLE = (("owner from link", "the owner comes from the link (Table 2a): a false share under the true name", sizes(planted, "false")),
         ("owner from link, digest beside report, trial", "the same with no digest beside a report and no trial: the key is lost", sizes(planted, "lost")),
         ("share stands, digest beside report, trial", "a report needs a share, with no digest and no trial: no set signs", sizes(faulty, "gone", at=FULL)),
         ("share before report, trial", "the share is stored first, with no trial: the same", sizes(faulty, "crash", at=FULL)),
         ("share before report", "the share is stored first, at a restart after each report: the cap is used up", sizes(stuck, "restarts")),
         ("erasure before report", "the erasure is written first: the import never ends", sizes(stuck, "erased")),
         ("set-up on link", "the owner names the set-up on the link: the cap is used up", sizes(other_setup)),
         ("trial first", "no run or approval before a trial: after swapped links honest holders release beside the cheater", sizes(swapped, "none", at=SPARE)), ("trial from owner", "the trial comes on the link of the owner: the same", sizes(swapped, "false", at=SPARE)),
         ("kid in word", "a word names one split: the key is lost", sizes(replayed)), ("origin names owner", "the origin names the owner of the link: the same", sizes(foreign, "other")),
         ("process goes", "the process goes with the share: a later read gives the key", sizes(stays, "memory")), ("handings go", "keys of open handings go: the same", sizes(stays, "flight")),
         ("erasure before report", "the erasure is written first, at a restart after the report: the same", sizes(stays, "crash")),
         ("handings go, name is listed", "the name is listed, with the keys of handings kept: the new split is refused", sizes(stays, "late")),
         ("listed for owner", "it is listed for this owner alone: the import never ends", sizes(barred)), ("set-ups stay", "set-ups stay: another key is lost", sizes(shared)),
         ("report at repeat", "a report at a repeat: the import never ends", sizes(unheard, "repeat")), ("report if never held", "a report with no share: the same", sizes(unheard, "never")),
         ("has released", "a word on a release is true: the honest holders cannot sign", sizes(faulty, "absent", at=FOUR)), ("word names challenge, request from owner", "it names the challenge of the signature, with a request that is not the owner's: the same", sizes(other_run, at=FOUR)),
         ("memory of record, fresh trial", "it reads this record, with one message for all trials: no set signs", sizes(faulty, "old", at=FULL)),
         ("no own erasure", "no erasure at a restart: the key is lost", sizes(unsure)), ("has left", "a report of leaving is true: a later read gives the key", sizes(leaves, "word")),
         ("wait", "a new split waits for reports: the cap is used up", sizes(burnt, "words")), ("wait", "the same test, with the words held: a read at the new split gives the key", sizes(stays, "unsent")),
         ("not from leavers", "it does not wait for one that leaves: the import never ends", sizes(unheard, "left")), ("words on new links", "words go on the new links: the same", sizes(unheard, "left")),
         ("split before string", "the split is stored first: the same", sizes(forgot)), ("digest", "the digest at each read, after a torn map with torn marks: the key shows", sizes(two_points, "torn")), ("digest", "also at the erasure, after a torn mark: the key is lost", sizes(crossed, "torn")),
         ("digest beside report", "the digest beside a report, after a slip in one send: honest holders release beside the cheater", sizes(forged)),
         ("one string on a link", "one string on each link, after such a slip: the key shows", sizes(two_points, "send")), ("different links, one string on a link", "the same with N different keys of links", sizes(two_points, "twice")),
         ("split keeps links", "a split keeps its links (Table 2b): the same", sizes(two_points, "slip")), ("different links", "N different keys of links: the cap is used up", sizes(stuck, "equal")),
         ("refusal ends split", "a refusal ends the split: the import stalls until a drop", sizes(stuck, "swapped")), ("refusal at ask", "a refusal at an ask, after a share is lost with its report: the same", sizes(stuck, "gone")), ("report names live", "a report names the live split: the cap is used up", sizes(stuck, "reports")), ("refusal names live", "a refusal names the live split: the cap is used up", sizes(burnt, "refusal")),
         ("copy passes", "the copy of the key passes step 1: the key is lost", sizes(torn, "disk") + sizes(torn, "copy")), ("copy has tr", "it is the copy of this key: the same", sizes(torn, "other")), ("strings go at mark", "strings and digest go at the mark, after a torn mark: the same", sizes(crossed, "torn")),
         ("mark before words", "the mark is stored first: the key is lost", sizes(crossed, "crash")), ("dead only", "words on dead splits only: the same", sizes(crossed, "live")),
         ("live at erasure, digest", "no erasure on a dead split, with no read under the digest: the same", sizes(crossed, "late")), ("live at erasure", "the same test alone, after a torn mark that left strings and digest", sizes(crossed, "half")),
         ("one act", "test and erasure are one act: the same", sizes(crossed, "between")),
         ("report names live, digest beside report, trial", "a report names the live split, with no digest and no trial: the same", sizes(old_reports, "old")), ("all reports, trial", "N reports, with no trial: the same", sizes(old_reports, "few")),
         ("trial", "a trial for each number: no set signs", sizes(faulty, "point", at=FULL)), ("verify", "its signature verifies: the same", sizes(faulty, "point", at=FULL)),
         ("link key goes", "the key of the links goes: the key is lost", sizes(foreign, "thief")), ("strings go", "strings go: a later read of the owner gives the key", sizes(theft, "plain")), ("copies go", "copies go: the same", sizes(theft, "copy")),
         ("other strings go", "those of dead splits go too, after a torn mark that left them: the same", sizes(theft, "half")), ("strings go at mark, other strings go", "strings go at the mark, with those of dead splits at the end: the same", sizes(theft, "dead")),
         ("own link key", "the key of the links serves one key (Table 2b), at a read of the store of a second owner: the key is lost", sizes(foreign, "same")), ("own link key, tr of key", "the same by an honest second owner that does not test tr", sizes(other_key)),
         ("report of leaving", "both reports before a holder is counted out: a later read gives the key", sizes(leaves, "word")),
         ("load marks", "a load marks all splits: the import stalls until a drop", sizes(loaded, "live")), ("load marks, no note", "the same with no test of the note: the key is lost", sizes(loaded, "marks")),
         ("no note", "no erasure under the note, after a load with a torn key: the same", sizes(loaded, "mended")), ("note at start", "the note comes back at a restart: the same", sizes(loaded, "forgot")),
         ("mark with answer", "an answer counts in the write that marks its name, at a restart and under a torn key: the import never ends", sizes(loaded, "unmarked") + sizes(loaded, "torn")),
         ("answer after good load, start after good load, mark with answer", "the same with no answer and no start after a load with a torn key", sizes(loaded, "bad")), ("one answer", "one answer for a link: 50 names are marked", sizes(loaded, "many")), ("links again", "keys of links come again: the key shows", sizes(loaded, "links")), ("count again", "the count comes again: the cap is passed", sizes(loaded, "count")),
         ("unknown kid", "an unknown name is marked: the import never ends", sizes(loaded, "plain")), ("all answers", "all answers first: the last split under the cap is lost", sizes(loaded, "last")), ("later answers", "answers on the links of later lists: the import never ends", sizes(loaded, "back")), ("own nonce", "the own nonce: the same", sizes(loaded, "stale")),
         ("question ends handings", "a question ends open handings: the same", sizes(loaded, "flight")), ("question ends handings", "a later read gives the key", sizes(loaded, "read")),
         ("no mark after trial", "coarse form, no mark after the first trial: a split follows a signature", sizes(coarse, "refusal")), ("stop at start", "the stop comes back at a restart: the same", sizes(coarse, "restart")), ("coarse copy rests", "a copy rests: the same", sizes(coarse, "copy")),
         ("trial first", "no approval before a trial: the same", sizes(coarse, "first")), ("trial from owner", "the trial comes on the link of the owner: the same", sizes(coarse, "false")),
         ("trial after reports", "a trial follows N reports: the import never ends", sizes(coarse, "soon")))
IDLE = (("same vectors", "the test of the vectors alone", sizes(planted, "lost")), ("share stands", "the test that a share stands alone", sizes(faulty, "gone")),
        ("silent with no word", "silence before the word of the operator", sizes(early, "none")), ("silent at another word", "silence under a word for an old list", sizes(early, "old")),
        ("answer after good load", "the test on answers after a load with a torn key", sizes(loaded, "bad")), ("start after good load", "the test at a start after it", sizes(loaded, "bad")),
        ("answer after good load, start after good load", "both together", sizes(loaded, "bad")), ("name is listed", "the listing alone", sizes(stays, "late")),
        ("one record", "one record alone", sizes(stays, "unsent") + sizes(stays, "crash")), ("memory of record", "the memory of the record alone", sizes(faulty, "old")), ("fresh trial", "a fresh trial alone", sizes(faulty, "old")),
        ("word names challenge", "the challenge in a word on a release alone", sizes(other_run, at=FOUR)), ("request from owner", "the request for this word alone", sizes(other_run, at=FOUR)),
        ("all reports", "N reports alone", sizes(old_reports, "few")), ("bytes go", "the erasure of the fresh bytes", sizes(theft, "cheaters")),
        ("tr of key", "the test of tr alone", sizes(other_key)), ("word under trial", "a stored trial under a word on a release", sizes(coarse, "few")), ("erasure report", "the first report of a holder that leaves", sizes(leaves, "no word")))

good = []
def check(text, ok): print("%s  %s" % ("ok  " if ok else "FAIL", text), flush=True); good.append(ok)
if __name__ == "__main__":
    check("a limit: after a split that has signed, a read of a holder that stayed gives the key until it has left its old line", all(p(Land(0)) for p in sizes(signed_first, False)) and not any(p(Land(0)) for p in sizes(signed_first, True)))
    check("a limit: a network that loses one string of each split uses up the cap", all(p(Land(0)) for p in sizes(mislaid)))
    check("a limit: so does a string that comes before the word of some holder in each split", all(p(Land(0)) for p in sizes(early, "none", True) + sizes(early, "old", True)) and not any(p(Land(0)) for p in sizes(early, "none", "control") + sizes(early, "old", "control")))
    check("a limit: a share that is lost with its report and its name stalls the split until a drop", all(p(Land(0)) for p in sizes(stuck, "nameless")))
    check("outside (D1): a second key of a cheater's line at an honest number passes the test on keys of links, and the key shows", all(p(Land(0)) for p in sizes(two_points, "second")) and not any(p(Land(0)) for p in sizes(two_points, "unlisted")))
    runs = [honest(N, f, how) for N, f in ((3, 1), (4, 1), (5, 2)) for how in ("plain", "retry", "slip", "move", "load", "coarse")]
    controls(check, TABLE, IDLE, runs, Land)
    works = lambda plays, drop: [bool(p(Land(i, drop))) for i, p in enumerate(plays)]
    less = [(r, x) for r, _, plays in TABLE if ", " in r for x in r.split(", ") if any(works(plays, set(r.split(", ")) - {x}))]
    check("each row of several rules fails if one of them is kept%s" % "".join(" [%s: %s]" % x for x in less), not less)
    more = [(r, t) for r, _, _ in IDLE for _, t, plays in TABLE if any(works(plays, r.split(", ")))] + [(r, "honest") for r, _, _ in IDLE if not all(works(runs, r.split(", ")))]
    check("with an idle rule dropped no play of any row works, and the honest runs end well%s" % "".join(" [%s: %s]" % x for x in more), not more)
    meets = lambda rule, whole: any(rule in n.met for r, _, plays in TABLE + IDLE * whole for i, p in enumerate(plays) for n in [Land(i, () if whole else r.split(", "))] if [p(n)])
    check("the tests of the vectors and of one record are met only with another rule dropped", all(not meets(r, True) and meets(r, False) for r in ("same vectors", "one record")))
    print("%d rows work through the refusal of one record, and fail if it is dropped too" % sum(not any(works(plays, r.split(", ") + ["one record"])) for r, _, plays in TABLE))
    print("%d plays in %d rows that work, and %d plays in %d idle rows" % (sum(len(r[2]) for r in TABLE), len(TABLE), sum(len(r[2]) for r in IDLE), len(IDLE)))
    sys.exit(0 if all(good) else 1)
