"""Four rules for an import on seeds, and three premises (proofs/yedoma-imports.md): plays with and without each, on the parties of import_words_inputs.py.

Run:  python3 import_rules_plays.py   (a few seconds)

All tests of Tables 5a and 5b stay on. Lists have 3, 4 or 5 holders, and the last f cheat. Each line gives the number of sizes at which the move worked.
"""
import copy
import sys

from import_words_inputs import *

SIZES = ((3, 1), (4, 1), (5, 2))
AGAIN = ("at word", "at start")


class Host(Holder):
    """The key of a handing comes from the bytes b, alone or beside a long-term secret."""

    def __init__(s, net, name, corrupt=False, b=None, secret=False):
        super().__init__(net, name, corrupt)
        s.b, s.secret = b, s.fresh() if secret else None

    def pair(s, kind):
        if kind != "kem" or s.b is None or not s.lines:
            return super().pair(kind)
        dk = s.net.both(s.secret, s.b, "handing") if s.secret else s.net.F(s.b, "handing", s.name)
        s.net.sks[flow(32, "kem", dk)] = dk
        return dk, flow(32, "kem", dk)


class Importer(Owner):
    """rules names what is kept among count, seed, secret goes, and the new erasure at a word and at a start. b is a source that repeats or is known."""

    def __init__(s, net, rules=(), split=None, coins=None, secret=False, derived=False, nonce=None):
        s.rules, s.b, s.c, s.q, s.at, s.hole = set(rules), split, coins, nonce, None, None
        super().__init__(net, "owner")
        s.disk["secret"] = super().fresh() if secret else None
        if derived:
            s.disk["xi"] = super().fresh()
            s.key = net.one(s.disk["xi"], "key")
            s.pk = H("pk", s.key)
            s.disk.update(key=s.key, pub=s.pk)

    def fresh(s, size=32):
        if size == 64 and s.b:
            return s.b[:56] + (s.disk["count"].to_bytes(8, "little") if "count" in s.rules else s.b[56:])
        if s.at and s.c:
            return s.net.both(s.disk["secret"], s.c, "coins", s.at) if s.disk["secret"] else s.net.F(s.c, "coins", s.at)
        return super().fresh(size)

    def send(s, **m):
        s.at = (m["e"], s.live(), m["number"])
        out = super().send(**m)
        s.at = None
        return out

    def wipe(s, kids): [s.disk["splits"][k].update(strings=None, digest=None, bytes=None) for k in kids]

    def start(s, terms):
        if "at start" in s.rules and s.whole() and not s.live():      # before the write that starts the split
            s.wipe(s.disk["splits"])
        old = copy.deepcopy(s.disk["splits"])
        if not (kid := super().start(terms=terms)):
            return None
        if kid in old:      # a name that is marked stays dead
            s.disk["splits"][kid] = old[kid]
            return None
        return kid

    def words(s, kid):
        x = s.disk["splits"][kid]
        if "at word" in s.rules and s.gone(kid) and s.whole():
            s.wipe([kid])
        if "reads" in s.rules and x.get("digest") is not None and not s.hole:      # the weaker rule: a word waits until a read finds no digest
            return None
        return super().words(kid=kid)

    def ask(s):
        s.nonce, s.answers = s.q or s.fresh(), set()
        return s.nonce

    def finish(s):
        done = super().finish()
        if done:
            s.disk.update([("xi", None)] * ("seed" in s.rules) + [("secret", None)] * ("secret goes" in s.rules))
        return done


def group(n, N, f, O, **o):
    A = List(n, [Host(n, "h%d" % j, j >= N - f, **(o if j == 0 else {})) for j in range(N)], f)
    A.give(O)
    return A


def link_read(n, N, f, when):
    """The cheaters hold their strings. Holder 0 holds no string, share or handing when it is read, and the reader then asks for its string."""
    O = Importer(n)
    A = group(n, N, f, O)
    kid = A.start(O)
    A.hand(O, A.bad, False)
    if when == "marked":
        O.drop(kid=kid)
    A.h[0].read()
    (m := A.string(O, 0)) and A.take(0, m)
    return shows(O)


def unsent(n, N, f):
    """The owner tests a report on a link on which it has sent nothing: a true digest counts, and a false one marks the split."""
    O = Importer(n)
    A = group(n, N, f, O)
    kid, h, out = A.start(O), A.h[N - 1], []
    x = O.disk["splits"][kid]["strings"][N - 1]
    for point in (x["s"], x["s"] + 1):
        r = dict(kid=kid, pk=x["pk"], origin=O.me, terms=x["terms"], su=A.su, j=N - 1, s=point, tried=False)
        O.hear(**h.say("report", A.links[N - 1], O.vk, h.body(r), h.handed(r)))
        out.append((N - 1 in O.disk["splits"][kid]["reports"], O.gone(kid)))
    return out == [(True, False), (True, True)] and not O.disk["splits"][kid]["marks"]


def repeat(n, N, f, how, rules):
    """The 64 bytes repeat. One send slips, the split is refused and erased, and the owner restarts or loads a backup that lacks it."""
    O = Importer(n, rules, split=n.rng.bytes(64))
    A = group(n, N, f, O)
    old, O.slip = copy.deepcopy(O.disk), {N - 1: 0}
    kid = A.start(O)
    A.hand(O, A.bad, False), A.refuse(O, kid), A.clear(O)
    if how == "load":
        O.load(old), A.give(O, count=1), A.ask(O)
    else:
        O.crash()
    new = A.start(O)
    out = A.hand(O, A.bad, False)
    return shows(O) if how != "load" or new and all(out.values()) else None


def known(n, N, f, keyed):
    """The 64 bytes are known, and the stream of the split also reads a secret of the key, or does not."""
    b = n.rng.bytes(64)
    O = Importer(n, split=b)
    n.tell(b, *([] if keyed else [O.disk["seed"]]))
    A = group(n, N, f, O)
    A.start(O), A.hand(O, [N - 1])
    return shows(O)


def seed(n, N, f, rules):
    """The key comes from a seed on the owner's disk, which is read after the last erasure."""
    O = Importer(n, rules, derived=True)
    A = group(n, N, f, O)
    if not A.run(O):
        return None
    O.read()
    return shows(O)


def supplied(n, N, f, at, secret, rules=(), read=False):
    """The bytes of handings are known, at one honest holder or at the owner. The network records all strings."""
    b = n.rng.bytes(32)
    n.tell(b)
    O = Importer(n, rules, **(dict(coins=b, secret=secret) if at == "owner" else {}))
    A = group(n, N, f, O, **(dict(b=b, secret=secret) if at == "holder" else {}))
    if not A.run(O):
        return None
    read and O.read()
    return shows(O)


def torn_mark(n, N, f, rules, hole=False):
    """The mark stands and the digest stays. Words leave and are held, a fault drops the mark, and the owner tries to erase the key."""
    O = Importer(n, rules)
    A = group(n, N, f, O)
    kid = A.ready(O)
    was = dict(O.disk["splits"][kid])
    A.refuse(O, kid), O.crash(), O.disk["splits"][kid].update(was, dead=True)
    O.hole = hole
    w = A.words(O, kid, hold=True)
    O.crash(), O.disk["splits"][kid].update(dead=False)
    ended = end(O)
    A.deliver(O, w, tell=False)
    return lost(A, O) if ended or rules != AGAIN else not (A.run(O) and A.signs(O))


def retire_torn(n, N, f, word):
    """The mark stands and the digest stays. The operators of honest holders retire their lines, on the mark alone or after the word, and a fault drops the mark."""
    O = Importer(n, AGAIN)
    A = group(n, N, f, O)
    kid = A.ready(O)
    was = dict(O.disk["splits"][kid])
    A.refuse(O, kid), O.crash(), O.disk["splits"][kid].update(was, dead=True)
    if word and not A.words(O, kid):
        return None
    [A.h[j].leave(ek=A.ek[j]) for j in A.good]
    O.crash(), O.disk["splits"][kid].update(dead=False)
    return end(O) and lost(A, O)


def torn_load(n, N, f, rules):
    """All shares are erased, and a backup comes back with a torn mark. Old reports of erasure come again, so a split starts with no new word. It is dropped, and a fault drops the old mark."""
    O = Importer(n, rules)
    A = group(n, N, f, O)
    kid = A.ready(O)
    old = copy.deepcopy(O.disk)
    A.refuse(O, kid)
    erased = A.words(O, kid, tell=False)
    O.load(old), O.disk["splits"][kid].update(copy.deepcopy(old["splits"][kid]), dead=True), A.give(O, count=1)
    [O.hear(**a) for a in erased if a]
    A.ask(O)
    if not (new := A.start(O)):
        return None
    O.drop(kid=new), O.crash(), O.disk["splits"][kid].update(dead=False)
    return end(O) and lost(A, O)


def old_answers(n, N, f, same):
    """Answers from after a first load come again after a second one, whose backup lacks a split that all hold."""
    O = Importer(n, nonce=n.rng.bytes(32) if same else None)
    A = group(n, N, f, O)
    old = copy.deepcopy(O.disk)
    O.load(old), A.give(O, count=0)
    none = A.ask(O)
    kid = A.start(O)
    A.hand(O), O.load(old), A.give(O, count=1), O.ask(), [O.hear(**a) for a in none]
    return bool(A.start(O)) and all(kid in A.h[j].recs for j in A.good)


def old_handing(n, N, f, same):
    """A string is held back over a load, the answers and the next start. The holder then opens a handing."""
    O = Importer(n)
    A = group(n, N, f, O, **(dict(b=n.rng.bytes(32), secret=True) if same else {}))
    old = copy.deepcopy(O.disk)
    kid = A.start(O)
    held = A.string(O, 0)
    O.load(old), A.give(O, count=1), A.ask(O)
    new = A.start(O)
    A.h[0].hello(owner=O.vk, key=A.links[0]), A.take(0, held)
    return bool(new) and kid in A.h[0].recs


ROWS = (("a read of the key of a link while the split is live gives the key", link_read, ("live",), 3), ("the same read after the mark", link_read, ("marked",), 0),
        ("the owner tests a report on a link with no send", unsent, (), 3),
        ("known bytes and no secret in the stream of a split: one share gives the key", known, (False,), 3), ("the same with the secret key in the stream", known, (True,), 0),
        ("repeated bytes and a slip, across a load: the key shows", repeat, ("load", ()), 3), ("the same at a restart, where the mark on the name stands", repeat, ("restart", ()), 0),
        ("the same across a load, with the count in the bytes", repeat, ("load", ("count",)), 0),
        ("the seed of the key stays: a later read gives the key", seed, ((),), 3), ("the same, if the seed goes in the last erasure", seed, (("seed",),), 0),
        ("known bytes at one honest holder, keys of handings from the bytes alone: the key shows", supplied, ("holder", False), 3), ("the same beside a long-term secret", supplied, ("holder", True), 0),
        ("known bytes at the owner, coins from the bytes alone: the key shows", supplied, ("owner", False), 3), ("the same beside a long-term secret", supplied, ("owner", True), 0),
        ("this secret stays: a later read of the owner gives the key", supplied, ("owner", True, (), True), 3), ("the same, if it goes in the last erasure", supplied, ("owner", True, ("secret goes",), True), 0),
        ("a torn mark that is dropped later: the key is lost", torn_mark, ((),), 3), ("the same, if a word waits until a read finds no digest, on true reads", torn_mark, (("reads",),), 0),
        ("the same rule, if one read shows a hole: the key is lost", torn_mark, (("reads",), True), 3), ("the act of the word erases strings and digest first: lost or stuck", torn_mark, (AGAIN, True), 0),
        ("under this rule operators retire on the torn mark alone: the key is lost", retire_torn, (False,), 3), ("the same, if they retire only after the word", retire_torn, (True,), 0),
        ("a torn mark after a load, with no erasure at the start of a split: the key is lost", torn_load, (("at word",),), 3), ("the same, if the act of the start erases first", torn_load, (AGAIN,), 0),
        ("a nonce repeats: a split starts while all honest holders keep the lost one", old_answers, (True,), 3), ("the same with fresh nonces", old_answers, (False,), 0),
        ("a key of a handing repeats: a holder takes the lost split after the start", old_handing, (True,), 3), ("the same with fresh keys", old_handing, (False,), 0))

if __name__ == "__main__":
    for text, play, args, want in ROWS:
        out = [play(Land(i), N, f, *args) for i, (N, f) in enumerate(SIZES)]
        check("%s: %d of %d" % (text, sum(map(bool, out)), len(out)), None not in out and sum(map(bool, out)) == want)
    sys.exit(0 if all(good) else 1)
