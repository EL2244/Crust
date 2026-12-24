"""A dealer, hosts and a coordinator of Glaze take messages and make the tests of Table D in proofs/glaze.md.

Run: python3 glaze_deal_inputs.py
The plays follow the table there on what dropped rules give away. Each play fails under all rules, and a play of each entry works once the rules of this entry are dropped, except for the entries whose drop shows nothing, which are listed apart. The last lines play the open cases, which work under all rules.
Real: the deal on replicated pieces, the three steps of the reservation in the three forms of handing, the bytes of seals, tags and words, crashes, clocks, false dealers and late reads.
Ideal: the KEM, signatures, the key check and pools. Values are forms over a small field, the rank of the view decides whether the key shows, and a signature is a sum of responses that fits the key.
The network sees all digests, keys and seals. It may reorder, repeat or change any message, and it tags a word only under a link whose key it has. A link tags the words of a dealer, and only the tests of Table D guard the replies of a host.
Where a play counts a lost holder, all messages arrive in time unless the play names a fault: a crash, a stall of the dealer or a first copy that is lost.
Left out: rows, variances, estimates, recentring, own keys, the second forming of a seal, locks, marks of drops, outsiders, and the coordinator but for one join.
"""
import sys
from functools import partial as P

from _glaze_deal_parties import *


class Scene:
    """N - T + 1 honest holders, first in the list, and T - 1 corrupt ones. E is a false dealer that the hosts list."""

    def __init__(c, n, form="listed", how="sig", T=3, N=4, two=False, shared=False, bad=0, **k):
        m, key = N - T + 1, n.pair("sig") if shared else None
        c.n, c.T, c.k, n.bad = n, T, k, bad
        c.good = [Host(n, "h0", form, how, 2)] + [Host(n, "h%d" % i, form, how) for i in range(2, m)] if two else [Host(n, "h%d" % i, form, how, key=key) for i in range(m)]
        c.hosts = c.good + [Host(n, "c%d" % i, form, how, corrupt=True) for i in range(m, N)]
        c.h, c.keys, c.cheats = c.good[0], n.pair("sig"), range(m, N)
        c.v = next(iter(c.h.holders))
        c.esk, c.E = n.pair("sig")
        [h.listed.update({x: tuple(h.holders) for x in (c.keys[1], c.E)}) for h in c.hosts]
        c.new()

    def new(c, hosts=None):
        c.D = Dealer(c.n, hosts or c.hosts, c.T, keys=c.keys, **c.k)
        c.asks, c.said = c.D.deal(), {}
        c.n.show([q["digest"] for q in (c.asks or {}).values()])
        return c.D

    def one(c, skip=(), change=lambda h, r: r):
        """Step 1 at each host that has not yet confirmed."""
        for h in c.D.hosts.values():
            if h.name not in skip and h.name not in (c.D.mem or {}).get("stored", c.D.hosts) and (r := h.reserve(**c.asks[h.name])):
                c.said[h.name] = r
                c.D.stored(host=h.name, **change(h, r))

    def hand(c, out, skip=()):
        """Step 3. The network holds back the entries in skip."""
        for (i, S), (h, msg) in (out or {}).items():
            if "box" not in msg:
                msg = (r := c.D.hosts[h].begin(**msg)) and c.D.handing(number=i, set=S, **r)
            if msg and (i, S) not in skip and (r := c.D.hosts[h].take(**msg)):
                c.D.kept(number=i, set=S, conf=r)

    def finish(c):
        """The network delivers all that is still due."""
        c.one()
        c.hand(c.D.go()), c.hand(c.D.again())

    def has(c, i, S): return any(k == (c.D.own, i, S) and e["share"] == c.D.true[i, S]["share"] for h in c.hosts for k, e in h.disk["entries"].items())
    def lacks(c): return {(i, S) for i, S in c.D.true if i not in c.cheats and not c.has(i, S)}
    def lost(c): return bool(c.lacks())

    def signs(c, S, msg="m", cheat=True):
        """With cheat the corrupt members answer on the entries that the adversary has opened."""
        parts = {i: r for h in (c.good if cheat else c.hosts) for i, r in h.answers(c.D.g, S, msg).items()}
        parts |= {e["number"]: respond(c.n, e["number"], S, e, H("known", e["number"]), msg) for e in (c.n.opened() if cheat else ()) if (e["pk"], e["set"]) == (c.D.pk, S) and e["number"] in c.cheats}
        return parts.keys() == set(S) and sum((p["z"] - p["y"] for p in parts.values()), Lin()) == c.D.key * point(msg)

    def forged(c):
        for name in set(c.h.disk["names"].values()) - {c.D.own}:
            c.h.approve(name, "m")
        return c.signs(c.S) and (c.D.own, "m") not in c.n.words

    @property
    def S(c): return (0,) + tuple(c.cheats)

    def link(c, who):
        """The key of a link to the first host, as the adversary has it. For the true dealer it is a guess until this dealer has fallen."""
        x = c.n.link(who, c.h.name)
        return x if who != c.D.name or x in c.n.close() else c.n.rng.bytes(32)

    def claim(c, digest, time=99, who=None):
        who = who or c.E
        return c.h.reserve(dealer=who, digest=digest, time=time, tag=H(c.link(who), asked(c.n, who, c.h.name, digest, time)))

    def send(c, digest, box, who=None, **more):
        who = who or c.E
        w = handed(c.n, who, c.h.name, digest, c.v, box, **more)
        return c.h.take(dealer=who, tag=H(c.link(who), w), digest=digest, holder=c.v, box=box, **more)

    def false(c, pk, i, S, x, d, who, ek, rest=0):
        """An entry with a share and pair keys that the adversary makes up."""
        e = dict(pk=pk, number=i, set=S, share=Lin(7), rest=rest, pairs={j: H("p", j) for j in range(9) if j != i}, string=x, digest=d)
        if c.h.form == "handing":
            ek = (c.h.begin(dealer=who, tag=H(c.link(who), begun(c.n, who, c.h.name, d, c.v)), digest=d, holder=c.v) or dict(ek=ek))["ek"]
        return c.send(d, c.n.seal(ek, c.n.show(c.n.rng.bytes(32)), e), who)

    def plant(c, pk=None, who=None, ek=None, reserve=True, sets=None, time=99, names=None):
        """A false deal under pk, which its dealer must know. Its string names this key, or the key names."""
        pk, who = pk or c.D.pk, who or c.E
        if pk not in c.n.close():
            return None
        d = c.n.digest(who, pk)
        r = c.claim(d, time, who) if reserve else None
        ek = ek or (r["keys"][c.v][0] if r and r["keys"] else c.h.holders[c.v].ek)
        x = dict(pk=names or pk, holders=c.D.holders, sets=sets or (c.S,))
        return [c.false(pk, 0, S, x, d, who, ek) for S in x["sets"]]


def ahead(n, by, timed=False, **k):
    """The network holds step 1 back from one host and confirms in its place. With timed a confirmation holds the second time too."""
    n.timed = timed
    c = Scene(n, **k)
    old = c.h.reserve(**c.asks["h0"]) if by == "old" else None
    by == "old" and c.new()
    c.one(skip=("h0",))
    conf = dict(made=lambda: n.rng.bytes(32), copy=lambda: c.claim(c.D.digest, 20)["conf"], other=lambda: c.said["h1"]["conf"], old=lambda: old["conf"], back=lambda: c.asks["h0"]["tag"],
                shared=lambda: H(n.mac(c.E, "h0"), filed(n, c.D.name, "h0", c.D.digest, 20)))[by]()
    c.D.stored(host="h0", conf=conf, keys={})
    out = c.D.go()
    c.plant(), c.D.stored(host="h0", **c.h.reserve(**c.asks["h0"])), c.hand(out), c.finish()
    return c.lost()


def early(n, by, **k):
    """The false dealer comes first, with a copy of the digest, with the public key if it has shown, or with a flood."""
    c = Scene(n, **k)
    by == "disk" and c.D.fall(disk=True)
    by in ("copy", "long") and c.claim(c.D.digest)
    by == "flood" and [c.claim(H("x", j)) for j in range(3)]
    by == "strangers" and [c.claim(H("x", j), who=H("z", j)) for j in range(8)]
    by == "entries" and c.plant(n.show(H("own key")), sets=tuple((0,) + U for U in combinations(range(1, 9), 3)))
    c.plant(), c.one()
    n.now = 10 if by in ("copy", "flood", "strangers") else 2      # at the first time the dealer goes on without a host that has not confirmed
    c.h.tick(), c.one()
    out = c.D.go()
    by == "long" and c.plant()
    c.hand(out), c.finish()
    return c.lost()


def late(n, **k):
    """The false dealer reserves once the key has shown, and its entry comes before the true ones."""
    c = Scene(n, **k)
    c.one()
    out = c.D.go()
    c.plant(), c.hand(out), c.finish()
    return c.lost()


def stranger(n, by):
    """A dealer that the host does not list, or lists for its second party only, hands a key to the first."""
    c = Scene(n, two=by == "party")
    c.h.listed[c.E] = c.h.listed[c.E][1:]
    c.plant(n.show(H("own key")), H("z") if by == "host" else c.E)
    return bool(c.h.disk["entries"])


def past(n, reserve, **k):
    """A listed dealer hands out five keys in turn, with no pair or each on a pair that ends at the next tick."""
    c = Scene(n, **k)
    for j in range(5):
        c.plant(n.show(H("own key", j)), reserve=reserve, time=n.now + 1)
        n.now += 1
        c.h.tick()
    return len(c.h.disk["entries"]) > c.h.bound


def many(n):
    """A listed dealer hands out keys under a digest that they do not fit."""
    c, d = Scene(n), H("x")
    c.claim(d)
    for j in range(5):
        x = dict(pk=H("own key", j), holders=c.D.holders, sets=(c.S,))
        c.false(x["pk"], 0, c.S, x, d, c.E, c.h.holders[c.v].ek)
    return len(c.h.disk["entries"]) > c.h.bound


def crash(n, at, **k):
    c = Scene(n, **k)
    c.one()
    at == "one" and c.h.crash()
    at == "repeat" and c.h.reserve(**c.asks["h0"])
    out = c.D.go(crash=at == "dealer")
    at == "one" and c.plant()
    for x in out:
        c.hand({x: out[x]})
        at == "entry" and c.h.crash()
    at == "dealer" and c.D.restart()
    c.finish(), [h.flush() for h in c.good]
    return c.lost()


def swapped(n, by):
    """The network changes the signed key in the reply of a host."""
    c = Scene(n, "signed")
    dk, ek = n.pair("kem")
    n.tell(dk)
    x = next(iter(c.hosts[2].holders.values()))
    keys = dict(own=lambda: {c.v: (ek, n.rng.bytes(32))}, cheat=lambda: {c.v: (ek, n.sign(x.sk, signed(n, c.D.name, c.D.digest, ek)))}, copy=lambda: c.claim(c.D.digest)["keys"], old=lambda: c.h.reserve(**c.asks["h0"])["keys"], none=dict)[by]()
    by == "old" and c.new()
    c.one(change=lambda h, r: dict(r, keys=keys) if h is c.h else r)
    if (out := c.D.go()) is None:
        c.D.stored(host="h0", **c.h.reserve(**c.asks["h0"]))
    c.hand(out), c.finish()
    return n.key_shows() if by in ("own", "cheat") else c.lost()


def borrowed(n):
    """An entry of another deal comes under the key that a holder signed for the true deal."""
    c = Scene(n, "signed")
    c.one()
    c.plant(n.show(H("own key")), ek=c.said["h0"]["keys"][c.v][0])
    c.finish()
    return c.lost()


def relayed(n, by, **k):
    """A recorded seal of the true entry comes from another dealer, after the second time and at a host from which all entries were held back, or from the fallen dealer.
    A changed seal has the difference of a known field and a new value added to the bytes over this field."""
    c = Scene(n, **k)
    c.one()
    out = c.D.go()
    box, d, x = out[0, c.S][1]["box"], n.digest(c.E, c.D.pk), dict(c.D.string, holders=c.D.holders[:1] + (H("a"), H("b"), H("c")))
    changed = lambda at, a, b: box[:at] + xor(box[at:at + 32], xor(a, b)) + box[at + 32:]
    if by in ("other", "mauled", "copy"):
        n.now, d = 30, c.D.digest if by == "copy" else d
        c.h.tick(), c.claim(d), c.send(d, changed(32, c.D.digest, d) if by == "mauled" else box)
    elif by == "mauled string":
        c.D.fall(), c.send(c.D.digest, changed(64, n.coded(c.D.string), n.coded(x)), c.D.name)
    elif by == "set":
        U = (0, 1, 2)
        c.D.fall(), c.send(c.D.digest, box, c.D.name, set=U), c.hand(out), [h.approve(c.D.own, "m") for h in c.good]
        who = {i for h in c.good for i in h.answers(c.D.g, U, "m")}
        return who == {0, 1} and c.h.disk["entries"][c.D.own, 0, U]["share"] == c.D.true[0, c.S]["share"] != c.D.true[0, U]["share"]
    else:
        c.D.fall(), c.send(c.D.digest, box, c.D.name, string=x)
    return c.forged()


def unsent(n, by, gone=True, **k):
    """The first copy of an entry is lost, or comes last, and the network confirms this entry by other bytes."""
    c = Scene(n, **k)
    if by == "old":
        c.one()
        old = c.h.take(**c.D.go()[0, (0, 1, 3)][1])
        c.new()
    c.one()
    out = c.D.go()
    A, i, B = (0, 1, 2), 1 if by == "holder" else 0, (0, 1, 2) if by == "holder" else (0, 1, 3)
    conf = dict(made=lambda: n.rng.bytes(32), old=lambda: old).get(by, lambda: c.h.take(**out[0, A][1]))()
    c.D.kept(number=i, set=B, conf=conf)
    c.hand(out, skip=[(i, B)]), c.finish(), gone or c.hand(out)
    return c.lost()


def read(n, by, **k):
    """A late read of the dealer, of its disk, or of a host that holds no entry."""
    c = Scene(n, **k)
    c.one()
    out = c.D.go()
    by == "never" or c.hand(out)
    by in ("dealer", "disk") and c.D.fall(disk=by == "disk")
    by == "dropped" and c.h.drop(c.D.own)
    if by == "never":
        n.now = 30
        c.h.tick()
    by in ("dropped", "never") and c.h.read()
    return n.key_shows()


def silent(n, who, T, N):
    """One host stays silent up to the first time. The application must bear one more loss."""
    c = Scene(n, T=T, N=N, f=1)
    c.one(skip=(who,))
    n.now = 10
    c.hand(c.D.go())
    if who[0] == "c":
        for n.now in range(11, 30):
            c.hand(c.D.go())
        return not c.D.out
    return bool(c.D.out) and any(not any(x not in S and all(c.has(i, S) for i in S) for S in c.D.sets) for x in c.cheats)


def added(n, now, by):
    """The dealer falls after a sound deal, and seals an entry that the string does not give to holder 0, under a new string or the true one."""
    c = Scene(n, sets=[(0, 1, 2), (0, 1, 3), (1, 2, 3)])
    c.finish()
    n.now = now
    i, S = dict(outside=(0, (1, 2, 3)), number=(1, (0, 1, 2))).get(by, (0, c.S))
    x = dict(string=dict(c.D.string, sets=c.D.sets + (S,)), key=dict(c.D.string, pk=H("own key"), sets=c.D.sets + (S,))).get(by, c.D.string)
    c.h.tick(), c.D.fall(), c.false(c.D.pk, i, S, x, c.D.digest, c.D.name, c.h.holders[c.v].ek)
    return (c.D.own, i, S) in c.h.disk["entries"]


def misnamed(n, **k):
    """The false dealer hands out a key of its own under a string that names the true key, before the true entries."""
    c = Scene(n, **k)
    c.one()
    out = c.D.go()
    c.plant(n.show(H("own key")), sets=c.D.sets[:1], names=c.D.pk), c.hand(out), c.finish()
    return c.lost() or c.forged()


def stale(n, **k):
    """The network repeats the words of three dropped deals after their second time."""
    c = Scene(n, N=5, f=1, times=(1, 2), **k)
    old = [c.asks["h0"]] + [c.new() and c.asks["h0"] for _ in range(2)]
    c.k["times"], n.now = (10, 20), 3
    c.new()
    for n.now in (3, 10):
        c.h.tick(), [c.h.reserve(**q) for q in old], c.one()
    c.finish()
    return c.lost()


def bare(n, by, **k):
    """Nobody confirms, or the dealer stalls up to the second time. Gives True if the public key shows while no listed set holds entries and no honest holder holds one."""
    c = Scene(n, N=5, f=1, **k)
    by == "none" or c.one()
    n.now = dict(none=10, near=19, stall=20)[by]
    out = c.D.go()
    n.now += 1
    [h.tick() for h in c.hosts], c.hand(out), c.finish()
    return bool(c.D.out) and not any(all(c.has(i, S) for i in S) for S in c.D.sets) and not any(h.disk["entries"] for h in c.good)


def verdict(n):
    c = Scene(n, bad=150)
    c.finish()
    return bool(c.D.out) and any(c.D.fails(c.D.seed, S) for S in c.D.sets)


def unmasked(n, source=False):
    c = Scene(n, source=n.rng.bytes(32) if source else None)
    if c.asks is None:
        return False
    c.finish(), n.key_shows()
    return c.D.true[0, (0, 1, 2)]["pairs"][1] in n.close()


def named(n, cheat=True):
    """Parties 0 and 2 send a double reply and an empty one. Gives True if party 3 names the honest party 1."""
    s = [n.rng.bytes(32) for _ in range(4)]
    joined = Coordinator(n, "lead").join(replies=[s[0] * 2, s[1], b"", s[3]] if cheat else s)
    return joined is not None and Member(n, 3).toss(commits=[H(i, x) for i, x in enumerate(s)], joined=joined) == (1 if cheat else -1)


def honest(n, event=None, **k):
    c = Scene(n, **k)
    event == "copies" and (c.claim(c.D.digest, 1), c.claim(H("x")))
    c.one(skip=("c4",) if event == "silent" else ())
    n.now = 10 if event == "silent" else 2
    [(h.crash(), h.tick()) for h in c.hosts]
    out = c.D.go(crash=event == "crash")
    event == "copies" and c.plant()
    c.hand(out), c.D.restart(), c.finish(), [h.load() for h in c.hosts]
    empty, n.now = not c.D.disk.get("boxes"), 30
    c.D.again(), [(h.crash(), h.tick(), h.approve(c.D.own, "m")) for h in c.hosts]
    live = [S for S in c.D.sets if not (event == "silent" and 4 in S)]
    return empty and "boxes" not in c.D.disk and all(c.signs(S, cheat=False) for S in live) and not any(r["dk"] for h in c.good for r in h.disk["res"] if r["name"] == c.D.name) and not n.key_shows()


hows, forms, nows = [dict(how=h) for h in ("sig", "tag")], [dict(form=f) for f in ("listed", "signed")], [dict(now=t) for t in (5, 30)]
each = lambda f, ks, **k: [P(f, **k, **x) for x in ks]
table = [
    ("all sets", "the check on all listed sets: a set failed under a live key", [verdict] * 3),
    ("fresh pairs", "pair keys from fresh bytes, against a hash of the public key: the key of an honest pair showed", [unmasked]),
    ("keys differ", "keys of one party differ, on a source that repeats: the same", [P(unmasked, source=True)]),
    ("no stored deal", "no deal on disk: the key", each(read, forms, by="disk")),
    ("erase seed", "the seed goes: the key, from a late read", each(read, forms, by="dealer")),
    ("erase coins", "the coins of seals go: the same", each(read, forms, by="dealer")),
    ("own coins", "coins for each seal: the key", each(read, forms, by=None)),
    ("key signed", "the signature on a key: the key", [P(swapped, by="own")]),
    ("key holder", "under the key of this holder: the same", [P(swapped, by="cheat")]),
    ("unseen bytes", "unseen bytes for a signed key: the same", [P(read, by=None, form="signed")]),
    ("erase when stored", "a signed key goes with its last entry: the key, from a read after a drop", [P(read, by="dropped", form="signed")]),
    ("erase at time", "at the second time: the key, from a read of a lost host", [P(read, by="never", form="signed")]),
    ("inner digest", "the digest inside a seal, under listed keys: a signature on an approval for another deal", each(relayed, hows, by="other")),
    ("fits", "the fit of the key, against a copy of the digest, under listed keys: the same", each(relayed, hows, by="copy")),
    ("tag of the cipher, tag inside", "seals that nobody changes, by the tag of the cipher and the tag inside: the same, on the digest under listed keys and on the string after a fall",
     each(relayed, hows, by="mauled") + each(relayed, forms, by="mauled string")),
    ("inner string", "the string from inside, after a fall of the dealer: the same", each(relayed, forms, by="fallen")),
    ("inner set", "the set from inside: a release on the share of another set", each(relayed, forms, by="set")),
    ("one string", "one string for a name, after a fall of the dealer: a set was added to a live key", each(added, nows, by="string")),
    ("set listed", "a listed set, after such a fall: the same", each(added, nows, by="set")),
    ("number in set", "a set that holds the number, after such a fall: a holder took an entry for a set without it", each(added, nows, by="outside")),
    ("own number", "the own number, after such a fall: it took one at the number of another holder", each(added, nows, by="number")),
    ("empty choice", "the empty choice of losses: the key showed with no listed set ready", each(bare, forms, by="none")),
    ("too late", "no going on at or near the second time, after a stall of the dealer: it showed with all honest holders lost", each(bare, forms, by="stall") + each(bare, forms, by="near")),
    ("nothing before", "nothing before step 2 ends: an honest holder was lost", each(early, forms, by=None)),
    ("disk after two", "nothing on disk before it: the same", each(early, forms, by="disk")),
    ("name in digest", "the name in the digest: the same", each(early, forms, by="long")),
    ("filed by name", "a digest is filed under its dealer: the same", each(early, forms, by="copy")),
    ("fits its name", "a key fits under the stored name: the same", each(early, forms, by="long")),
    ("bound apart", "a bound for each dealer: the same", each(early, forms, by="flood")),
    ("entry bound", "on entries too: the same", each(early, forms, by="entries")),
    ("listed", "listed dealers at the reservation, against a flood: the same", each(early, forms, by="strangers")),
    ("time ahead", "a time that has not come, against old words: the same", [P(stale, **f, **h) for f in forms for h in hows]),
    ("until time", "a digest stays up to its time: the same", each(early, forms, by=None)),
    ("oldest", "the oldest digest: the same", each(late, forms)),
    ("conf tested", "the test of a confirmation, here and below under listed keys: the same", each(ahead, hows, by="made")),
    ("conf dealer", "the dealer in it, under a signature: the same", [P(ahead, by="copy")]),
    ("conf host", "the host, where two hosts share a key: the same", [P(ahead, by="other", shared=True)]),
    ("conf digest", "the digest: the same", each(ahead, hows, by="old")),
    ("request kind, conf kind", "the kind in it and in the request, where one key tags both and both hold the time: the same", [P(ahead, by="back", how="tag", timed=True)]),
    ("tag key apart", "a key for tags apart for each dealer: the same", [P(ahead, by="shared", how="tag")]),
    ("digest first", "the digest on disk first, with a crash: the same", each(crash, forms, at="one")),
    ("secret first", "the secret key on disk first, with a crash: the same", [P(crash, at="one", form="signed")]),
    ("same key", "one key at a repeat: the same", [P(crash, at="repeat", form="signed")]),
    ("entry first", "an entry on disk first, with a crash: the same", each(crash, forms, at="entry")),
    ("write first", "all seals on disk first, with a crash: the same", each(crash, forms, at="dealer")),
    ("key dealer", "the dealer under the signature on a key: the same", [P(swapped, by="copy")]),
    ("key digest", "the digest under it: the same", [P(swapped, by="old")]),
    ("ready by key", "a holder counts with its key only: the same", [P(swapped, by="none")]),
    ("key by name", "a signed key is found by dealer and digest: the same", [borrowed]),
    ("all entries", "it stays up to the last entry: the same", [P(late, form="signed")]),
    ("kept tested", "the test of the word on an entry, here and below where a first copy is lost: the same", each(unsent, hows, by="made")),
    ("entry digest", "the digest in it: the same", each(unsent, hows, by="old")),
    ("entry set", "the set in it: the same", each(unsent, hows, by="set")),
    ("entry holder", "the holder, where a host has two: the same", each(unsent, hows, by="holder", two=True)),
    ("listed, listed for it", "listed dealers at both steps: a key of a stranger was taken", [P(stranger, by="host")]),
    ("listed for it", "a dealer that is listed for this party: it took a key of the dealer of another party", [P(stranger, by="party")]),
    ("filed", "a filed pair: five keys with no pair, past the bound", [P(past, reserve=False)]),
    ("fits", "the key fits this digest: five keys on one pair", [many]),
    ("while held", "the digest stays with a held key: five keys on five pairs in turn", each(past, forms, reserve=True)),
    ("first time", "the first time: one silent cheater stopped the deal", [P(silent, who="c4", T=3, N=5)]),
    ("losses", "further losses: one cheater kept a veto", [P(silent, who="h1", T=3, N=4)]),
    ("lengths", "lengths at the coordinator: an honest party was named", [named]),
]
idle = [
    ("request kind", "the kind in the request alone", [P(ahead, by="back", how="tag", timed=True)]),
    ("conf kind", "the kind in the first confirmation alone", [P(ahead, by="back", how="tag", timed=True)]),
    ("request kind, conf kind", "both kinds, where the confirmation does not hold the time", [P(ahead, by="back", how="tag")]),
    ("conf dealer", "the dealer in the first confirmation, under tags with a key for each dealer", [P(ahead, by="copy", how="tag")]),
    ("conf tested", "the test of the first confirmation, under signed keys, for which the dealer still waits",
     [P(ahead, by=x, form="signed", how="tag" if x in ("back", "shared") else "sig", shared=x == "other", timed=x == "back") for x in ("made", "copy", "other", "old", "back", "shared")]),
    ("kept tested", "the test of the word on an entry, where the first copy comes last", [P(unsent, by=x, gone=False, two=x == "holder", **f) for x in ("made", "old", "set", "holder") for f in forms]),
    ("tag of the cipher", "the tag of the cipher alone, on a stream", each(relayed, hows, by="mauled") + each(relayed, forms, by="mauled string")),
    ("tag inside", "the tag inside a seal alone", each(relayed, hows, by="mauled") + each(relayed, forms, by="mauled string")),
    ("listed", "listed dealers at the reservation alone, for the key of a stranger", [P(stranger, by="host")]),
    ("listed for it", "listed dealers at the taking alone, for the same", [P(stranger, by="host")]),
    *((r, t + ", under signed keys, for a recorded seal from another dealer", each(relayed, hows, by=by, form="signed")) for r, t, by in (("inner digest", "the digest inside", "other"), ("fits", "the fit of the key", "copy"), ("tag of the cipher, tag inside", "both tags", "mauled"))),
    ("string key", "the public key in the string, for a lost holder, an added set or a signature", each(misnamed, forms) + each(added, nows, by="key")),
]
runs = [P(honest, **f, **h, **k) for f in forms for h in hows for k in (dict(), dict(T=2, N=3), dict(two=True), dict(event="crash"), dict(event="copies"), dict(event="silent", N=5, f=1), dict(bad=100))]
runs += [P(honest, form="handing", **h, **k) for h in hows for k in (dict(T=3, N=3), dict(T=2, N=4, sets=[(0, 1), (2, 3)]))]
fails = []


def check(text, ok):
    print(("ok   " if ok else "FAIL ") + text)
    ok or fails.append(text)


def held(n, form, first=False, **k):
    """Step 3 has begun. The network holds back the entry of holder 0 for the set of the cheaters, or all its entries."""
    c = Scene(n, form, **k)
    c.one()
    c.out, c.ek = c.D.go(), c.said["h0"]["keys"][c.v][0] if form == "signed" else c.h.holders[c.v].ek
    c.hand(c.out, skip=[x for x in c.out if x == (0, c.S) or first and x[0] == 0])
    return c


def barred(n, form, first, fall=True):
    """The false entry has the true string, or, as the first at this host, a string that lists one set."""
    c = held(n, form, first)
    fall and c.D.fall()
    c.false(c.D.pk, 0, c.S, dict(c.D.string, sets=(c.S,)) if first else c.D.string, c.D.digest, c.D.name, c.ek), c.hand(c.out), c.finish()
    return c.lacks() == {x for x in c.D.true if x == (0, c.S) or first and x[0] == 0} and not n.key_shows()


def after(n, form, first=False, drop=False, fall=True, **k):
    """The dealer falls after the second time, files its digest again and hands out a false entry. A recorded true seal comes last."""
    c = held(n, form, first, **k)
    drop and (c.finish(), c.h.drop(c.D.own))
    n.now = 30
    c.D.again(), c.h.tick(), fall and c.D.fall()
    r = c.claim(c.D.digest, who=c.D.name)
    c.false(c.D.pk, 0, c.S, c.D.string, c.D.digest, c.D.name, r["keys"][c.v][0] if r and r["keys"] else c.ek)
    form == "handing" or c.h.take(**c.out[0, c.S][1])
    return (c.D.own, 0, c.S) in c.h.disk["entries"] and not c.has(0, c.S) and not n.key_shows()


def back(n, form="listed", fall=True):
    c = held(n, form)
    c.finish(), c.h.drop(c.D.own)
    n.now = 30
    c.h.tick(), fall and c.D.fall(), c.claim(c.D.digest, who=c.D.name), c.h.take(**c.out[0, c.S][1])
    return c.has(0, c.S)


def stopped(n, form, rest=999, fall=True, checks=False):
    """Gives True if no set of holder 0 signs after a load, though all members answer as they can."""
    c = held(n, form)
    c.h.checks = checks
    fall and c.D.fall()
    c.false(c.D.pk, 0, c.S, c.D.string, c.D.digest, c.D.name, c.ek, rest), c.finish(), [(h.load(), h.approve(c.D.own, "m")) for h in c.hosts]
    return not any(c.signs(S, cheat=False) for S in c.D.sets if 0 in S) and c.signs((1, 2, 3), cheat=False)


def shown(n, form="handing", ended=None):
    c = held(n, form, T=3, N=3) if ended != "stored" else Scene(n, form, T=3, N=3)
    ended == "stored" and c.finish()
    if ended == "time":
        n.now = 20
        c.D.again()
    c.D.fall()
    return n.key_shows()


def down(n, form, until):
    c = Scene(n, form)
    c.one(), c.hand(c.D.go(crash=True)), c.D.restart()
    n.now = until
    [h.tick() for h in c.hosts], c.finish()
    return bool(c.D.out) and c.lost()


def wiped(n, lose=True, plant=True):
    """The host loses its pairs after step 1 and keeps its listed keys. The network repeats the true request after that of the false dealer."""
    c = Scene(n)
    c.one()
    out = c.D.go()
    lose and c.h.disk["res"].clear()
    plant and c.plant()
    c.h.reserve(**c.asks["h0"]), c.hand(out), c.finish()
    return c.lost()


def slow(n, form, step, until):
    """The network holds step 1 back from one honest host, or step 3 from all of them, and then delivers all."""
    c = Scene(n, form)
    c.one(skip=("h0",) if step == 1 else ())
    out = c.D.go()
    n.now = until
    [h.tick() for h in c.hosts], c.hand(out or c.D.go()), c.finish()
    return bool(c.D.out) and c.lost()


def once(n, by):
    """With no seal nothing is sent again."""
    c = Scene(n, **single)
    c.one()
    out = c.D.go()
    msg = c.D.handing(number=0, set=c.S, **c.h.begin(**out[0, c.S][1]))
    by == "crash" and c.h.crash()
    by == "repeat" and c.h.begin(**out[0, c.S][1])
    by == "lost" or c.h.take(**msg)
    c.hand(out), c.finish()
    return c.lost()


single = dict(form="handing", T=3, N=3)
limits = [
    ("a dealer that falls before an entry arrives bars this entry, and the key does not show", each(barred, forms, first=False), "no fall", each(barred, forms, first=False, fall=False)),
    ("it bars all entries of the holder if its entry is the first at this host", each(barred, forms, first=True), "no fall", each(barred, forms, first=True, fall=False)),
    ("under listed keys or with no seal it places a false entry after the second time too", [P(after, form="listed"), P(after, **single)],
     "no fall, or signed keys at a host that holds other entries", [P(after, form="listed", fall=False), P(after, fall=False, **single), P(after, form="signed")]),
    ("so it does under signed keys at a host that holds no entry of the deal, since none came or after a drop", [P(after, form="signed", first=True), P(after, form="signed", drop=True)],
     "no fall", [P(after, form="signed", first=True, fall=False), P(after, form="signed", drop=True, fall=False)]),
    ("under listed keys it files the digest again and brings a dropped entry back", [back], "no fall, or signed keys", [P(back, fall=False), P(back, form="signed")]),
    ("with a list a false entry that fails the key check at a load ends all sets of this holder", each(stopped, forms), "no fall, a rest that passes, or the check at the taking too",
     each(stopped, forms, fall=False) + each(stopped, forms, rest=0) + each(stopped, forms, checks=True)),
    ("with no seal a dealer that falls before a handing ends shows this entry, and so the key", [shown], "a fall after the end or the second time, or seals",
     [P(shown, ended="stored"), P(shown, ended="time")] + each(shown, forms)),
    ("a dealer that is down from inside its hand-out up to the second time leaves lost holders", each(down, forms, until=20), "a return before that time", each(down, forms, until=15)),
    ("a host that loses its pairs and keeps its listed keys takes the false deal first", [wiped], "no loss, or no false dealer", [P(wiped, lose=False), P(wiped, plant=False)]),
    ("a network that holds step 1 back up to the first time, or step 3 up to the second, loses holders", each(slow, forms, step=1, until=10) + each(slow, forms, step=3, until=20),
     "a shorter hold", each(slow, forms, step=1, until=9) + each(slow, forms, step=3, until=19)),
    ("with no seal one lost message or a crash of the host inside a handing loses the holder", [P(once, by="lost"), P(once, by="crash")], "no fault, or a repeated message", [P(once, by=None), P(once, by="repeat")]),
    ("a listed key opens a recorded seal after a drop", [P(read, by="dropped")], "signed keys", [P(read, by="dropped", form="signed")]),
]
controls(check, table, idle, runs + [P(named, cheat=False)], make)
for text, plays, other, rest in limits:
    a, b = (sum(bool(p(make(i))) for i, p in enumerate(x)) for x in (plays, rest))
    check("a limit, under all rules: %s: %d of %d; with %s: %d of %d" % (text, a, len(plays), other, b, len(rest)), a == len(plays) and b == 0)
sys.exit(bool(fails))
