"""Keys on small groups as messages between parties, with the tests of Tables A to C of proofs/glaze-group-keys.md.

Run: python3 group_keys_inputs.py   (about three minutes)
1. At 4 of 6 and 5 of 8, a lying coordinator, cheaters, false dealers, other builds and faults play against the tests. Each play must fail under all rules.
With the rule of its row dropped, one play of the row must work, and none in an idle row. 2. At 17 of 25 the same steps make keys in both forms and by a dealer, and sign for a stock ML-DSA-87 verifier.
"""
import sys
from itertools import count

from _group_keys_parties import *

bad = []
PAIRS, TRIPLES, WIDE, WIDE2 = ((1,), (0, 1, 2)), ((3,), (1, 3, 5)), ((5,), (0, 2, 4, 6)), ((6,), (1, 2, 5, 7))      # rows, and T - 1 cheaters
ONE = ((1,), (1,)), ((3,), (0,))      # rows, and one cheater


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def each(body, *where, **more): return [lambda net, x=x: body(net, *x, **more) for x in where or (PAIRS, TRIPLES)]
def known(net, count, size=3): return np.array([Lin(int(x)) for x in net.rng.integers(-size, size + 1, count)], object)
def sign_all(g, size=None): return [g.sign(g.d["rows"][0], S) for S in combinations(g.all, size or g.T) if g.keys(g.d["rows"][0], S)]
def one_honest(g): return tuple(sorted([*g.C, g.good[0]]))
def two_honest(g): return tuple(sorted([*sorted(g.C)[1:], *g.good[:2]]))


def tie(net, rows, C, **more):
    net.alg.n1 = 8
    return Group(net, rows, C, TIED, **more)


def falls(net, rows, C, how="run", signs=False, offsets=False, **more):
    """The view fixes sums on the hidden key beyond its image."""
    g = Group(net, rows, C, **more)
    if not ((g.generate() if how == "run" else g.deal()) and g.load()):
        return False
    if signs:
        sign_all(g)
    return g.shows(offsets)


def long_key(net, rows, C):
    """With no cheater a key is certified and loads, and T parties hold no short preimage."""
    g = Group(net, rows, numbers=dict(noise=999))
    return g.generate() and g.load() and g.barred(range(g.T))


def parts_show(net, rows, C):
    g = Group(net, rows, C)
    return g.generate() and net.fixed([x for i in g.good for x in net.parts[g.rec["salt"], i][:3]]) > 0


def image_shows(net, rows, C):
    g = Group(net, rows, C)
    return g.generate() and net.fixed(list(g.a.image(g.runs[0].A, net.parts[g.rec["salt"], g.good[0]]))) == 2


def short_row(row):
    """The list of a key at 5 of 8 adds a row of another class, whose size is under T. Row 9 (4 of 7) has the scale of the key, and row 8 (4 of 6) another.
    On a list that mixes classes the first row gives key, copies and windows, and the row of a rest gives its weights."""
    def run(net):
        g, S = Group(net, (5, row), (0, 2, 4, 6)), (0, 1, 2, 4)
        return g.generate() and g.load() and g.keys(row, S) and g.sign(row, S) is not None and g.shows(True)
    return [run]


def mixed(net, rows, C):
    """The list mixes h at one T and N, and all sets sign on each row."""
    g = Group(net, rows, C)
    return g.generate() and g.load() and [g.sign(r, S) for r in rows for S in combinations(g.all, net.table.rows[r]["size"]) if g.keys(r, S)] and g.shows(True)


def late_verdict(net, rows, C, row=None, size=None):
    """A rest meets its first check under a live key: on a row that is not listed, or for a set of another listed size."""
    net.fail = set(rows) if row is None else set()
    g = Group(net, rows, C)
    if not (g.generate() and g.load()):
        return False
    seen = set(net.verdicts)
    g.keys(row or rows[0], tuple(range(size or net.table.rows[row or rows[0]]["size"])))
    return not set(net.verdicts) <= seen


def two_seeds(net, rows, C):
    """A cheater deals unlike seeds to two honest holders, and a key is certified."""
    g = Group(net, rows, C)
    U = next(U for x, U in enumerate(combinations(g.all, g.h)) if U[x % g.h] in C and len(set(U) - set(C)) == 2)
    c, j = next(iter(set(U) & set(C))), max(set(U) - set(C))
    return g.generate({c: dict(seed={(U, j): ZERO})})


def shifted(net, rows, C, forge=False, version=PLAIN):
    """The coordinator alone adds the points of a polynomial to one sent point of each party."""
    g = tie(net, rows, ()) if version == TIED else Group(net, rows)
    d = known(net, g.a.n1 + (8 if version == TIED else 0), 3 if version == TIED else 9000)

    def hook(no, j, every, parts):
        if no == 4:
            l = next(l for l, x in parts.items() if x[0])
            e = g.a.pack(parts[l][0]["v"] + d)
            parts[l] = e, H("agree", g.runs[j].salt, l, j, 0, 0, e) if forge else parts[l][1]
        return every, parts
    return g.generate(hook=hook) and g.barred(range(g.T))


def builds(net, rows, C, build):
    g = Group(net, rows, C, builds={min(set(range(8)) - set(C)): build})
    return g.generate() and g.load() and bool(sign_all(g)) and (g.over() if build == "order" else g.shows(True))


def planted(g, u): return not g.net.centred(g.rec["t"]["v"] - g.a.image(g.a.matrix(g.rec["rho"]), u)).any()


def plant(net, rows, C, how):
    """Plain form. The record holds the image of a vector that the adversary picked."""
    g = Group(net, rows, C if how == "last" else ())
    u, fake = known(net, 5), {}

    def hook(no, j, every, parts):
        r = g.runs[j]
        goal = g.a.image(r.A, u) if no > 3 else None
        if how == "list" and no > 3:
            ops = [(g.a.pack(goal * (l == 0)), ZERO) for l in g.all]
            every = [(H("commit", r.sid, l, x),) for l, x in enumerate(ops)] if no == 4 else [(x,) for x in ops]
        if how != "list" and no == 5:
            at = j if how == "own" else min(C)
            every[at] = ((g.a.pack(goal - sum(x[0][0]["v"] for l, x in enumerate(every) if l != at)), ZERO),)
        return every, parts
    return g.generate(hook=hook) and planted(g, u)


def bent(net, rows, C, what, version=PLAIN):
    """A second form in bytes, or a point where none is due. The move works if the key shows."""
    g = tie(net, rows, C) if version == TIED else Group(net, rows, C)
    c = min(C)

    def hook(no, j, every, parts):
        if what == "due" and no == 4 and j != c and parts[c][0] is None:
            e = g.a.pack(known(net, g.a.n1))
            parts[c] = e, g.runs[c].agree(c, j, e)
        if what == "z" and no == 6:
            every[c] = every[c][0], dict(every[c][1], over=1)
        if what == "image" and no == 3 + (version == TIED) + 1:
            g.runs[c].op = dict(g.runs[c].op[0], over=1), g.runs[c].op[1]
            every[c] = (H("commit", g.runs[c].sid, c, g.runs[c].op), *every[c][1:])
        if what == "image" and no == 5 + (version == TIED):
            every[c] = (g.runs[c].op, *every[c][1:])
        return every, parts
    return g.generate({c: dict(over=what == "point")}, hook) and g.load() and bool(sign_all(g)) and g.shows(True)


def two_lists(net, rows, C):
    """Two honest parties take unlike commitments at corrupt places, whose openings have one sum."""
    g = Group(net, rows, C)
    a, b, d = *sorted(C)[:2], known(net, 2)

    def hook(no, j, every, parts):
        if no > 3 and j == g.good[0]:
            for c, sign in ((a, 1), (b, -1)):
                op = g.a.pack(g.runs[c].op[0]["v"] + d * sign), ZERO
                every[c] = (H("commit", g.runs[c].sid, c, op),) if no == 4 else (op,)
        return every, parts
    return g.generate(hook=hook) and g.load() and bool(sign_all(g)) and g.shows(True)


def replay(net, rows, C):
    """Two starts with one count and one string of bytes. The first run is left after round 4, and one cheater commits on its openings."""
    g, u, c = Group(net, rows, C), known(net, 5), min(C)
    g.start(count=7, bytes=b"b" * 32)
    g.go(2, last=4)
    seen = sum(x[0][0][0]["v"] for l, x in enumerate(g.sent[3]) if l != c)
    g.start(count=7, bytes=b"b" * 32)

    def hook(no, j, every, parts):
        if no > 3:
            op = g.a.pack(g.a.image(g.runs[j].A, u) - seen), ZERO
            every[c] = (H("commit", g.runs[j].sid, c, op),) if no == 4 else (op,)
        return every, parts
    return g.go(2, hook) and planted(g, u)


def spent(net, rows, C):
    """The coordinator alone starts runs until the count is at its cap."""
    g = Group(net, rows)
    g.p[0].approve(g.d, "runs")
    [Run(g.p[0]).one(did=g.did) for _ in range(CAP)]
    return not g.generate()


def past_cap(net, rows, C):
    """With no cheater, each request names the count 1. The start after the cap gives a key that loads."""
    g = Group(net, rows)
    for _ in range(CAP + 1):
        g.start(count=1)
        done = g.go(2)
    return done and g.load() and all(p.disk["count"] > CAP for p in g.p)


def run_on_deal(net, rows, C, seen=False):
    """The description is approved for a dealer. A run on it, with false points from one cheater, gives a key that loads, and each set of T honest parties is barred.
    With seen the move works only if a verifier takes this key."""
    g, c, use = Group(net, rows, C), C[0], Dealer(net).vk
    false = {j: known(net, 3, 9000) for j in g.good if (j - c) % g.N >= g.T}
    done = g.generate({c: dict(point=false)}, use=use) and g.load() and all(g.barred(S) for S in combinations(g.good, g.T))
    return done and (not seen or bool(offer(g, g.rec, g.cert, use=use)))


ROUNDS = (("one class", "one class for a list; on a row of another class and the same scale an honest party answers in a set under T, and the key shows beside the offsets", short_row(9)),
          ("one class, scale", "one class, with the scale in (V1); the same, on a row of another scale", short_row(8)),
          ("one class", "one class, on lists that mix h alone; weights for another h meet the copies, and the key shows beside the offsets", each(mixed, ((1, 3), (0, 1, 2)), ((3, 8), (1, 3, 5)), ((5, 6), (0, 2, 4, 6)))),
          ("use", "the use, at a run; a key with a veto of one cheater loads on the description of a dealer", each(run_on_deal, *ONE)),
          ("own numbers", "numbers from the code; copies of width zero or weights of zero give the key",
           each(falls, signs=True, numbers=dict(wide=0)) + each(falls, signs=True, numbers=dict(weights={(1, 1): Fr(0)}))),
          ("own numbers", "the same; under a wide noise the key is long, with no cheater", each(long_key)),
          ("own count, own bytes", "count and bytes from the host; a second start repeats the first, and one cheater plants a key", each(replay, ((1,), (2,)), ((3,), (5,)), ((5,), (1,)))),
          ("own count", "the count alone; a key past the cap on runs loads, with no cheater", each(past_cap)),
          ("approved start", "an approval for each start; the coordinator alone spends all counts", each(spent)),
          ("dealer member", "a member deals the seed of a set; with party x mod N as its dealer the key shows", each(falls)),
          ("points from one", "points from 1; a cheater at the point 0 reads honest parts", each(parts_show, PAIRS, WIDE)),
          ("derived count", "T - 1 derived points; with T - 2 the cheaters read the key", each(falls)),
          ("set in label", "the set in the label of a copy; the key shows", each(falls, PAIRS, WIDE, WIDE2, signs=True)),
          ("check", "(G5); a rest fails under a live key", each(lambda net, rows, C: (lambda g: net.fail.update(rows) or g.generate() and g.load() and not g.keys(rows[0], one_honest(g)))(Group(net, rows, C)))),
          ("direction", "a direction in points; sums on honest parts show", each(parts_show, WIDE, WIDE2)),
          ("cover", "a cover on each sent point; the key shows", each(falls)),
          ("image masks", "masks on images; one honest image shows", each(image_shows)),
          ("same, root in agree, sum in agree", "(G4), and the root and Sum in agree; unlike seeds under a certificate", each(two_seeds, TRIPLES, WIDE)),
          ("agree", "the test of agree; the coordinator alone keeps a veto", each(shifted)),
          ("point in agree", "the sent point in agree; the same", each(shifted)),
          ("root in agree, sum in agree", "a secret in agree; the coordinator forms the tag, and the same", each(shifted, forge=True)),
          ("sum in agree", "Sum in agree; a build with the other sign, and the key shows beside the offsets", each(builds, build="sign")),
          ("sum in agree", "the same; a build with other windows, and more copies than the budget counts", each(builds, WIDE2, ((6,), (0, 1, 2, 3)), build="order")),
          ("own com", "the own com; the coordinator alone plants a key", each(plant, how="list")),
          ("own opening", "(G7) at the own place; the same", each(plant, how="own")),
          ("openings", "(G7) at other places; one cheater plants a key", each(plant, ((1,), (2,)), ((3,), (5,)), how="last")))
IDLE = (("listed rows", "the refusal of further rows", [lambda net: falls(net, (15,), (0, 1), signs=True, offsets=True)]),
        ("cd", "the test of cd, on a build with other weights that meet (1)", each(builds, build="weights")),
        ("one class", "one class on a row of another scale, since (V1) refuses", short_row(8)),
        ("scale", "the scale in (V1) alone, since (L2) refuses in round 1", short_row(8)),
        ("use", "the use, if a verifier must take the key, since it asks for the word of the dealer", each(run_on_deal, *ONE, seen=True)),
        ("dealer rank", "the rank x mod h, against x mod m, since a seed with no dealer ends the run in round 2", each(falls, ((1,), (1, 3, 5)), ((6,), (0, 3, 4, 7)), WIDE2, signs=True)),
        ("own count", "the own count alone, if a key must be planted, since fresh bytes part the runs", each(replay, ((1,), (2,)), ((3,), (5,)))),
        ("own bytes", "the own bytes alone", each(replay, ((1,), (2,)), ((3,), (5,)))),
        ("own seed", "the own seed, with no copied run", each(falls, signs=True, offsets=True)),
        ("same", "(G4) alone", each(two_seeds, TRIPLES, WIDE)),
        ("root in agree", "the root in agree alone", each(two_seeds, TRIPLES, WIDE) + each(shifted, forge=True)),
        ("point due", "the formed place of a point", each(bent, what="due")),
        ("point range", "the range of a point", each(bent, what="point") + each(bent, what="point", version=TIED)),
        ("image range", "the range of an image", each(bent, what="image") + each(bent, what="image", version=TIED)),
        ("z range", "the range of z", each(bent, what="z", version=TIED)),
        ("com in list", "the commitments in lst, with no copied run", each(two_lists)))


def offer(g, rec, cert=(), word=b"", use="runs", kid=None):
    """With no kid, the verifier is given that of the record, so that the other tests stand alone."""
    v = Verifier(g.net, "verifier")
    v.d, v.use, v.kid = g.d, use, kid or H("id", rec)
    return v.take(record=rec, certificate=cert, word=word)


def false_record(g, u, **change):
    rho = g.net.rng.bytes(32)
    return dict(did=g.did, sid=ZERO, lst=ZERO, salt=ZERO, rho=rho, t=g.a.pack(g.a.image(g.a.matrix(rho), u))) | change


def stranger(net, rows, C, use, lst):
    """A verifier takes a record of a stranger, with no certificate and no word of the dealer."""
    g = Group(net, rows)
    return bool(offer(g, false_record(g, known(net, 5), lst=lst), use=use if use == "runs" else Dealer(net).vk))


def other_deal(net, rows, C):
    """The honest dealer has also dealt to a committee of cheaters. Its word on this key goes to a verifier of the first committee."""
    g, z = Group(net, rows), Group(net, rows, range(6))
    g.deal(), z.deal(Dealer(net, sk=g.dealer.sk))
    return bool(offer(g, *z.dealer.announce().values(), use=g.dealer.vk))


def same_bytes(net, rows, C):
    g, z, b = Group(net, rows), Group(net, rows, range(6)), net.rng.bytes(32)
    return g.deal(bytes=b) and z.deal(Dealer(net, sk=g.dealer.sk), b) and g.shows()


def late_read(net, rows, C):
    g = Group(net, rows)
    return g.deal() and (net.tell(*g.dealer.left) or g.shows())


def leaks(g, S, row=None, **more):
    """After S has answered, the key shows beside the offsets. Or one of two honest signers has a hidden share, and its nonce shows beside the key."""
    row = row or g.d["rows"][0]
    if not g.keys(row, S, **more):
        return False
    g.sign(row, S)
    good = [j for j in set(S) if j in g.good and (g.count, j) in g.net.masks]
    hidden = lambda j: g.net.fixed(list(g.p[j].tested[row, S]["share"])) < g.a.n1
    bare = lambda j: g.net.fixed(list(g.net.nonces[g.count, j]), g.secret(), g.net.offsets(g.rec["salt"], g.good)) > 0
    return len(good) > 1 and any(hidden(j) and bare(j) for j in good) or g.shows(True)


def false_body(net, rows, C, how, key=False):
    """A stranger forms a string for an honest place from the public record and values of its own. It comes before the true entry, or by one write to the store with no read.
    The move works if the string loads and gives keys, and T shares with it give no short preimage. With key it works only if T - 1 cheaters then read the key."""
    g, x = Group(net, rows, C if key else ()), Dealer(net, True)
    j = g.good[0]
    g.deal(take=False) if how == "entry" else g.generate()
    x.read(g.d)
    x.sid, x.salt, x.seeds = g.rec["sid"], g.rec["salt"], {U: x.fresh() for U in x.holders() + [(j,)] if j in U}
    string, S = x.string(j, g.rec, x.body(j, g.kid, known(net, 3, 9000))), tuple(range(g.T))
    if how == "entry":
        g.p[j].take(**g.entries[j] | dict(sealed=net.seal(ZERO, string, g.p[j].public)))
        [p.take(**e) for p, e in zip(g.p, g.entries)]
    else:
        g.p[j].disk["string", g.kid, j]["string"] = string
    return g.load() and (any([leaks(g, S) for S in combinations(g.all, g.T)]) if key else g.keys(rows[0], S) and g.barred(S))


def second_dealer(net, rows, C, how):
    """A dealer that the hosts list for another description deals under the protected one, or copies its public key after the hand-out."""
    g, liar = Group(net, rows), Dealer(net, True)
    z = Group(net, rows)
    z.p, z.d = g.p, g.d | dict(sets=(tuple(range(g.T)),))
    z.did = H("description", z.d)
    [p.approve(z.d, liar.vk) for p in g.p]
    if how == "plant":
        [p.approve(g.d, Dealer(net).vk) for p in g.p]
        liar.approved[g.did] = g.d
        digest = liar.deal(did=g.did)
        return all([p.reserve(dealer=liar.vk, digest=digest) and p.take(**e) for p, e in zip(g.p, liar.hand())])
    if how == "confirm":      # the network holds the digests back and confirms in place of the hosts
        g.dealer = x = Dealer(net)
        x.approved[g.did] = g.d
        [p.approve(g.d, x.vk) for p in g.p]
        digest = x.deal(did=g.did)
        if not all([x.confirm(i=i, word=b"yes") for i in g.all]):
            return False
        g.entries, g.rec = x.hand(), x.rec
    else:
        g.deal(take=False)
    z.deal(liar, take=False)
    liar.rec = liar.rec | dict(rho=g.rec["rho"], t=g.rec["t"])
    liar.strings = [liar.string(x["i"], liar.rec, x["body"]) for x in liar.strings]
    [p.reserve(dealer=liar.vk, digest=H("reserve", liar.vk, g.rec["rho"], g.rec["t"])) and p.take(**e) for p, e in zip(g.p, liar.hand())]
    how == "confirm" and [p.reserve(dealer=x.vk, digest=digest) for p in g.p]
    return not any([p.take(**e) for p, e in zip(g.p, g.entries)])


def dealer_fault(net, rows, C):
    g, x = Group(net, rows, C), Dealer(net)
    x.fault = {g.good[0]: net.alg.uniform(net, ZERO, 3) + net.alg.uniform(net, b"f" * 32, 3)}
    return g.deal(x) and g.barred(two_honest(g))


def old_key(net, rows, C, how):
    """Two keys stand under one description, and the verifier is offered the one that is not in use."""
    g = Group(net, rows, C)
    if how == "run":
        old = g.generate() and (g.rec, g.cert)
        return g.generate() and bool(offer(g, *old, kid=g.kid))
    old = g.deal() and g.dealer.announce()
    return g.deal(Dealer(net, sk=g.dealer.sk)) and bool(offer(g, *old.values(), use=g.dealer.vk, kid=g.kid))


def stopped(net, rows, C):
    """A check fails in Keys after a fault, and the process starts again."""
    g = Group(net, rows, C)
    g.generate(), g.load(), net.fail.update(rows), g.keys(rows[0], one_honest(g))
    seen = len(net.verdicts)
    g.p[g.good[0]].restart(), g.load(), g.p[g.good[0]].ok.add(two_honest(g)), g.p[g.good[0]].keys(row=rows[0], set=two_honest(g))
    return len(net.verdicts) > seen


def placed(net, rows, C):
    c, h = sorted(C), [j for j in range(6) if j not in C]
    sets = sorted(tuple(sorted(x)) for x in (c + h[1:2], c + h[2:], c[1:] + h[1:], c[:2] + h[::2]))
    g = Group(net, rows, C, sets=sets)
    return g.generate() and g.load() and any([leaks(g, S) for S in sets])


def swapped(net, rows, C):
    """A cheater passes its own entry, with the tag of the dealer, to an honest party."""
    g = Group(net, rows, C)
    g.deal(take=False)
    j, c = g.good[0], min(C)
    e = g.entries[c] | dict(sealed=net.seal(ZERO, g.dealer.strings[c], g.p[j].public))
    [g.p[x].take(**(e if x == j else g.entries[x])) for x in g.all], g.p[j].take(**g.entries[j])
    return g.load() and bool(sign_all(g)) and g.shows(True)


def again(net, rows, C):
    g = Group(net, rows, C)
    return g.deal() and all([p.take(**e) for p, e in zip(g.p, g.entries)]) and g.load() and bool(sign_all(g)) and g.shows(True)


def import_run(net, rows, C):
    """The named dealer is false and puts another lst in its record."""
    g = Group(net, rows, C)
    g.deal(Dealer(net), take=False)
    x = g.dealer
    g.rec = x.rec = x.rec | dict(lst=b"1" * 32)
    g.kid, x.strings = H("id", x.rec), [x.string(y["i"], x.rec, y["body"]) for y in x.strings]
    return all([p.take(**e) for p, e in zip(g.p, x.hand())]) and g.load()


def changed(net, rows, C, when, what):
    """A fault changes the share or a seed of an honest party, before Load or after it. Or a later process runs another build."""
    g = Group(net, rows, C)
    j = g.good[0]
    g.generate()
    x = g.p[j].disk["string", g.kid, j]["string"]
    when == "after" and g.load()
    seen = set(net.verdicts)
    if what == "share":
        x["body"]["share"] = g.a.pack(g.a.zeros(3))
    if what == "seed":
        x["body"]["seeds"][tuple(g.good[:g.h])] = b"7" * 32
    if what == "build":
        g.p[j].build = "sign"
    if when == "before" and not g.load():
        return False
    return leaks(g, two_honest(g)) if what == "share" else bool(sign_all(g)) and (g.shows(True) if what == "build" else not set(net.verdicts) <= seen)


def asked(net, rows, C, how):
    """A request for keys that the application approves with no test of its own."""
    listed = how in ("unlisted", "entry")
    c, h = sorted(C), [j for j in range(6) if j not in C]
    sets = sorted([tuple(sorted(c + h[:1])), tuple(sorted(c[1:] + h[:2])), tuple(sorted(c[1:] + [h[0], h[2]]))]) if listed else ()
    g = Group(net, rows + ((rows[0] + 1,) if how == "weights" else ()), C, sets=sets)
    if not (g.generate() and g.load()):
        return False
    other = lambda S: {h[0]: dict(entry=next(a for a, x in enumerate(g.p[h[0]].sets(h[0])) if x != S))}
    if how == "weights":
        return leaks(g, one_honest(g), told={h[0]: dict(size=6)})
    if how == "points":
        return leaks(g, two_honest(g), told={h[0]: dict(points=tuple(sorted(c + h[:1])))})
    if how == "entry":
        return leaks(g, one_honest(g), told=other(one_honest(g)))
    S = tuple(sorted(c[:2] + h[:2] if how == "unlisted" else c[1:] + h[:1] + dict(short=[], itself=h[:1], twice=c[1:2], past=[6])[how]))
    if how in ("twice", "past"):      # (V1) finds a repeated or missing pair key later
        seen = set(net.verdicts)
        g.keys(rows[0], S)
        return not set(net.verdicts) <= seen
    return leaks(g, S, told={j: dict(entry=0) if how == "unlisted" else dict(size=g.T) for j in h} if how in ("unlisted", "short") else {})


def bare(net, rows, C):
    g = Group(net, rows, C)
    return g.generate() and g.load() and leaks(g, two_honest(g))


def other_mu(net, rows, C):
    g = Group(net, rows, C)
    S = one_honest(g)
    return g.generate() and g.load() and g.keys(rows[0], S) and g.sign(rows[0], S, mu=b"u" * 32) is not None and net.released == b"u" * 32 and H(g.p[g.good[0]].a.digest(g.rec, b"m")) != net.used


STORE = (("set of draw", "the set in each draw of a dealer; cheaters hold all seeds, and the key shows", each(falls, how="deal", signs=True)),
         ("set of draw, kind of draw", "set and kind; the record gives the seeds to anyone", each(falls, ((1,), ()), ((3,), ()), how="deal")),
         ("did in key", "did in the key of a deal; repeated bytes for a committee of cheaters give the key", each(same_bytes)),
         ("dealer degree", "the dealer's test of degree; after a fault a set signs nothing", each(dealer_fault)),
         ("confirm", "the test of a confirmation; a copied public key bars the true deal", each(second_dealer, how="confirm")),
         ("erase key", "the erasure of this key; a later read gives the key", each(late_read)),
         ("erase channel", "the erasure of the keys of the channels; the same", each(late_read)),
         ("entry tag", "the tag on an entry; a false body loads in place of the true one", each(false_body, how="entry")),
         ("named dealer", "the named dealer; all hosts take the key of another dealer", each(second_dealer, how="plant")),
         ("reserved", "the digest of G11; a copied public key bars the true deal", each(second_dealer, how="copy")),
         ("keyed tag", "the keyed tag at Load, against one write, which the model bars; a false body loads", each(false_body, how="write")),
         ("tag again", "(G9) in Keys; a changed share signs, and the key shows beside the offsets", each(changed, when="after", what="share")),
         ("tag again, drawn", "(G9) and (G11) in Keys; a changed seed signs on rests that met no check before the key stood", each(changed, when="after", what="seed")),
         ("drawn", "(G11); a later build with the other sign, and the key shows beside the offsets", each(changed, when="after", what="build")),
         ("listed row", "a listed row; a rest meets its first check under a live key", each(late_verdict, PAIRS, row=7) + each(late_verdict, TRIPLES, row=4)),
         ("below", "members below N; the same", each(asked, how="past")),
         ("rises", "a rising set; the same, on a set that repeats a cheater", each(asked, how="twice")),
         ("size", "the size of the row, in Keys; the same, on a set of another listed size", each(late_verdict, ((1, 2), (0, 1, 2)), row=1, size=6) + each(late_verdict, ((3, 4), (1, 3, 5)), row=3, size=6)),
         ("mark kept", "the mark of a stop on disk; new verdicts after a restart", each(stopped)),
         ("size, own weights", "the size of the row, in Keys and at the request, with the weights for the size of the set; on a set under T the key shows beside the offsets", each(asked, how="short")),
         ("rises", "a rising set, in Keys and at the request; the same, on a set that repeats the honest signer", each(asked, how="itself")),
         ("own entry", "the entry of the set; the same", each(asked, how="entry")),
         ("entry place", "its place among the sets that hold the party; the same", each(placed, PAIRS, TRIPLES, ((1,), (3, 4, 5)))),
         ("own weights", "the weights for the size of the set; the same", each(asked, how="weights")),
         ("own points", "the Lagrange weight on the set; the same", each(asked, how="points")),
         ("response masks", "masks on a response; one honest response shows", each(bare)),
         ("whole mask", "a mask on each value; a part of it shows", each(bare)),
         ("mu", "mu from the approved message; a release on another", each(other_mu)),
         ("certificate", "the certificate; a verifier takes a planted record", each(stranger, use="runs", lst=b"1" * 32)),
         ("verifier form", "the form from the use, at a verifier; the same, on zeros for lst", each(stranger, use="runs", lst=ZERO)),
         ("dealer word", "the word of the named dealer; the same", each(stranger, use="deal", lst=ZERO)),
         ("named kid", "the kid in use; a verifier takes the other key", each(old_key, PAIRS, how="run") + each(old_key, PAIRS, how="deal")),
         ("did", "did in a record; a verifier takes the key of another committee", each(other_deal)))
IDLE += (("kind of draw", "the kind of a draw alone", each(falls, how="deal", signs=True, offsets=True)),
         ("entry tag", "the tag on an entry, if only the key counts, since a hidden mask stays beside a false body", each(false_body, how="entry", key=True)),
         ("keyed tag", "the keyed tag on a fault, since (G9) refuses at Load", each(changed, when="before", what="share")),
         ("listed set", "a listed set, since an unlisted set has no entry", each(asked, how="unlisted")),
         ("size", "the size alone on a set under T, since it has no weights", each(asked, how="short")),
         ("own place", "the own keys at an import", each(swapped)),
         ("no string", "the refusal of a second string", each(again)),
         ("zero at import", "zeros for lst at an import", each(import_run)))


def kernel(g, P, long=True):
    """A long vector whose image is zero. With P it also lies in the kernel of P."""
    A, n = g.runs[0].A.astype(object), g.a.n1
    rows = [list((p[:n] - p[n:].dot(A)) % PRIME) for p in P] if P is not None else []
    lead = []
    for r in range(len(rows)):
        c = next(c for c in range(n) if rows[r][c])
        rows[r] = [x * pow(int(rows[r][c]), -1, PRIME) % PRIME for x in rows[r]]
        rows = [y if k == r else [(a - y[c] * b) % PRIME for a, b in zip(y, rows[r])] for k, y in enumerate(rows)]
        lead.append(c)
    free = next(c for c in range(n) if c not in lead)
    x = np.zeros(n, object)
    x[free] = 9001
    for r, c in enumerate(lead):
        x[c] = -9001 * rows[r][free] % PRIME
    return np.array([Lin(int(v)) for v in [*x, *(-A.dot(x)), *[0] * g.a.K]], object)


def honest_set(g): return g.good[:g.T]


def veto(net, rows, C, how, **more):
    """One cheater, and a certificate on a key for which T honest parties hold no short preimage."""
    g = tie(net, rows, C, **more)
    c, q = C[0], PRIME

    def move(no, j, parts, v):      # the cheater deals a polynomial with v added at 0
        r = g.runs[c]
        if parts.get(c) and parts[c][0]:
            e = g.a.pack(g.sent[2][c][1][j][0]["v"] + v[:r.wide()] * weight(list(r.f), 0, r.x(j), q))
            parts[c] = e, r.agree(c, j, e)
        if j == c:
            r.f[0] = g.base + v[:r.wide()]

    def short(j): return {0: known(net, g.a.K, 0)} | {x + 1: g.sent[4][x][0][1]["v"] if x == j else g.free[x] for x in [j, *[x for x in g.all if x != j][:g.T - 2]]}

    def hook(no, j, every, parts):
        if no == 3 and how == "named":      # the coordinator puts cm2 on coins of its own at all places
            every = [(x[0], H("later", g.did, l, H(l))) for l, x in enumerate(every)]
        if no == 5 and how in ("named", "all"):
            every = [(x[0], H(l)) for l, x in enumerate(every)]
        if no == 4:
            g.base = getattr(g, "base", g.runs[c].f[0])
            coins = [*map(H, g.all)] if how in ("named", "all") else [x[0] for x in every] if how == "early" and every[0] else None
            P = coins and g.a.project(H("project", g.runs[c].sid, coins))
            if how != "image":
                move(no, j, parts, kernel(g, P) if how != "tries" else np.array([Lin(x) for x in [0] * g.a.n1 + [9001, 5003] + [0] * g.a.K], object))
        if no == 5 and how == "tries":      # one matrix in 4,096 has zeros at both places of the long part
            P = lambda x: g.a.project(H("project", g.runs[c].sid, [x if l == c else y[1] for l, y in enumerate(every)]))
            g.coin = getattr(g, "coin", None) or next(x for x in map(H, count()) if not P(x)[:, g.a.n1:].any())
            every[c] = every[c][0], g.coin
        if no == 6 and how in ("own z", "list", "fit"):
            g.free = getattr(g, "free", [known(net, g.a.K, 9000) for _ in g.all])
            f = short(j if how == "list" else 0) if how != "own z" else {0: known(net, g.a.K, 0)}
            if how == "fit":
                first = {x + 1: g.sent[4][x][0][1]["v"] for x in range(g.T) if x != c} | {0: known(net, g.a.K, 0)}
                every[c] = every[c][0], g.a.pack(through(first, c + 1, q))
            else:
                every = [(x[0], g.a.pack(through(f, l + 1, q))) for l, x in enumerate(every)]
        return every, parts
    if how == "twice":      # the first pass stops after round 5, where P shows
        g.start(), g.go(2, hook, last=5)
        P, g.sent = g.runs[c].P, g.sent[:3]
        done = g.go(4, lambda no, j, every, parts: (no == 4 and move(no, j, parts, kernel(g, P)), every, parts)[1:])
    else:
        done = g.generate({c: dict(image=known(net, 2, 9000))} if how == "image" else {}, hook, PLAIN if how == "plain" else None)
    return done and g.barred(honest_set(g))


def unlike(net, rows, C, how):
    """Two honest parties apply unlike matrices, a key is certified, and the openings show sums on it."""
    g = tie(net, rows, C, builds={min(set(range(6)) - set(C)): "rows"} if how == "build" else {})
    c, h, other = min(C), g.good[0], b"o" * 32

    def hook(no, j, every, parts):
        if j == h and no == 3 and how == "late":
            every[c] = every[c][0], H("later", g.did, c, other)
        if j == h and no == 5 and how != "build":
            at = h if how == "own" else c
            every[at] = every[at][0], other
        if no == 6:      # the cheaters fit their values around the honest ones
            f = {0: known(net, g.a.K, 0)} | {x + 1: every[x][1]["v"] for x in g.good}
            every = [x if l in g.good else (x[0], g.a.pack(through(f, l + 1, PRIME))) for l, x in enumerate(every)]
        return every, parts
    return g.generate(hook=hook) and g.shows()


def tied_falls(net, rows, C, **more):
    g = tie(net, rows, C, **more)
    return g.generate() and g.shows()


def tied_plant(net, rows, C):
    """The coordinator alone lists its own commitments, and relays the true z."""
    g = tie(net, rows, ())
    u = known(net, 10)

    def hook(no, j, every, parts):
        if no > 4:
            ops = [(g.a.pack(g.a.image(g.runs[j].A, u)), ZERO) for l in g.all]
            every = [(H("commit", g.runs[j].sid, l, x) if no == 5 else x, y[1]) for l, (x, y) in enumerate(zip(ops, every))]
        return every, parts
    return g.generate(hook=hook) and planted(g, u)


def no_certificate(net, rows, C, **more):
    """The first honest opening shows the hidden image. The cheaters commit anew toward the others, who store a planted key and load it with no certificate."""
    g = tie(net, rows, C)
    g.start()
    g.go(2, last=4)
    first, rest, u = g.good[0], g.good[1:], known(net, 10)
    g.step(5, first, *g.reply(5, first))
    if net.fixed([x for l in g.good for x in g.runs[l].op[0]["v"]]) < 2 * g.T - 2 * len(C) + 2 * (len(g.good) - 1):
        return False
    f = {0: g.a.image(g.runs[0].A, u)} | {l + 1: g.runs[l].op[0]["v"] for l in g.good}
    ops = {c: (g.a.pack(through(f, c + 1, PRIME)), ZERO) for c in C}
    sent = {j: g.step(5, j, [(H("commit", g.runs[j].sid, l, ops[l]), x[1]) if l in C else x for l, x in enumerate(g.reply(5, j)[0])], {}) for j in [*rest, *C]}
    every = [(g.runs[l].op, g.runs[l].z) if l == first else (ops.get(l, sent[l][0][0]), sent[l][0][1]) for l in g.all]
    if None in [g.step(6, j, every, {}) for j in rest]:
        return False
    g.rec, g.kid = g.runs[rest[0]].rec, g.runs[rest[0]].kid
    return g.load(rest, **more) and planted(g, u)


def tied_deal(net, rows, C):
    g = tie(net, rows, C)
    net.alg.n1 = 3
    return g.deal() and g.load() and bool(sign_all(g)) and g.shows(True)


TIES = (("version", "the rounds from the version; on a request for the plain rounds one cheater keeps a veto", each(veto, *ONE, how="plain")),
        ("own numbers", "screen and bar from the code; a screen of zero shows the projection, and under a wide bar one cheater keeps a veto",
         each(tied_falls, numbers=dict(screen=0)) + each(veto, *ONE, how="long", numbers=dict(bar=999))),
        ("whole cover", "covers on all polynomials; the second part shows", each(tied_falls, ((1,), (1, 3, 5)), TRIPLES)),
        ("probe", "P u in lst; two builds apply unlike matrices, a key is certified, and sums on it show", each(unlike, how="build")),
        ("cm holds later, probe", "cm2 in cm, with P u; the same under one build", each(unlike, how="late")),
        ("later, probe", "the second coins at other places, with P u; the same", each(unlike, how="other")),
        ("own later, probe", "the second coin at the own place, with P u; the same", each(unlike, how="own")),
        ("later", "the second coins at other places; one cheater tries coins until a long part passes, and keeps a veto", each(veto, *ONE, how="tries")),
        ("cm holds later", "cm2 in cm; the coordinator names all second coins, and one cheater fits its part to the kernel and keeps a veto", each(veto, *ONE, how="named")),
        ("later, own later", "the second coins at all places; the same, with no tries", each(veto, *ONE, how="all")),
        ("coin after points", "the second coin after the points; one cheater fits its part to the kernel and keeps a veto", each(veto, *ONE, how="early")),
        ("in order", "each round once; the same on a second round 4", each(veto, *ONE, how="twice")),
        ("own com", "the own com in round 5; the coordinator alone plants a key", each(tied_plant)),
        ("image degree", "the degree of the images; one cheater keeps a veto", each(veto, *ONE, how="image")),
        ("size at zero", "the size at 0; the same", each(veto, *ONE, how="long")),
        ("z degree", "the degree of z; the same", each(veto, *ONE, how="fit")),
        ("own z", "the own z; the same", each(veto, *ONE, how="own z")),
        ("z in list", "z in lst; the same", each(veto, *ONE, how="list")),
        ("form", "the form of Load from the record; all honest parties but one load a planted key", each(no_certificate, short=True)),
        ("label, zero at load", "the label and the zeros at Load; the same", each(no_certificate)))
IDLE += (("own later", "the second coin at the own place alone, since P u gives another kid", each(unlike, how="own")),
         ("label", "the label alone", each(no_certificate)),
         ("zero at load", "the zeros alone", each(no_certificate)),
         ("plain deal", "the refusal of a deal in the tied version", each(tied_deal)),
         ("point in agree", "the sent point in agree, in the tied form", each(shifted, version=TIED)))


def honest(rows, C, how, sets=()):
    """All listed sets sign after a restart, T shares give a short key, and nothing shows beside the offsets."""
    def run(net):
        g = tie(net, rows, C, sets=sets) if how == "tied" else Group(net, rows, C, sets=sets)
        made = g.deal() if how == "deal" else g.generate()
        [p.restart() for p in g.p]
        todo = [(r, S) for r in rows for S in sets or combinations(g.all, net.table.rows[r]["size"]) if len(S) == net.table.rows[r]["size"]]
        signed = made and g.load() and all(g.keys(r, S) and g.sign(r, S) is not None for r, S in todo)
        seen = offer(g, *g.dealer.announce().values(), use=g.dealer.vk) if how == "deal" else offer(g, g.rec, g.cert)
        return signed and seen and not (net.refused or g.barred(range(g.T)) or g.shows(True) or g.over())
    return run


def free_point(rows, C):
    """Limit 1. A cheater sends a false point in the plain form. The key is certified, its receiver is barred, and nothing shows."""
    def run(net):
        g = Group(net, rows, C)
        c, j = next((c, j) for c in C for j in g.good if (j - c) % g.N >= g.T)
        done = g.generate({c: dict(point={j: known(net, 3, 9000)})}) and g.load() and bool(sign_all(g))
        return done and g.barred([j, *C]) and not g.shows(True)
    return run


def full(row, how, sets, count):
    def run(net):
        net = World(row, (), VECTORS)
        g, a = Group(net, (row,), (), TIED if how == "tied" else PLAIN, sets), VECTORS
        if not ((g.deal() if how == "deal" else g.generate()) and g.load()):
            return False
        for S in sets or [tuple(range(25))]:
            for k in range(count):
                sig = g.keys(row, S) and g.sign(row, S, bytes([k]), 2000)
                if not sig or not a.ml.stock_verify(a.ps, a.key(g.rec), b"", bytes([k]), sig) or a.ml.stock_verify(a.ps, a.key(g.rec), b"", b"other", sig):
                    return False
                SIGNED.append(row)
        return not net.refused
    return run


VECTORS, SIGNED, LOW, HIGH = Vectors(), [], tuple(range(17)), tuple(range(8, 25))
HONEST = [honest(*x) for x in (((1, 2), (0, 1, 2), "run"), ((3, 4), (1, 3, 5), "run"), (*WIDE, "run"), (*WIDE2, "run"), ((1, 2), (0, 2, 4), "deal"), (*WIDE, "deal"),
                               (*PAIRS, "tied"), (*TRIPLES, "tied"), ((3, 4), (0, 1, 2), "run", ((0, 1, 2, 3), (0, 1, 2, 3, 4, 5), (2, 3, 4, 5))),
                               (*PAIRS, "deal", ((0, 1, 3, 4), (1, 2, 4, 5))))]
HONEST += [free_point(*PAIRS), free_point(*TRIPLES), full(13, "run", (LOW, HIGH), 2), full(14, "deal", (LOW,), 3), full(12, "tied", (HIGH,), 2), full(10, "run", (), 3)]

if __name__ == "__main__":
    controls(check, ROUNDS + STORE + TIES, IDLE, HONEST, World)
    check("a stock verifier took %d signatures on four keys at 17 of 25, and none on another message" % len(SIGNED), len(SIGNED) == 12)
    sys.exit(1 if bad else 0)
