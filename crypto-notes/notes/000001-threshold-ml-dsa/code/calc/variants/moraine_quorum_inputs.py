"""An aggregate as a threshold signature, and the check of the half-aggregate, as messages: the attacks of Table C on the rules of Tables A and B of proofs/aggregate-flat-forms.md.

Run: python3 moraine_quorum_inputs.py   (under a minute)
Table B: signatures, hashes and proofs are ideal (_moraine_parts.py). The forms are two layers (two), the flat form with no digest (flat), unregistered keys (any), and the flat form
with the tests on addresses of a form with a digest (dig), whose digest is left out. An address has 10 bits in place of 64. A proof holds 6 votes, and two layers take up to four inner proofs on blocks of 24 keys.
Table A: keys, signatures, challenges and both bounds are those of ML-DSA-65, the proof is ideal, and there is no digest.
Each play runs twice for each of its forms, under all rules and with the rules of its row dropped. The parties and the judge are in _moraine_quorum.py.
Only the verifier and the source test a description, and a stall is one try of the aggregator, which the sender of the bad vote can bring about again.
"""
import sys
from itertools import combinations

from _moraine_quorum import *

M = b"pay"


class Here(World):
    open = frozenset(("forms hash, other strings, from birth, each application, either form, signs set, names it, set code, hash keys, hash weights, hash threshold, hash level, hash sets, hash order, code, hash length, "
                      "votes, once, index, in set, room, most weight, drops, own header, registers itself, registers once, record fits, size from header, distinct addresses, free address, positive, one record, threshold, "
                      "writes hash, hashes body, one message, union, weights from record, distinct keys, members, keys once, in list, set equal, w1 bytes, same values, challenge").split(", "))

    def __init__(n, *a):
        super().__init__(*a)
        n.approved, n.v, n.source = set(), Counter(n), Source(n)


def start(n, honest=3, mine=1):
    ks = spread(n, honest + mine, lambda i: Voter(n, i) if i < honest else n.own())
    return ks[:honest], ks[honest:]


def pk(x): return x.pk if isinstance(x, Voter) else x[1]


def entered(n, members, intakes):
    """Keys enter at one intake, or the last key at a second one. Gives the members whose keys were taken. Plays that do not call this start from distinct addresses."""
    doors = [Intake(n, "intake %d" % i) for i in range(intakes)]
    return [x for j, x in enumerate(members) if doors[-1 if j == len(members) - 1 else 0].enter(name=j, key=pk(x))]


def name(n, label, members, T, form, weights=None, level=1, pre=False, sets="bitmap", late=False, app=0, always=False, **told):
    """A description goes to the members, and to the verifier or the source of its record. It has a code of sets at level 4, or always."""
    d = dict(keys=tuple(map(pk, members)), weights=tuple(weights or [1] * len(members)), threshold=T, level=level, sets=sets if level == 4 or always else None, pre=pre, form=form, app=app)
    if form == "two":
        first, made = n.source.make(d=d, **told), n.source.make(d=d, **told)      # members and verifier each ask
        n.v.take(name=label, record=made["record"])
        d |= dict(reg=first["reg"], id=first["record"]["id"], told=first["record"])
    else:
        n.v.hold(name=label, d=d)
    for x in members:
        if isinstance(x, Voter) and not late:
            x.lists[label] = d
    return d


def line(d, x): return pk(x) if d["form"] == "any" else d["keys"].index(pk(x))
def said(n, d, m=M, S=()): return text(n.v, record(n.v, d), m, S)
def passes(n, label, d, groups, m=M, **more): return bool(n.v.verify(list=label, m=m, **certify(n, d, groups), **more)) and forged(n, d, m)


def across(n, form, how):
    """Votes that were approved for list A, or for no list, complete a certificate for list B."""
    hs, (c,) = start(n)
    T, wa, wb, B = 2, None, None, hs[:2] + [c]
    if how == "short":      # the cheater draws keys until the hashes of A and B share two bytes
        lh = lambda ks: list_hash(n.v, dict(level=1, sets=None, threshold=2, keys=ks, weights=(1, 1, 1)))[:2]
        a = lh(tuple(map(pk, hs)))
        B[2] = n.own(lambda k: lh((hs[0].pk, hs[1].pk, k)) == a and address(k) not in [address(h.pk) for h in hs])
    if how in ("weights", "code", "threshold"):
        B, (T, wa, wb) = hs, dict(weights=(2, None, (1, 2, 1)), code=(12, (1, 11, 1), (11, 1, 1)), threshold=(2, None, None))[how]
    A = name(n, "A", hs, 3 if how == "threshold" else T, form, wa, pre=how in ("pre", "hashed"), late=how == "early")
    B = name(n, "B", B, T, form, wb, pre=how in ("pre", "hashed"), late=how == "early", app=int(how == "second"))
    who = [hs[0], hs[2 if how == "code" else 1]]
    tb = said(n, B)
    votes = [h.sign(m=tb) if how in ("other", "early", "hashed", "second") else h.approve(list="A", m=M, **(dict(hash=record(n.v, B)["hash"]) if how == "asked" else {})) for h in who]
    t = tb if how in ("other", "early", "hashed", "second", "asked") else said(n, A)
    more = dict(pure=dict(hash=record(n.v, A)["hash"]), pre=dict(digest=t[-64:])).get(how, {})
    return passes(n, "B", B, [[(line(B, h), t, x) for h, x in zip(who, votes)]], **more)


def repeated(n, form, intakes):
    """An honest party enters its key under two names. Its one vote stands at each line of the key."""
    hs, _ = start(n, 3, 0)
    A = name(n, "A", entered(n, hs + hs[:1], intakes), 2, form)
    x = hs[0].approve(list="A", m=M)
    return passes(n, "A", A, [[(j, said(n, A), x) for j, k in enumerate(A["keys"]) if k == hs[0].pk]])


def negative(n, form):
    """Two cheaters have the weights 2 and -1, which sum to less than T, and the first signs alone."""
    hs, cs = start(n, 2, 2)
    A = name(n, "A", hs + cs, 2, form, (1, 1, 2, -1))
    return passes(n, "A", A, [[(line(A, cs[0]), said(n, A), sign(cs[0][0], said(n, A)))]])


def alone(n, form, how, weights=None):
    """The one cheater of list A passes for more weight than it has: alone, with a key from outside A, or beside two honest votes on another message."""
    hs, mine = start(n, 3, 3)
    c = mine[0]
    A = name(n, "A", hs + [c], 3 if how == "mixed" else 2, form, weights)
    vote = lambda x, d=A, at=None: (line(d, x) if at is None else at, said(n, A), sign(x[0], said(n, A)))
    if how == "record":
        Z = name(n, "Z", mine, 2, form)
        return passes(n, "A", A | dict(reg=Z["reg"]), [[vote(x, Z) for x in mine[:2]]], id=Z["reg"]["id"])
    if how == "keyed":      # a second entry for list A, at a verifier with the keys, from the record of list Z
        Z = name(n, "Z", mine, 2, form)
        return bool(n.v.join(name="B", d=A, told=Z["told"])) and passes(n, "B", A | dict(reg=Z["reg"]), [[vote(x, Z) for x in mine[:2]]])
    if how == "source":
        Z = name(n, "Z", mine, 2, form)
        A = name(n, "A", hs + [c], 2, form, id=Z["reg"]["id"])
        return passes(n, "A", A | dict(reg=Z["reg"]), [[vote(x, Z) for x in mine[:2]]])
    if how == "mixed":
        other = [(line(A, h), said(n, A, b"else"), h.approve(list="A", m=b"else")) for h in hs[:2]]
        return passes(n, "A", A, [[vote(c)], other] if form == "two" else [other + [vote(c)]], msgs={j: b"else" for j, _, _ in other})
    groups = dict(overlap=lambda: [[vote(c)], [vote(c)]], weights=lambda: [[vote(c)]], threshold=lambda: [[vote(c)]], stranger=lambda: [[vote(c), vote(mine[1])]],
                  again=lambda: [[vote(c), vote(c)]], empty=lambda: [[vote(c), vote((ZERO, ZERO), at=9)]])[how]()
    return passes(n, "A", A, groups, **dict(weights=dict(weights=(1, 1, 1, 5)), threshold=dict(threshold=1)).get(how, {}))


def sets(n, form, how):
    """Level 4. A certificate appears that no request excuses: a party of the signer set did not approve, or a party outside it released."""
    hs, (c,) = start(n, 4)
    A = name(n, "A", [c] + hs, 3 if how == "code" else 2, form, level=4)
    ask = lambda j, S, m=M: (line(A, hs[j - 1]), said(n, A, m, S), hs[j - 1].approve(list="A", m=m, set=S))
    if how == "code":
        es = [ask(1, (1, 2), b"\3" + M), ask(2, (1, 2), b"\3" + M), ask(3, (1, 2, 3))]
        return passes(n, "A", A, [es], set=(1, 2, 3))
    if how in ("level", "named level"):      # the byte 6 is the bitmap of the set (1, 2)
        name(n, "B", [c] + hs, 2, form, always=how == "named level")
        return passes(n, "A", A, [[(line(A, h), said(n, A, M, (1, 2)), h.approve(list="B", m=b"\6" + M)) for h in hs[:2]]], set=(1, 2))
    if how == "size":
        return passes(n, "A", A, [[ask(1, (1, 2), b"\0" + M), ask(2, (1, 2), b"\0" + M)]], set=(1, 2), size=16)
    if how == "order":      # B lists the keys of A in another order, and its set (0, 1) names two honest parties
        name(n, "B", [hs[3]] + hs[:3] + [c], 2, form, level=4)
        tb = said(n, A, M, (0, 1))
        ok = passes(n, "A", A, [[(line(A, c), tb, sign(c[0], tb)), (line(A, hs[0]), tb, hs[0].approve(list="B", m=M, set=(0, 1)))]], set=(0, 1))
        return ok and frozenset(A["keys"][:2]) not in {S for _, _, S, _ in n.approved}
    if how == "outside":
        return passes(n, "A", A, [[ask(1, (1, 2)), ask(2, (1, 2)), ask(4, (1, 2))][:2]], set=(1, 2))
    return passes(n, "A", A, [[ask(1, (1, 2, 3)), ask(2, (1, 2, 3))]], set=(1, 2, 3) if how == "named" else (1, 2))


def coded(n, form):
    """Level 4 on eight keys. One description codes sets as bitmaps and another as hashes. Votes for the first, on a longer message, pass for the second."""
    hs, _ = start(n, 8, 0)
    name(n, "A", hs, 2, form, level=4)
    B = name(n, "B", hs, 2, form, level=4, sets="hash")
    for S in combinations(range(8), 2):
        h = flow(64, "set", bytes([sum(1 << j for j in S)]))
        wide = tuple(j for j in range(8) if h[0] >> j & 1)
        if {*S} <= {*wide} and len(wide) <= n.cap:
            return passes(n, "B", B, [[(line(B, hs[j]), said(n, B, M, S), hs[j].approve(list="A", m=h[1:] + M, set=wide)) for j in S]], set=S)


def gathered(n, A, votes, cm=None, lenient=False, **more):
    """One try of an honest aggregator, and then the verifier. Gives None if the aggregator refuses, and else the verdict."""
    g = Aggregator(n, "aggregator")
    g.d, g.lenient = {f: x for f, x in A.items() if f != "reg"}, lenient
    cert = g.collect(m=M, votes=votes, **(dict(cm=cm or A["reg"]["cm"]) if A["form"] == "two" else {}), **more)
    return cert and bool(n.v.verify(list="A", m=M, **cert, **more))


def crowded(n, form, heavy=False):
    """Cheaters, who weigh less than T, send valid votes first, and the votes are more than the form holds. Gives True if the verifier accepts."""
    k = 23 if form == "two" else 5
    w, (hs, cs) = k // (2 if heavy else 3) + 1, start(n, 3, k)
    A = name(n, "A", cs + hs, 3 * w, form, (1,) * k + (w,) * 3)
    return gathered(n, A, [(j, sign(c[0], said(n, A))) for j, c in enumerate(cs)] + [(k + j, h.approve(list="A", m=M)) for j, h in enumerate(hs)])


def filled(n, form):
    """24 honest votes of weight 1 fill all four inner proofs and reach T. A cheater in the second block has weight 2. Gives True if the verifier accepts."""
    hs, (c,) = start(n, 24)
    A = name(n, "A", hs + [c], 24, form, (1,) * 24 + (2,))
    return gathered(n, A, [(24, sign(c[0], said(n, A)))] + [(j, h.approve(list="A", m=M)) for j, h in enumerate(hs)])


def headers(n, form, again=False):
    """The aggregator is shown a header of the same list under another salt, and then the true one. Gives True if the verifier refuses its first aggregate, or, with again, each one."""
    hs, _ = start(n)
    A = name(n, "A", hs, 2, form)
    votes, other = [(j, h.approve(list="A", m=M)) for j, h in enumerate(hs)], Registrar(n, "r").register(keys=list(A["keys"]), weights=[1] * 3)["cm"]
    out = [x for x in (gathered(n, A, votes, other), gathered(n, A, votes)) if x is not None]
    return not (any(out) if again else out[0])


def twins(n, form, intakes, taken=True):
    """Two keys of cheaters share an address. Gives True if the verifier holds the list and refuses the aggregate, or, with taken false, if it refuses the list."""
    hs, (c,) = start(n)
    all_ = entered(n, hs + [c, n.own(lambda k: address(k) == address(c[1]))], intakes)
    A = name(n, "A", all_, 3, form)
    votes = [(j, x.approve(list="A", m=M) if isinstance(x, Voter) else sign(x[0], said(n, A))) for j, x in enumerate(all_)]
    return "A" in n.v.lists and not gathered(n, A, votes) if taken else "A" not in n.v.lists


def gathers(n, form, how, level=1, pre=False, sets="bitmap", lenient=False):
    """An honest aggregator gets enough honest votes, after one that is false, repeated, at no index of the list or from outside the set. Gives the list, and True if the verifier accepts."""
    hs, (c,) = start(n, 4)
    A = name(n, "A", hs + [c], 5, form, (2, 1, 3, 1, 1), level, pre, sets)
    S = dict(set=(0, 2)) if level == 4 else {}
    votes = [(j, hs[j].approve(list="A", m=M, **S)) for j in (0, 2)]
    mine = sign(c[0], said(n, A, M, S.get("set", ())))
    votes += dict(false=[(0, sign(c[0], b"other"))], again=votes[:1], flood=votes[1:] * 5, none=[], index=[(9, mine)], outside=[(4, mine)])[how]
    votes.reverse()
    assert form != "two" or how != "again" or n.v.join(name="A", d=A, told=A["told"])      # here the verifier holds the keys
    return A, gathered(n, A, votes, lenient=lenient, **S)


def calm(n, form, *a):
    A, ok = gathers(n, form, *a)
    return ok and not forged(n, A, M)


def stalls(n, form, *a, **k): return not gathers(n, form, *a, **k)[1]


def half(n, how):
    """The half form on one key of ML-DSA-65. The plays read the public key only, and win if the check returns a pair that was never signed."""
    key = ml.Key(n.rng)
    n.honest.add(key.pk)
    A, t1 = ml.expand_a(key.pk[:32]), ml.unpack(key.pk[32:], 10).reshape(ml.K, ml.N)
    mu, ct1 = ml.message_hash(key.pk, M), lambda c: ml.mul(c, t1 << ml.D)
    if how == "honest":
        while not (sig := ml.stock_attempt(key, mu, n.rng.integers(-ml.GAMMA1 + 1, ml.GAMMA1 + 1, (ml.L, ml.N)))):
            pass
        n.signed.add((key.pk, M))
        ct, z, h = ml.sig_decode(sig)
        c = ml.sample_in_ball(ct)
        w1 = ml.use_hint(h, (ml.apply(A, z) - ct1(c)) % ml.Q)
    elif how == "wide":      # 16 times 2 gamma2 is q - 1, so u is 0, and the low four bits of w1 are 0
        c, z = ml.challenge(mu, np.zeros((ml.K, ml.N), np.int64))[1], np.zeros((ml.L, ml.N), np.int64)
        w1 = 16 * (ct1(c) % ml.Q)
    else:
        c, z = ml.sample_in_ball(n.rng.bytes(48)), n.rng.integers(-1000, 1000, (ml.L, ml.N))
        w1 = ml.high(ml.apply(A, z) - ct1(c))
    pi = Plain(n, "circuit").half(rows=((key.pk, c, w1),), z=(z,))
    outs = [n.v.half(keys=[key.pk], msgs=[M], w1=[w], pi=pi, c=[c]) for w in (ml.pack(w1, 4), w1)]
    return bool(outs[0]) and ml.verify(key.pk, M, sig) if how == "honest" else any(n.fresh(o) for o in outs)


def on(f, forms, *a): return [functools.partial(lambda form, n: f(n, form, *a), form) for form in forms.split() for _ in range(2)]


ALL, WIDE = "two flat any", [lambda n: half(n, "wide")] * 2
TABLE = (("w1 bytes, same values", "w1 comes as 768 bytes, which hash and relation both read: a fresh pair", WIDE), ("challenge", "the challenge is formed: the same", [lambda n: half(n, "picked")] * 2),
         ("forms hash", "a signer forms the hash of the list: a vote passes to another list", on(across, ALL, "asked")),
         ("hash keys", "the hash holds the keys: the same", on(across, ALL, "keys")), ("hash weights", "the weights: the same", on(across, ALL, "weights")),
         ("hash threshold", "the threshold: the same", on(across, ALL, "threshold")), ("code", "a one-to-one code: the same", on(across, ALL, "code")),
         ("hash length", "64 bytes, against 2: the same", on(across, ALL, "short")),
         ("writes hash", "the verifier writes the hash: the same", on(across, ALL, "pure")), ("hashes body", "it hashes the body of a pre-hashed message: the same", on(across, ALL, "pre")),
         ("other strings", "nothing else is signed under the context: a certificate with no approval", on(across, ALL, "other")),
         ("from birth", "the context is refused from a key's birth: the same", on(across, ALL, "early")),
         ("each application", "the contexts of all applications: the same", on(across, ALL, "second")), ("either form", "in the pre-hashed form too: the same", on(across, ALL, "hashed")),
         ("one record", "identifier, hash and threshold from one record: cheaters sign for a list of others", on(alone, "two", "record")),
         ("registers itself", "the source registers the list of its record: the same", on(alone, "two", "source")),
         ("record fits", "a verifier with the keys tests the hash in the record: the same", on(alone, "two", "keyed")),
         ("threshold", "the threshold from the record: one cheater signs", on(alone, ALL, "threshold")), ("weights from record", "weights from the record or cm: the same", on(alone, ALL, "weights")),
         ("one message", "one message: votes on two messages add", on(alone, ALL, "mixed")), ("union", "each index once, over two inner proofs: one vote counts twice", on(alone, "two", "overlap")),
         ("distinct keys", "distinct keys in a held list, with keys from two intakes: the same", on(repeated, "flat", 2)),
         ("distinct keys, free address", "distinct keys and the test of the intake, with keys from one intake: the same", on(repeated, "flat", 1)),
         ("keys once", "each entry's key once: the same", on(alone, "any", "again")),
         ("members", "entries of the list, under unit weights: a stranger counts", on(alone, "any", "stranger")), ("in list", "indices of the list, under unit weights: an empty place counts", on(alone, "two", "empty")),
         ("positive", "positive weights: one cheater signs", on(negative, "flat any")),
         ("signs set", "level 4, the set is signed: a signer is left out", on(sets, ALL, "left")), ("set equal", "the set equals the returned indices: the same", on(sets, ALL, "named")),
         ("set code", "a code of fixed length: votes on another message count", on(sets, ALL, "code")),
         ("hash level, hash sets", "the hash names the level and the code of sets: votes at level 1 pass at level 4 on another message", on(sets, ALL, "level")),
         ("hash level", "the level alone, if lists at level 1 name a code of sets too: the same", on(sets, ALL, "named level")),
         ("hash sets", "the code of sets, between two lists at level 4: votes on another message count", on(coded, ALL)),
         ("size from header", "N from the header: the same", on(sets, "two", "size")),
         ("hash order", "the hash holds the order of the list: a signer set that nobody approved", on(sets, ALL, "order")),
         ("names it", "the set names the signer: a party outside it releases, and no request excuses the certificate", on(sets, ALL, "outside")),
         ("votes", "the aggregator tests each vote: a false one stalls it", on(stalls, ALL, "false")), ("drops", "a vote that fails is dropped: one such vote stalls it", on(stalls, ALL, "false")),
         ("once", "one vote for each index: repeats stall it", on(stalls, "two flat", "again") + on(stalls, "any", "flood")),
         ("index", "indices of the list: a vote at an index with no key ends its step", on(stalls, ALL, "index")), ("in set", "level 4, indices of the set: a vote from outside stalls it", on(stalls, ALL, "outside", 4)),
         ("room", "no more votes than the form holds: valid votes stall it", on(lambda n, form: not crowded(n, form), ALL)),
         ("most weight", "picked for the most weight: the same", on(lambda n, form: not crowded(n, form, True), ALL)),
         ("own header", "the header hashes to its identifier: it gives out an aggregate that the verifier refuses", on(headers, "two")),
         ("registers once", "the source registers once: an honest aggregator stalls", on(stalls, "two", "none")),
         ("distinct addresses", "distinct addresses, with keys from two intakes: the same", on(twins, "dig", 2)),
         ("distinct addresses, free address", "distinct addresses and the test of the intake, with keys from one intake: the same", on(twins, "dig", 1)))
IDLE = (("w1 bytes", "the 768 bytes of w1, where the hash reads wider values whole", WIDE),
        ("hash level", "the level in the hash, where lists at level 1 name no code of sets", on(sets, ALL, "level")),
        ("distinct keys", "distinct keys, with keys from one intake", on(repeated, "flat", 1)), ("distinct addresses", "distinct addresses, with keys from one intake", on(twins, "dig", 1)),
        ("members", "the test on entries, under weights that differ", on(alone, "any", "stranger", (2, 1, 1, 1))), ("in list", "the test on indices at the check, under weights that differ", on(alone, "two", "empty", (2, 1, 1, 1))),
        ("index", "the test on indices at the aggregator, where a vote with no key counts as failed", on(lambda n, form: stalls(n, form, "index", lenient=True), ALL)),
        ("own header", "the test on the header, where the aggregator is asked again until the verifier accepts", on(headers, "two", True)))

good = []
def check_(text, ok): print("ok  " if ok else "FAIL", text, flush=True); good.append(ok)
if __name__ == "__main__":
    honest = [p for how in ("none", "false", "again", "flood", "index", "outside") for more in ((1, False), (1, True), (4, False), (4, True, "hash")) for p in on(calm, ALL, how, *more)]
    controls(check_, TABLE, IDLE, honest + on(calm, "dig", "none") + on(crowded, ALL) + on(crowded, ALL, True) + on(filled, "two"), Here)
    gone = [bool(p(Here(i, r.split(", ")))) for r, _, ps in TABLE for i, p in enumerate(ps)]
    check_("each run worked with the rules of its row dropped: %d of %d, in %d rows" % (sum(gone), len(gone), len(TABLE)), all(gone))
    short = [not p(Here(i, set(g) - {x})) for r, _, ps in TABLE for g in [r.split(", ")] if len(g) > 1 for i, p in enumerate(ps) for x in g]
    check_("a play on two rules failed while either stood: %d of %d runs" % (sum(short), len(short)), all(short))
    stock = [half(Here(i), "honest") for i in range(8)]
    check_("a signature that the stock verifier accepts meets both bounds of the half form: %d of %d" % (sum(stock), len(stock)), all(stock))
    stop = [p(Here(i)) for i, p in enumerate(on(twins, "dig", 2, False))]
    check_("under all rules, two keys of one address from two intakes stop the list when it is taken: %d of %d" % (sum(stop), len(stop)), all(stop))
    sys.exit(0 if all(good) else 1)
