"""Graupel beside second committees, at the sizes of the specification: the moves of proofs/second-committees.md, section 5, as messages between hosts.

Run: python3 second_graupel_sized.py   (numpy, cryptography, mpmath, pycryptodomex; about six minutes)
_second_graupel_sized.py says what is real and what is ideal. A play reads messages, public lists and corrupt hosts, and a line marked as a judge reads true values.
It keeps each committee of the key under its threshold of corrupt or fallen places, by the count of section 2 there, and no move out of a committee of the key to a list of the adversary is agreed.
"The key" means that the adversary computed the opening key, and from it a signature on a fresh message that OpenSSL accepts. second_graupel_false_share.py plays the key from a false share.
"""
from functools import partial as P

from _second_graupel_sized import *

M = b"approved for the other list"


def copied(net, number, moved=False):
    """Holder 2 of 2 of 3 is corrupt. A second dealer copies the group key onto its own list, and the application of host 1 approves for that list."""
    K = scene(net, () if moved else {2})
    if moved:
        K = Move(K, machines(net, "B", 3, {2})).whole()
    stranger(K, K.hosts[0], number).approve([1, 2], M, [number])
    return unapproved(K, M, sign(K, [1, 2], M))


def stands_in(net, how):
    """A false share answers at number 1 in a batch with honest holder 2, and both applications approve. It lies in a record of a second dealer, on another list or at the true place after a loss,
    or a blind write has put it beside the true pair keys. True if both send lock and response. The pads cancel in this case alone, and none of the attempts signs."""
    K = F = scene(net)
    if how == "write":
        K.hosts[0].overwrite(K.at(1), net.rng.integers(0, PC, (6, DEG)))
    elif how == "place":
        K.hosts[0].lose(K.at(1))
        F = planted(K, K.com, K.hosts, (1,))
    else:
        F = stranger(K, Host(net, "Y"), 1)
    F.approve([1, 2], M, [1]), K.approve([1, 2], M, [2])
    x = Session(K.gk, {1: (F.hosts[0], F.at(1)), 2: (K.hosts[1], K.at(2))})
    if not x.live:
        return False
    cancel = not (sum(h.mem["batches"][x.label]["party"].Pad("pad-w", x.co.bid, 0, R.NONE, q, 1536) for h, _ in x.who.values()) % q).any()      # a judge
    assert not any(x.spend(M, 7)) and x.passed[:5] == ["P1", "P2", "P3", "End", "R1"] and cancel == (how == "write")
    return x.sent > 4


def first(net):
    """A false record comes before the true one, under its kid and number. True if the host then refuses the true record."""
    K = scene(net, {2}, skip=(1,))
    return stranger(K, K.hosts[0], 1).took[1] and not K.late(1)


def gate(net):
    """No holder is corrupt. Holders 1 and 2 are each told a move to another list of the adversary, so no move has two approvals."""
    K, got = scene(net), []
    for j, letter in ((1, "Y"), (2, "Z")):
        m = Move(K, machines(net, letter, 2, {1, 2})).tell(j).join()
        if not m.deal(j) or m.agreed():
            return False
        got.append(m.opened(j))
    return the_key(K, sum(got))


def outlives(net, loss, joined, place=False):
    """Holder 2 is corrupt. Host 1 admits a move to the adversary's list on a false record. The record is removed or lost, before or after step 2, and the true record comes under the same kid and number, or at the same place. The adversary speaks for number 2."""
    K = scene(net, {2}, skip=(1,))
    net.by_place = place
    if place:      # a record of another key at the true place
        table = net.rng.bytes(64)
        F = planted(K, K.com, K.hosts, (1,), table + K.gk[64:66] + net.rng.bytes(1952) + table)
    else:
        F = stranger(K, K.hosts[0], 1)
    m = Move(F, machines(net, "Y", 2, {1, 2})).tell(1)
    turn = lambda: (K.hosts[0].lose(F.at(1)) if loss else K.hosts[0].remove(at=F.at(1)), K.late(1))
    joined or turn()
    m.join()
    joined and turn()
    if not m.deal(1, m.forged(2, 1, F.dealer.pair[2][0] if joined else K.rec(2)["pair"][0])):
        return False
    return the_key(K, m.opened(1) + lag([1, 2], 2) * K.rec(2)["share"]) and untold(K)


def made_up(m, lists):
    """Lists on the polynomial through a small value at 0 and the lists of the new parties below the threshold."""
    fix = {0: residues([5] * BL), **{i: lists[i] for i in range(1, m.T)}}
    return {i: through(fix, i) for i in lists}


def early_session(m, count=1):
    """New parties below the threshold store on made-up lists, and run attempts with the corrupt new party at the threshold. None if they do not send lock and response, or if an attempt signs."""
    if not m.lists() or not (E := m.store(made_up(m, m.listed), range(1, m.T + 1))):
        return None
    S = list(range(1, m.T + 1))
    E.approve(S, M)
    x = Session(E.gk, {i: (E.hosts[i - 1], E.at(i)) for i in S})
    x.E = E
    return x if not any(x.spend(M, count, m.T)) and x.sent > count // 2 else None


def value(x, i, share, pad):
    """What signer i adds to the sum of R2, less its noise."""
    j, view, h, cv = x.kept
    v = lift(R.Share(i, sorted(x.who), R.ev6(ring(share)), cv)[:, 0, :1])[0]
    return (v * R.V_MOD // Q + int(x.party(i).Pad("pad-v", view, j, h, R.V_MOD, 1)[0]) * pad) % R.V_MOD


def sent(x, i): return int(R.unpack_np(x.two[i][:6], R.V_MOD, 1)[0])


def decrypts(x, share):
    """True if the early messages of R2 and this share of the corrupt signer add up to the plaintext under the true key."""
    T, (c0, c1) = max(x.who), x.kept[3]
    got = (sum(sent(x, i) for i in range(1, T)) + value(x, T, share, 1) + 128) % R.V_MOD // 256
    true = lift(R.co6((c0 + c1 * R.ev6(ring(born("one")[0]["ok"].reshape(1, DEG) % PC))) % R.MODS)[:, 0, :1])[0]      # a judge
    return got == (2 * R.P4 * true + Q) // (2 * Q) % R.P4


def turns_true(x, share):
    """The early values of R2 did not fit the share that the corrupt signer had. They fit this one, and with it the holding signs."""
    S = sorted(x.who)
    before, x.E.rec(S[-1])["share"] = decrypts(x, x.E.rec(S[-1])["share"]), share % PC
    return not before and decrypts(x, share % PC) and stock(x.E.pk, M, sign(x.E, S, M) or b"")


def toward(m, j, i, dk):
    """The key of dealer j, which had no run, and new party i, once the ML-KEM key of j shows."""
    return pair_key(m.tid, j, 128 + i, m.made[j, 128 + i][1], m.net.decaps(dk, m.ct(128 + i, j)), m.ct(j, 128 + i), m.ct(128 + i, j))


def early(net, then=None):
    """No old holder is corrupt. Holder 1 alone is told a move to 3 of 4, where new party 3 is corrupt."""
    K = scene(net)
    m = Move(K, machines(net, "B", 4, {3}), 3).tell(1).join()
    x = early_session(m, 1 if then else 7)
    if not x or m.agreed() or m.dealt:
        return False
    if then == "dealer":      # holder 2 falls, and holder 1 deals
        dk = K.hosts[1].fall().place(com_of(K.com), 2)["dk"]
        if not m.deal(1, m.forged(2, 1, K.rec(2)["pair"][0])):
            return False
        two = {0: lag([1, 2], 2) * K.rec(2)["share"] % PC, **{i: m.point(2, i, toward(m, 2, i, dk)) for i in (1, 2)}}
        return turns_true(x, m.point(1, 3) + through(two, 3))
    if then == "target":      # all new parties fall
        [h.fall() for h in m.hosts]
        off = lambda i, n: abs(centred(sent(x, i) - value(x, i, x.E.rec(n)["share"], 1), R.V_MOD))
        return max(off(1, 1), off(2, 2)) < 16 < min(off(1, 2), off(2, 1)) and not the_key(K, through({i: x.E.rec(i)["share"] for i in (1, 2, 3)}, 0))
    return True


def false_place(net, how, then=None):
    """A second dealer hands place 1 a record with the true kid and committee. Holders 1 and 2 are told a move to 2 of 3, where new party 2 is corrupt.
    lost: the true record was lost, under a link key for one record, and no old holder is corrupt. held: the true handing is held back, corrupt holder 3 gives the group key, and operators tell the move though the deal is open.
    stands: the true share stands at the place. moved: the record of a moved key was lost."""
    net.lasting = how == "lost"
    K = scene(net, {3} if how == "held" else (), skip=(1,) if how == "held" else ())
    if how == "moved":
        K = Move(K, machines(net, "C", 3)).whole()
    if how in ("lost", "moved"):
        K.hosts[0].lose(K.at(1))
    F = planted(K, K.com, K.hosts, (1,), K.rec(3)["gk"] if how == "held" else None)
    m = Move(K, machines(net, "B", 3, {2})).tell(1, 2).join()
    if 1 not in m.first or not m.deal(1, m.forged(2, 1, F.dealer.pair[2][0])):
        return False
    known = lag([1, 2], 1) * F.dealer.share[1] % PC
    one = through({0: known, 2: m.point(1, 2)}, 1)      # the stream of place 1 toward new party 1
    if then == "known":
        return (one == m.point(1, 1, m.hosts[0].mem["runs"][m.tid, 129]["k"][1])).all()      # a judge
    if then == "waits":
        return m.deal(2)
    x = early_session(m)
    if not x or 2 in m.dealt:
        return False
    if then == "place":      # place 1 falls, its link key opens the recorded handing, and holder 2 deals
        true = next((r for k in K.hosts[0].fall().disk["links"].values() for y in net.handed if y["dealer"] != F.dealer.name for r in [unseal(k, y)] if r), None)
        if not true or not m.deal(2, m.forged(1, 2, true["pair"][1])):
            return False
        return turns_true(x, m.point(2, 2) + through({0: lag([1, 2], 1) * true["share"] % PC, 1: one}, 2))
    if then == "dealer":      # holder 2 falls, with its open run
        k = K.hosts[1].fall().mem["runs"][m.tid, 2]["k"][129]
        return ((one + m.point(2, 1, k)) % PC == x.E.hosts[0].record(x.E.at(1))["share"]).all()      # a judge
    return True


def twice(net, ends=2, fit=False):
    """The key moves from A to B and on to C, with place 2 of A and of B corrupt. Lists of the adversary name the ML-KEM keys of place 1 of A and of B again, the second as a list for a dealing or, with fit, for a move of this key.
    The key file of C reaches all hosts, and then these two hosts fall."""
    hs, again = machines(net, "A", 3, {2}), lambda h, com, *a: committee([h, Host(net, "X", True)], 2, *a, listed={1: com["keys"][0]})
    com = committee(hs, 2, 0)
    again(hs[0], com, 0)
    K = scene(net, hosts=hs, com=com)
    m = Move(K, machines(net, "B", 3, {2}))
    B = m.whole()
    ends == 2 and again(B.hosts[0], B.com, *((1, key_of(K.gk)) if fit else (0,)))
    C = Move(B, machines(net, "C", 3)).whole()
    assert retire(C, [1, 2], K.hosts + B.hosts) and not any(h.disk["records"] or h.mem["runs"] for H in (K, B) for h in H.hosts if not h.corrupt)
    dks = [p["dk"] for H in (K, B) for p in H.hosts[0].fall().disk["places"] if p["dk"]]
    keys = [pair_key(m.tid, 1, 129, net.decaps(b, m.ct(1, 129)), net.decaps(a, m.ct(129, 1)), m.ct(1, 129), m.ct(129, 1)) for a in dks for b in dks]
    return any(the_key(K, through({1: m.point(1, 1, k), 2: m.point(1, 2)}, 0) + lag([1, 2], 2) * K.rec(2)["share"]) for k in keys)


def live(net):
    """Nobody is corrupt. The committee of a second key lists the ML-KEM key of place 1 of the first. The first key moves on and its key file comes. True if place 1 of the second key cannot deal, while places 2 and 3 can."""
    hs = machines(net, "A", 3)
    com, more = committee(hs, 2, 0), [hs[0], *machines(net, "D", 2)]
    other = scene(net, key="two", hosts=more, com=committee(more, 2, 0, listed={1: com["keys"][0]}))
    assert retire(Move(scene(net, hosts=hs, com=com), machines(net, "B", 3)).whole(), [1, 2], hs)
    return not Move(other, machines(net, "E", 3)).whole() and Move(other, machines(net, "F", 3), 2, (2, 3), 2).whole()


def chain(net):
    K = scene(net, {3})
    ok = signs(K, [1, 2], b"m0")
    B = Move(K, machines(net, "B", 4), 3, (1, 3)).whole()
    return ok and B and signs(B, [1, 2, 4], b"m1") and retire(B, [2, 3, 4], K.hosts + B.hosts) and not K.hosts[0].disk["places"] and signs(B, [1, 2, 3], b"m2")


def beside(net):
    K = scene(net)
    return stranger(K, K.hosts[0], 2).took[2] and signs(K, [1, 2], b"m0")


at1, at2, moved = P(copied, number=1), P(copied, number=2), P(copied, number=2, moved=True)
removed, lost, removed_at, lost_at = ([P(outlives, loss=x, joined=j, place=p) for j in (False, True)] for p in (False, True) for x in (False, True))
both = [twice, P(twice, fit=True)]
STAYS, NAMES, FORM, TAGS = "an approval stays with its record", "an approval names a stored record", "the form of a dealt record", "tags on a dealing"
READS, ENDS, CLEARS, BOUND = "a run reads its record alone", "a removal ends runs", "a write clears", "binding at a write"
PLACE, DRAW, COPY = "one place for a key", "binding at the draw", "no copy stays"
rules = lambda *a: ", ".join(a)
TABLE = [
    (STAYS, "a copied group key of a dealt key, at another number: a signature that no holder approved for the committee", [at2]),
    (rules("one record", STAYS), "the same at the own number", [at1]),
    (rules(NAMES, STAYS), "the same at the own number, on a word for a record that the host refused", [at1]),
    (rules(FORM, STAYS), "the same for a moved key", [moved]),
    ("the checksum at a load", "a blind write puts a false share beside the true pair keys: both signers pass C0 to C10 and send lock and response, and no attempt of seven signs", [P(stands_in, how="write")]),
    ("tags among dealers", "two holders are told moves to two lists of the adversary: the key", [gate]),
    (rules(READS, ENDS, CLEARS), "a run outlives a false record that is removed, and deals the true share: the key", removed),
    (rules(READS, CLEARS), "the same after a loss", lost),
    (rules(READS, ENDS, CLEARS, BOUND), "the same at the true place, after a record of another key is removed, on a host that finds records by place", removed_at),
    (rules(READS, CLEARS, BOUND), "the same after a loss", lost_at),
    (TAGS, "an early holding: two honest new parties store, and send lock and response before anyone deals, and no attempt of seven signs", [early]),
    (TAGS, "then the silent dealer falls and the other deals: the early values of R2 add up to the true plaintext, and the holding signs", [P(early, then="dealer")]),
    (TAGS, "or all new parties fall: their shares explain the values of R2, and add up to another value than the key", [P(early, then="target")]),
    (TAGS, "a false record at a place of a dealt key deals, and an honest new party stores and sends lock and response while the true dealer waits (after a loss; in an open deal)", [P(false_place, how=x) for x in ("lost", "held")]),
    (TAGS, "then the place falls, the link key that outlasts the loss opens the true record, and the true dealer deals: the early values of R2 add up to the true plaintext, and the holding signs", [P(false_place, how="lost", then="place")]),
    (TAGS, "or the true dealer falls, and the share of the honest new party shows", [P(false_place, how="lost", then="dealer")]),
    (rules(PLACE, DRAW, COPY), "one ML-KEM key at two places, at both ends of a dealing: the key, from falls after the erasure", [twice]),
    (PLACE, "one ML-KEM key at places of two keys: the erasure takes it from the live place, which then cannot deal", [live]),
]
IDLE = [
    ("one record", "a copied group key at either number", [at1, at2]),
    (STAYS, "a copied group key at the own number, or of a moved key", [at1, moved]),
    (READS, "a run and a false record that is removed or lost", removed + lost),
    (rules(ENDS, CLEARS), "the same", removed + lost),
    (rules(READS, ENDS, CLEARS), "the same at the true place, beside the binding of a place to its key", removed_at + lost_at),
    (FORM, "a false record deals at a place of a moved key, after a loss", [P(false_place, how="moved", then="known")]),
    (rules(PLACE, DRAW, COPY), "a copy at one end of the dealing", [P(twice, ends=1)]),
    *[(rules(*x), "copies at both ends", both) for x in ((PLACE, DRAW), (PLACE, COPY), (DRAW, COPY))],
    (rules(PLACE, COPY), "the live place cannot deal", [live]),
]
ALWAYS = [
    ("a record of a second dealer on another list passes C0 to C8 in a true batch; the session goes past the openers", P(stands_in, how="list"), False),
    ("the same at the true place, after a loss", P(stands_in, how="place"), False),
    ("a false record at a place of a dealt key passes R1 and step 2 and deals a known value, after a loss", P(false_place, how="lost", then="known"), True),
    ("the same in an open deal", P(false_place, how="held", then="known"), True),
    ("the true dealer passes step 2 on the tag of this place", P(false_place, how="lost", then="waits"), False),
    ("such a record deals at a place where the true share stands", P(false_place, how="stands", then="known"), False),
    ("such a record deals at a place of a moved key, after a loss", P(false_place, how="moved", then="known"), False),
    ("a false record that comes first bars the true one", first, True),
]
plays(TABLE, IDLE, ALWAYS, [("2 of 3 signs, moves to 3 of 4, signs, makes the key file that erases the first places, and signs", chain), ("a host with a false record beside the true one signs on an approval for the true one", beside)])
