"""Attacks on the budget of Flurry (specs/flurry.md, sections 5, 6 and 8): ledgers, reserves, restarts and gifts, against the parties of _flurry_rules.py.

Run: python3 attacks-flurry-budget.py   (about two minutes)

Unless a label says otherwise there are five makers, T = 3, places 4 and 5 are corrupt, B = 9,000, and the figure is the true leak at the worst root over B.
Keys, nonces and challenges have the sizes of the specification. B is far below the row's 849,300, so that a ledger ends after some dozens of sessions. Where a label names a cap on sessions, the move stops there with budget left, so the figure shows only that B is passed.
Applications approve each message and each gift that they are asked for. Pair keys are drawn in place of the pairing.
"""
from _flurry_plays import *
import _flurry_rules as rules


def start(net, B, D=None, bad=(4, 5), **more):
    g = Group(net, bad=bad, B=B, **more)
    return g, (k := g.key(D)), Meter(g, k)
def beside(g, k, m, who, cap=10 ** 6): return [drain(g, k, b(i, 4, 5), m, cap) for i in who]


def in_turn(B, D=None):
    """Each honest maker signs alone beside places 4 and 5 until it refuses."""
    def play(net): g, k, m = start(net, B, D); beside(g, k, m, (1, 2, 3)); return m.over()
    return play


def at_once(net, entered=False):
    """Up to 150 Reveals at one state, and its Answers after them. With entered, new states with empty ledgers are asked.
    The flag drops the payment and its test, and Reveal then asks only that no value of the ledger is negative."""
    g, k, m = start(net, 9000)
    for i in (1, 1, 1) if entered else (1, 2, 3):
        if entered: g.enter(k, i)
        while True:
            bound = []
            while len(bound) < 150 and (s := bind_to(g, k, begin(g, k, b(i, 4, 5)), b"approved")): bound.append(s)
            for s in bound: m.add(collect(g, k, s))
            if not bound: break
    return m.over()


def above_peak(net):
    """A new state gets one reserve from the old one, and answers once. The figure is the largest debt of a ledger at a root, in units."""
    F_.PEAK = rules.PEAK = 300
    try:
        g, k, _ = start(net, 30000)
        old, debt = k.at[1], 0
        for _ in range(25):
            inv = g.enter(k, 1)
            take(g, k, 1, inv, [g.give(k, 1, old, 1, inv, 300 * UNIT)])
            session(g, k, b(1, 4, 5))
            debt = max(debt, -spare(g, k, 1) / UNIT)
        return debt
    finally: F_.PEAK = rules.PEAK = PEAK


def refunds(net):
    """One Answer is asked again and again, and each brings the rest of the reserve back."""
    g, k, m = start(net, 9000)
    s = m.add(session(g, k, b(1, 4, 5)))
    for _ in range(100): g.host[1].answer(k.by, k.at[1], s.c.name, s.ops)
    beside(g, k, m, (1,), 500)
    return m.over()


def restarts(net):
    g, k, m = start(net, 9000)
    beside(g, k, m, (1,))
    for _ in range(7): g.host[1].start(); g.enter(k, 1); beside(g, k, m, (1,))
    return m.over()


def gifts(how):
    """Party 1 enters and takes gifts that the move forms, up to eight times, and signs what its ledger pays."""
    def play(net):
        g, k, m = start(net, 9000)
        old, whole, left = k.at[1], spare(g, k, 1), 500
        inv = first = g.enter(k, 1)
        entry = g.give(k, 1, old, 1, inv, 1 if how == "amount" else whole)
        for _ in range(8):
            if how == "false": take(g, k, 1, inv, [false_gift(g, k, j, 1, inv) for j in (4, 5)])
            if how == "thrice": take(g, k, 1, inv, [false_gift(g, k, 5, 1, inv)] * 3)
            if how == "no tag": take(g, k, 1, inv, [b(j) + u64(2 ** 55) + bytes(32) for j in (2, 3, 4)])
            if how == "amount": take(g, k, 1, inv, [entry[:1] + u64(2 ** 55) + entry[9:]])
            if how in ("again", "new state", "old name"): take(g, k, 1, first if how == "old name" else inv, [entry])
            if how == "unpaid": take(g, k, 1, inv, [entry]); entry = None
            left -= beside(g, k, m, (1,), left)[0]
            if how != "again": inv = g.enter(k, 1)
            if how == "unpaid": entry = g.give(k, 1, old, 1, inv, whole)
        return m.over()
    return play


def smallest(net, takes=0):
    """Only place 5 is corrupt. A party enters and takes one false gift of the largest amount beside gifts of nothing from parties 3 and 4.
    With takes, party 1 does so again and again, and the figure is the sum of its new ledgers over the budget of the row. Else parties 1 and 2 do so once and sign with place 5."""
    g, k, m = start(net, 849300 if takes else 6000, bad=(5,))
    got = 0
    for i in [1] * takes or (1, 2):
        inv = g.enter(k, i)
        take(g, k, i, inv, [g.give(k, j, k.at[j], i, inv, 0) for j in (3, 4)] + [false_gift(g, k, 5, i, inv, 2 ** 56 - 1)])
        got += spare(g, k, i)
    if takes: return got / UNIT / k.row.B
    drain(g, k, b(1, 2, 5), m, 600)
    return m.over()


class Caching(Host):
    def give(h, *request):
        """The host serves a copy of a request from its cache, with no step run."""
        cache = vars(h.mem).setdefault("cache", {})
        if request not in cache or not h.net.keeps("cache of replies"): cache[request] = super().give(*request)
        return cache[request]
def give_again(approvals):
    """Nobody is corrupt. A reply to Give is lost, and the coordinator sends the request again. The move works if the giver pays twice."""
    def play(net):
        g = Group(net, hosts={i: Caching(net) for i in range(1, 6)})
        k, amt = g.key(), 1000 * UNIT
        old, before = k.at[1], spare(g, k, 1)
        inv = g.enter(k, 1)
        for n in range(2):
            if n < approvals: g.host[1].approve(old, 1, inv, amt)
            g.host[1].give(k.by, old, b(1) + inv + u64(amt))
        return before - spare(g, k, 1, state=old) == 2 * amt
    return play


def signs(g, k, S): return any((s := g.session(k, S, b"approved")) and s.sig and stock(k.pk, b"approved", s.sig) for _ in range(3))
def handed(net, D=None, **more):
    g = Group(net, **more)
    k = g.key(D)
    old, whole = k.at[1], spare(g, k, 1)
    return g, k, old, whole


def burnt(net):
    """A stranger sends a Take that names the public invitation, with a false tag. The true Take comes after it."""
    g, k, old, whole = handed(net)
    inv = g.enter(k, 1)
    take(g, k, 1, inv, [b(2) + u64(1) + bytes(32)], by="stranger")
    take(g, k, 1, inv, [g.give(k, 1, old, 1, inv, whole)])
    return not signs(g, k, b(1, 2, 3)) and spare(g, k, 1, state=old) == 0


def changed_keep(net, event):
    """The link changes one bit of the tag keep on its way to the coordinator. The vouch beside it is true."""
    g, k, old, whole = handed(net)
    if event: k.enter[1] = k.enter[1][:-1] + b(k.enter[1][-1] ^ 1)
    g.host[1].start()
    return bool(g.verifier.check(k.cert)) and all(g.enter(k, 1) is None for _ in range(3))


def crash(net, event):
    """Party 1 crashes and enters again, and all other makers give it half of their ledgers."""
    g, k, old, whole = handed(net, b(1, 2, 3) if event else b(1, 2, 3, 4))
    g.host[1].start()
    inv = g.enter(k, 1)
    take(g, k, 1, inv, [g.give(k, j, k.at[j], 1, inv, whole // 2) for j in k.D[1:]])
    return not signs(g, k, b(1, 2, 3))


def dropped(seed, event):
    """17 of 25 on the budget of the row, with 16 corrupt signers. It counts sessions up to the first refusal of the honest one."""
    net = Net(seed)
    g = Group(net, 17, 25, bad=range(2, 18))
    k, n, S = g.key(), 0, bytes(range(1, 18))
    while s := bind_to(g, k, begin(g, k, S), b"approved"):
        n += 1
        if not event: collect(g, k, s)
    return n


def levelled(net, event):
    """17 of 25 with nobody corrupt. After a crash of party 1 each other maker gives a ninth. The figure is the share of all ledgers that is lost."""
    g = Group(net, 17, 25)
    k = g.key()
    old, whole = k.at[1], spare(g, k, 1)
    if event: g.host[1].start()
    inv = g.enter(k, 1)
    take(g, k, 1, inv, [g.give(k, j, k.at[j], 1, inv, whole // 9) for j in k.D[1:]] if event else [g.give(k, 1, old, 1, inv, whole)])
    left = [spare(g, k, i) for i in k.D]
    return 1 - sum(left) / (25 * whole) if max(left) - min(left) < UNIT else float("nan")


check("the hosts give the bytes of the vector file", vectors())
figures([
    ("each honest maker signs alone beside the corrupt ones, B = 18,000 (nu_D = 3)", "ledger starts at a slice", in_turn(18000), 2.5, 1),
    ("the same move with charge and reserve at the rate of D, B = 6,000 (nu_D squared = 9)", "charge for the set that signs", in_turn(6000), 7, 1),
    ("makers 1, 2, 3 sign beside corrupt places that are no makers", "set within the makers at reveal", in_turn(9000, b(1, 2, 3)), 2.2, 1),
    ("150 open Reveals at each honest maker in turn, with no cap on open nonces", "reserve at reveal", at_once, 2, 1),
    ("the same at three new states of party 1 with empty ledgers", "reserve at reveal", lambda net: at_once(net, True), 2, 0),
    ("a ledger of one reserve answers once, 25 times, with P = 300 in place of 640 and B = 30,000: the largest debt in units", "peak test", above_peak, 1, 0),
    ("one Answer asked 100 more times, then up to 500 sessions", "nonce taken at answer", refunds, 2, 1),
    ("party 1 signs, and restarts and signs seven times", "enter starts at zero", restarts, 1.5, 1),
    ("two false gifts, then up to 500 sessions", "take drops gifts", gifts("false"), 2, 1),
    ("place 5 alone corrupt, one false gift beside two gifts of nothing: the ledger of one Take over the row's B", "the largest gifts are the dropped ones", lambda net: smallest(net, 1), 19, 0),
    ("the same ten times: the sum of the ledgers over the row's B", "the largest gifts are the dropped ones", lambda net: smallest(net, 10), 190, 0),
    ("the same once at parties 1 and 2, then up to 600 sessions with place 5, B = 6,000", "the largest gifts are the dropped ones", smallest, 2, 1),
    ("one false gift listed three times, then up to 500 sessions", "givers rise", gifts("thrice"), 2, 1),
    ("three gifts with no tags, then up to 500 sessions", "tags of gifts", gifts("no tag"), 2, 1),
    ("the tag of the least own gift under a large amount, then up to 500 sessions", "gift names the amount", gifts("amount"), 2, 1),
    ("one own gift taken eight times by one state", "one take", gifts("again"), 1.5, 1),
    ("one own gift taken by eight new states", "gift names the invitation", gifts("new state"), 1.5, 1),
    ("the same under the name of the first invitation", "own invitation", gifts("old name"), 1.5, 1),
    ("one ledger given to eight new states", "a gift lowers the ledger", gifts("unpaid"), 1.5, 1),
])
figures([("limit, 17 of 25 on the row's B, nobody corrupt: the share of all ledgers that a new process costs", ("a crash, then level ledgers", "a handover of a fresh ledger"), levelled, 0.11, 0)], form="%.3f")
got = spread(dropped, [(s, e) for e in (False, True) for s in range(4)])
check("limit, 17 of 25 on the row's B, 16 signers corrupt: sessions up to the refusal of the honest one | none is answered: %s | all are answered: %s" % (", ".join(map(str, got[4:])), ", ".join(map(str, got[:4]))), set(got[4:]) == {28} and min(got[:4]) > 280)
mean = np.mean([R.Charge(R.SampleInBall(u64(n) + bytes(40))) for n in range(2000)]) / UNIT
check("the mean charge at a root is %.1f units, so a reserve of 640 is the price of %.1f sessions" % (mean, PEAK / mean), 12.5 < PEAK / mean < 13.5)
table([
    ("nobody corrupt, the row's B: a Give that runs again pays twice, on one approval", "cache of replies, approval serves once", give_again(1)),
    ("the same where the application approves the repeated request too", "cache of replies", give_again(2)),
    ("nobody corrupt, the row's B: a Take of a stranger with a false tag burns the invitation, the gift is lost and party 1 cannot sign", "own requester", burnt),
    ("limit, nobody corrupt, the row's B: party 1 cannot enter a key that carries its vouch", ("keep is changed on the link", "keep arrives whole"), changed_keep),
    ("limit, nobody corrupt, the row's B: a crash ends the key", ("three makers", "four makers"), crash),
])
end()
