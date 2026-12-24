"""Tested batches as messages between parties, with the tests of the tables of inputs in proofs/robust-lots.md.

Run: python3 robust_lots_inputs.py
Links, identity signatures and the two locks are ideal. Degree tests and complaints are left out, and draws are rounded normals.
"""
from _inputs_kit import controls
from _robust_lots_signing import *
from _robust_lots_values import Forms, Ring


def check(text, ok): print(("ok   " if ok else "FAILED ") + text)
def on(world, f, *a): return lambda net: as_world(net, world, f, a)


def as_world(net, world, f, a):
    inner = world(int(net.rng.integers(1 << 30)), net.drop)
    out = f(inner, *a)
    net.met |= inner.met
    net.refused += inner.refused
    return out


def both(f, *a): return [on(Forms, f, form, *a) for form in "AB"]
def forms(f, *a): return [on(Forms, f, *a)] * 2
def ring(f, *a): return [on(Ring, f, *a)] * 3


def signs(net, N, form, count, lie=None):
    """Honest runs on the rows of Section 1, for the stock verifier."""
    f = (N - 1) // 3
    r = Lead(net, values(N, form, cap=1, ny=5, nc=-(-count * (f + 1) // N) * (form == "B")), range(2, 2 * f + 2, 2), terms=(0, count))
    ok = r.prepare() and not r.void and len(r.numbers) == count
    rival, e = lag(tuple(r.good[:r.e]) + (net.m - 1,), tuple(r.all), net.m)[:, -1], net.rng.integers(1, net.m, 256)
    if lie:
        r.twist["coin"] = lambda l, v: [net.rng.integers(0, net.m, x.shape) for x in v]
        r.twist["answer"] = (lambda l, v: net.rng.integers(0, net.m, v.shape)) if lie == "random" else lambda l, v: (v + rival[l - 1] * e) % net.m
    card = Verifier(net, r.par, r.keys).card(**r.card)
    [r.p[l].restart() for l in r.good if form == "A"]
    got = sum(r.sign(j, b"block %d" % j) is not None for j in range(3 if lie else count))
    print("     N = %d, form %s, %s: the stock verifier accepts %d of %d" % (N, form, {None: "calm", "random": "f random shares", "rival": "f shares on a rival polynomial"}[lie], got, 3 if lie else count))
    return ok and card and got == (3 if lie else count) and not r.named - set(r.C) and not net.refused


def hides(net, form): box = []; finish(begin(net, box, form, 3), 0); return box[0].falls() == 0 and not net.refused


def caught(net, how):
    r = later(judged(net, how)) if how in LATE else judged(net, how)
    fine = not spoils(r)
    print("     lie %s: named %s, in doubt %s, nonces left %d" % (how, sorted(r.named), sorted(r.doubt), len(r.numbers)))
    return fine and bool(r.named | r.doubt) and r.named | r.doubt <= set(C)


def dropped(net, how):
    """Round 6 puts dealer 2 out of the plan, and the row for nine dealers serves."""
    r = judged(net, how)
    got = sum(r.sign(j) is not None for j in range(len(r.numbers)))
    print("     lie on key lots, %s: named %s, dealers %d, the stock verifier accepts %d of %d" % (how, sorted(r.named), len(r.P), got, len(r.numbers)))
    return 2 not in r.P and r.lay.n == 9 and got == len(r.numbers) > 0 and r.named <= {2}


HONEST = [on(Ring, signs, N, form, count, lie) for N, count in ((25, 50), (10, 20)) for form in "AB" for lie in (None, "random", "rival")] + both(hides)
HONEST += [on(Ring, caught, how) for how in ("long", "moved", "quiet", "weights", "master", "key", "rival", "shown", "caught", "shares") + LATE] + [on(Ring, dropped, how) for how in KEYS]
TABLE = (
    ("size", "the size of the list: the key", both(larger)),
    ("values", "the digest of the list names the values: another radius gives the key", forms(builds, "B", "radius")), ("values", "another matrix gives the key", both(builds, "matrix")),
    ("requester", "rounds come from the requester: one cheater ends the session", both(stray, "open") + both(stray, "table")),
    ("found good", "counted dealers were found good: the key", both(unseen)), ("hold deal", "the hold of the deal: the key", both(deals, "spares")),
    ("values, context, prefix", "values, contexts and prefix name the design: a card passes at a verifier of range keys", forms(cards, "base")),
    ("sealed digests", "digests give the hash in the header: the key", forms(twice, "digests")), ("spare coins", "spare coins are formed: a challenge is foretold", forms(early, "spares")),
    ("distinct", "P is distinct: the key", both(plans, "repeat")), ("dealers", "P holds counted dealers: the key", both(plans, "ghosts")),
    ("makers", "K rises: the key", both(plans, "twice")),
    ("row", "the row is formed: a row of cheaters gives the key", both(plans, "small")), ("row", "test lines on the same lot of each dealer give the key", both(plans, "flat")),
    ("row fits", "a row has at most p dealers: the key", both(plans, "few")), ("nonce lots", "batches take nonce lots: the key", both(listed, "key lots")),
    ("lines", "test lines are formed: the key", both(listed, "lines")), ("spins", "rotations are formed: the key", both(listed, "spins")),
    ("one list", "one list: the key", both(listed, "again")), ("one plan", "one plan: three more plans before the only list give the key", both(listed, "plan")),
    ("order", "the other rounds come once and in order: a second deal gives the key", both(redeal)),
    ("hold list", "the hold of the list: the key", both(listed, "one")), ("hold plan, hold list", "both holds: a card on a key of the adversary", both(rogue, "late")),
    ("opened lots", "seeds of listed lots only: the key", both(listed, "seeds")), ("shown lots", "points of listed lots only: the key", both(listed, "points")),
    ("show on hold", "a showing for round 10 follows this round: the key", both(listed, "three")), ("show on hold", "the same for round 6", both(deals, "show")),
    ("hold plan", "the hold of the plan: one side plan gives the key", both(side)), ("hold plan, list names plan", "with the plan in the digest of the list too: three side plans give the key", both(split)),
    ("show round", "a showing names its round: the cache has true senders named", ring(framed, "stale")), ("show dealer", "it names its dealer: two showings change places, with the same result", ring(framed, "swapped")),
    ("key count", "D openings of the key: a card on a key of the adversary", both(rogue, "missing")), ("key digest", "each gives its digest: the same", both(rogue, "false")),
    ("numbers", "numbers name nonces of the plan: the key", both(tables, "far")), ("numbers", "the same on a part of a batch", both(tables, "part")),
    ("rise", "numbers rise: the key", both(tables, "twice")), ("rise", "also across a view with no nonce: the key", forms(tables, "A", "across")),
    ("off list", "numbers lie off the list: the key", both(listed, "table")),
    ("erase", "points and seeds go: one late read gives the whole key", both(late)),
    ("memory", "no state of the dealing returns: the key", both(listed, "restart")), ("memory", "no state of form B returns: the key", forms(twice, "restart")),
    ("index", "the approved index: an index is served with no approval", forms(approvals, "index")), ("in table, mark", "the index is in the table, and the mark: the key", forms(twice, "outside")),
    ("dropped", "a dropped index gets no echo: one party echoes again, and the key shows", forms(twice, "redo")), ("drop by host", "only the host drops: a cheater burns an index", forms(stray, "B", "drop")),
    ("mark", "w gives its mark: a later coordinator burns an index", forms(approvals, "mark")),
    ("mu", "mu is formed: a message is signed with no approval", forms(approvals, "mu")), ("request names table", "the request names the table: the key", forms(twice, "tables")),
    ("one echo", "one echo for an index: the key", forms(twice, "echo")), ("hold coin", "the hold in Coin: a challenge is foretold", forms(early, "hold")),
    ("own coin", "the coin of this index: the same", forms(early, "other")), ("hold answer", "the hold in Answer: the key", forms(twice, "hold")),
    ("coin count", "D openings: the key", forms(twice, "fewer") + forms(twice, "none")), ("coin order", "by place: the key", forms(twice, "swap")),
    ("coin form", "one encoding: the key, and on the ring a forgery", forms(twice, "form") + ring(twice, "form")), ("coin digest", "each gives its digest: the same", forms(twice, "false") + ring(twice, "false")),
    ("own digests", "the own copy of the digests: the key", forms(twice, "copies")), ("kept request", "the kept w: the key", forms(twice, "w")),
    ("own list", "a verifier forms the digest of its list: a card from another list", forms(cards, "list")), ("vouches", "distinct vouches: a card with no honest vouch", forms(cards, "repeat")),
    ("signed", "each vouch passes: the same", forms(cards, "unsigned")), ("count", "f + 1 vouches: the same", forms(cards, "few")),
    ("rho", "the key begins with rho: a card from another domain", forms(cards, "domain")),
    ("size, list size", "both tests of the size: a card from a longer list", forms(cards, "size")),
    ("first bounds", "the bounds of the first test: a long lot spoils nonces", ring(spoiled, "long")), ("one polynomial", "exactly one polynomial fits: moved slots spoil nonces", ring(spoiled, "moved")),
    ("second test", "the second test: a false body spoils nonces", ring(spoiled, "body")), ("spot", "weights from the held digest: true senders are named", ring(framed, "weights")),
    ("leaves", "a showing gives its root: a true dealer is named", ring(framed, "shown")), ("all show", "all senders show: false slots name nobody", ring(unnamed, "quiet")),
    ("senders", "test lines are decoded again: senders on a second polynomial stay unnamed", ring(unnamed, "rival")), ("two f fit", "2f senders fit: late replies have true senders named", ring(framed, "late")),
    ("doubt", "names stay in doubt while showings are late: true senders are named", ring(framed, "late show")), ("doubt", "the same with late sums", ring(framed, "late ten")),
    ("doubt", "the same for senders whose sums fit", ring(framed, "crossed")), ("all owe", "a party with no hold of the list owes: the same", ring(framed, "late nine")),
    ("for good", "senders in doubt stay in the count: the same", ring(framed, "two lots")), ("cut", "the table is cut to the coins: no honest vouch", forms(uncut)),
    ("wait", "a party that owes gets no round 11: the doubt stays on true senders", ring(stays, "late show")), ("wait", "the same if no polynomial fits at first", ring(stays, "no fit")),
    ("first fit", "the first polynomial on the sums is kept: the same", ring(stays, "noise")), ("seeds first", "round 11 waits for the seeds: the same", ring(stays, "no seeds")),
    ("open in doubt", "round 10 stays open in a doubt when a false key opening ends the session: the same", ring(stays, "key late")),
    ("left out", "identified senders are left out: they list a true batch", ring(voided, "caught")), ("decoded masters", "masters are decoded: false shares have true dealers named", ring(framed, "masters")),
    ("key dealer", "key openings meet their digests: a false one names nobody", ring(unnamed, "key")), ("vouches tested", "vouches are tested: the card fails", ring(uncarded, "vouch")),
    ("masters", "listed openings are compared: a false master names nobody", ring(unnamed, "master")), ("coin spares", "spare coins meet their digests: false coins pass, and one burns an index before the dealer is named", ring(burnt, "coin")),
    ("spare digest", "digests of spare key lots are those of the seeds: false digests pass, and the kept one ends the session and names the dealer", ring(ended, "digests")),
    ("spare key", "their openings are those of the seeds: the same with false openings", ring(ended, "openings")),
    ("spares decode", "spare openings decode: the same beside three late replies and false shares", ring(ended, "blurred openings")),
    ("spare digest, spare key", "digests and openings of spare key lots, together: other openings that fit their digests name nobody", ring(barren, "other")),
    ("spare digest, spares decode", "these digests and the decoding, together: the same beside three late replies and false shares", ring(barren, "blurred other")),
    ("decoded coin", "a dealer is named on a decoded coin: a true dealer is named", ring(framed, "shares")))
IDLE = (("counted", "T counted dealers", both(few)), ("sum", "the range of the sum", both(plans, "long")), ("cap", "the cap on batches", both(whole, dict(cap=1))), ("one rotation", "one rotation for a lot", both(whole, {})),
        ("makers in P", "K lies in P", both(plans, "ghost") + both(plans, "outside")), ("indexes", "the bound on entries by coins", forms(early, "none") + forms(early, "own")),
        ("in table", "the index in the table alone", forms(twice, "outside")), ("mark", "the mark alone, for the key", forms(twice, "outside")),
        ("list names plan", "the plan in the digest of the list alone", both(split) + both(side)), ("list", "the form of the list", both(listed, "beyond")),
        ("salt", "the length of salts", both(salted) + both(listed, "short salt")), ("mark size", "the length of marks", forms(listed, "B", "short mark")), ("key form", "the encoding of key openings", both(rogue, "form")), ("table names list", "the list in tab", both(listed, "one") + both(listed, "three")),
        ("length", "the length of w", forms(twice, "length")), ("shift names request", "the request in the shift", forms(early, "hold") + forms(twice, "hold")),
        ("context", "contexts alone", forms(cards, "base")), ("prefix", "the prefix alone", forms(cards, "base")), ("values", "values alone, for a card", forms(cards, "base")),
        ("values, context, prefix", "values, contexts and prefix, at a verifier of the other form", forms(cards, "form")), ("list size", "the size at the verifier alone", forms(cards, "size")),
        ("spare digest", "the digests of spare key lots alone, where openings fit them", ring(barren, "other") + ring(barren, "blurred other")),
        ("spare key", "the openings of spare key lots alone, the same", ring(barren, "other")), ("spares decode", "the decoding of spare openings alone, the same", ring(barren, "blurred other")))

controls(check, TABLE, IDLE, HONEST)
out = [stays(Ring(seed), "late show", True) for seed in range(3)]
check("a limit: the late parties restart, and the doubt stays on true senders in %d of %d" % (sum(out), len(out)), all(out))
for drop in ((), ("hold list",), ("off list",), ("one echo",)):
    out = [walk(Forms(seed, drop), "B" if "one echo" in drop else "AB"[seed % 2]) for seed in range(30 if drop else 100)]
    falls = sum(x > 0 for x, _ in out)
    check("random walks %s: the key shows in %d of %d, of which %d reach a vouch" % ("without the rule " + drop[0] if drop else "under all rules", falls, len(out), sum(v for _, v in out)), bool(falls) == bool(drop))
