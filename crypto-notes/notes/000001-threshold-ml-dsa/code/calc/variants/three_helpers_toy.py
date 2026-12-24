"""Nunatak by three helpers on messages (proofs/nunatak-helpers.md, Tables A to C and section 5).

Run:  python3 three_helpers_toy.py   (five to eight minutes)

Part 1 signs at full size for the ML-DSA-65 verifier of the package cryptography, in the plain form and in the form that opens the high bits by seeds. Part 2 plays moves that must fail under all rules and work with the rules of their row dropped. Part 3 plays the limits of section 5, which hold under all rules.
Some rows of Part 2 play three further forms: signers that keep shares from a dealing (form K), a part d of the key held by the signers, and a form with no oracle G (bare).
A false release opens the seeds of the hidden piece on an attempt that the loop of FIPS 204 refuses: a true value fails (T1) to (T3), or the high bits or the rounding of the nonce are false.
Key generation, refresh and repair, the adder with its check, the KEM and the links are ideal. Lock keys have 396 elements in all forms.
The parties do not make these tests of the tables: FIPS 203 on keys, the caller's run in a reply, a named nonce that stands twice, the length of a context, kept pools and writes before an answer.
"""
import copy
import itertools
import sys

from _inputs_kit import controls
from _three_helpers_stage import *

bad = []
on = lambda f, *a: [lambda n: f(n, *a)] * 3


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def signs(net, T, form, roles, kind, count=3):
    g = Group(net, T, T + 1, 0)
    names = sorted(g.S)[1:]
    if kind == "part":
        d = net.rng.integers(0, Q, (5, 256))
        [h.shift(d=d) for h in g.H], [g.join(j) for j in g.S], [p.part(d=d) for p in g.S.values()]
    if kind in ("kept", "replaced"):
        deal_out(g)
    if kind == "replaced" and not (replace(g, 1) and all(load(g, sorted(g.S)[:T])) and deal_out(g, roles=(2, 0, 1))):
        return False
    if kind == "restart":
        [restart(p) for p in g.H + list(g.S.values())]
    return all(sign(g, names, b"m%d" % i, form=form, roles=roles) for i in range(count)) and not net.refused


def relied(net):
    g = Group(net, 3, 3, 0)
    r = Reader(net, g.trio, "made", 3, g.pairs())
    [restart(h) for h in g.H]
    asked = r.ask()
    return r.take(reports=[h.report(asked=asked) for h in g.H]) == g.pk


def reshared(net):
    """Form K: a load and a dealing to a longer list, with restarts between the steps. Batches go on until the signers store."""
    g, names = kept(net, 3, 3, 0, None), ["h00", "h01", "h02"]
    g.join("a00")
    ok = all(load(g, names)) and all(restart(h) for h in g.H) and sign(g, names, b"a")
    deal_out(g, erase=False)
    ok = ok and wipe(g, 0) and all(restart(p) for p in g.H + list(g.S.values())) and g.H[1].erase(receipts=g.H[0].again()) and g.H[2].erase(receipts={j: p.again() for j, p in g.S.items()})
    return ok and sign(g, ["a00", "h00", "h02"], b"b") and not net.refused


def repaired(net):
    """Form K: a helper is lost between a dealing that all have stored and the erasure. The signers restart after they register."""
    g, names = kept(net, 3, 3, 0, None), ["h00", "h01", "h02"]
    ok = all(load(g, names)) and deal_out(g, erase=False) and replace(g, 2) and all(restart(p) for p in g.S.values())
    return ok and deal_out(g) and sign(g, names, b"a") and not net.refused


def helpers(net, how, two):
    """Form K after the erasure. The lists of helpers 0 and 1, or of helper 0 alone, meet one signature or the kept messages of the dealing."""
    g, names = kept(net, 2, 2, 0, None), ["h00", "h01"]
    seeds = {j: {0: bytes(32)} | g.H[0].list[j] | (g.H[1].list[j] if two else {}) for j in names}
    if how == "dealing":
        did = net.dealing(g.desc)
        share = lambda j: sum(g.sent[j][sender(J)][J]["share"][0][0] - F(carrier(net, seeds[j], sender(J), J, did), did, "s", "pad") for J in range(3)) % Q
        return is_key(at_zero({x: share(j) for x, j in enumerate(names, 1)}))

    def run(t):
        got = t.upto(g.approve(names, b"m"))
        return got is not None and g.verifies(t.finish(t.psi, got), b"m") and is_key(quotient(t.psi - sum(F(k, t.n[0], "xi", t.n[1]) for j in names for k in seeds[j].values()), 8 * t.c))
    return until(g, lambda: g.batch(names, [0, 1, 2, 3]), 8, judge=run)


def signers(net, evil):
    """Form P with no corrupt helper. Two signers prepare a batch, and the seeds of the first evil ones meet its first row."""
    g = Group(net, 2, 2 - evil, evil)
    names = sorted(g.S)
    B = g.batch(names, [0])
    return is_key(Attempt(g, B, 0, b"m").s() + sum(F(k, B["rid"], "s") for j in names[:evil] for k in g.S[j].seeds.values()))


def copied(net, twin):
    """The memory of an honest signer is copied after accept, and the copy takes the same attempt on another message."""
    g = small(net, None)
    B, h = g.batch(TWO, [0]), g.S["h00"]
    other = copy.copy(h)
    other.batch, other.nonce, other.appr = copy.deepcopy((h.batch, h.nonce, h.appr))
    p = psi(g, B, 0)
    g.S["h00"] = other if twin else h
    return from_psi(p, psi(g, B, 0, b"n"))


def half_moved(net, to):
    """These helpers take up a new run. No batch runs in any order of roles, on the old seeds or after a new registration."""
    g = Group(net, 2, 2, 0)
    move(g, {0: 0, 1: 0, 2: 0}, to)
    runs = lambda: any(g.batch(sorted(g.S), [0], roles=r) for r in itertools.permutations(range(3)))
    return not runs() and not (all([g.again(j) for j in g.S]) and runs())


def silent(net, only):
    """Form K: the dealing reaches these names only."""
    g = Group(net, 2, 3, 0)
    return not deal_out(g, only=only) and not g.batch(["h00", "h01"], [0])


def false_part(net, by):
    """Form K: helper 2 shifts its part of a key tag at each signer by one random value. All store and erase, nothing signs or loads, and two signers recover the key."""
    g, names, shift = Group(net, 2, 2, 0, 2), ["h00", "h01"], by * net.rng.integers(0, Q, (256, 11))
    ok = deal_out(g, change=lambda j, sent: sent[2][1].update(part=(sent[2][1]["part"] + shift) % Q)) and not net.refused
    return ok and not sign(g, names, b"m") and replace(g, 2) and not all(load(g, names)) and is_key(recover(g, names))


def rare(n=20000):
    """The move on own t needs an attempt that passes (T1) and (T3) and fails (T2). Gives the failures among n uniform low parts that pass (T1), and the mean count of attempts."""
    r, a, b = np.random.default_rng(0), 512 + 16 * BETA, 128 + 8 * BETA
    fails = sum(not low_test(r.integers(0, 16, (6, 256)), sample_in_ball(r.bytes(48)), r.integers(a, Q - a, (6, 256)), KEY.t0) for _ in range(n))
    return fails, n, round(n / fails / ((1 - 2 * a / Q) ** 1536 * (1 - 2 * b / Q) ** 1280), -2)


LIMITS = (("T signers, form P: the key from one batch; T - 1 signers", signers, (2,), (1,)), ("a copied signer: the key from two responses on one nonce; no copy", copied, (True,), (False,)),
          ("a refresh that one helper has stored: no batch runs; stored by all", half_moved, ((0,),), ((0, 1, 2),)))

TABLE = (
    ("link of an offer", "link of an offer: the key, from old seeds or in form K", on(renewed, "false") + on(exposed, "offers")), ("link of an offer, echo", "link of an offer and echo: the key, from new seeds", on(offered, "keys")),
    ("echo", "echo: the key from two helpers in turn", on(offered, "signed")), ("one run, echo", "one run and echo: the same, on a read that spares the identity key", on(offered, "run")), ("offer names the try", "the try in an offer: the key", on(renewed, "old")),
    ("offer names the signer, offer names the key of the signer", "the name and its key in an offer: the key", on(renewed, "other")),
    ("removal ends the admission", "removal ends the admission: the key", on(back, "seeds") + on(back, "key")), ("link of a reply", "link of a reply: the key", on(usurped, "reply")),
    ("reply names the helper", "a reply names the key of the helper: an approval for strangers signs", on(relayed)),
    ("one name for a key", "one name for a key: the key", on(usurped, "second")), ("no offer while listed", "no offer while listed: the key", on(usurped, "stolen")),
    ("removal ends tries", "removal ends tries: the key", on(usurped, "waiting")), ("an offer drops waiting seeds", "an offer drops waiting seeds: the key", on(waiting)),
    ("a new run draws a token key", "a new token key: a false release, or the key in form K, from two helpers in turn", on(token_in_turn) + on(dealing, "token")),
    ("a new run keeps least T and names", "a new run keeps the least T: taken", on(reports, "moved")), ("keys of the names", "keys of the names: taken", on(reports, "keys")),
    ("trio in a report", "trio in a report: taken", on(reports, "trio")), ("job in a report", "job in a report: taken", on(reports, "job")),
    ("tests before the fresh value", "tests before the fresh value: an exchange on seeds listed later", on(late, "tests")), ("same plan at an evaluator", "the same plan at an evaluator: the same", on(late, "plan")),
    ("d is kept", "d is kept: a false release", on(part, "early")),
    ("own stage", "own stage: 11 equations on the key in one attempt, and the key from 128", on(staged) + [lambda n: staged(n, 2, 64)]), ("stage at a signer", "stage at a signer: the key", on(load_twice)),
    ("the erasure ends all work", "the erasure ends all work: 11 equations on the key", on(inside)), ("storing ends all batches", "storing ends all batches: the same", on(restored)),
    ("dealing names the load, no order after a dealing, numbers rise", "a dealing names its load, bars orders and has a new number: the hidden lock key", on(two_loads)),
    ("numbers rise", "numbers rise on one count: no load or dealing goes on, or no step", on(split_stage, "crossed") + on(split_stage, "again")),
    ("dealing names the load", "a dealing names its load: no load or dealing goes on", on(split_stage, "loads")), ("no order after a dealing", "no order after a dealing: no step goes on", on(split_stage, "order")),
    ("a hold bars the erasure", "a hold bars the erasure: the same", on(split_stage, "hold")), ("receipts are given again", "receipts are given again: the same", on(split_stage, "receipts")),
    ("an order ends a load", "an order ends a load: the dealing stops", on(split_stage, "old")), ("a load keeps its seeds", "a load keeps its seeds: a false key is dealt", on(moved_seeds)),
    ("echoes name the order", "echoes name the number of the order: a new load and a new dealing stop", on(split_stage, "replay")),
    ("a new run ends the dealing", "a new run ends the dealing: 11 equations on the key in one load", on(mixed, "late")), ("a new key finds no stage", "a new key finds no stage: the same", on(mixed, "key")),
    ("a description ends the load", "a description ends the load: no step goes on", on(split_stage, "echoes")), ("an order ends the description", "an order ends the description: no load or dealing goes on", on(split_stage, "values")),
    ("a new key drops the hash of d", "a new key drops the hash of d: a false release", on(part, "new")),
    ("stage at a repair", "stage at a repair: 11 equations on the key in one load", on(mixed, "new")), ("d stays", "d stays: the part is lost", on(part, "lost")),
    ("ordered load", "an ordered load: the dealing stops", on(stray)),
    ("hash at a repair", "hash at a repair: 11 equations on the key in one load", on(false_lock, False)), ("two hashes of a lock key", "two hashes of a lock key: the same", on(false_lock, True)),
    ("new seeds", "new seeds for each try: the key", on(usurped, "strangers")),
    ("one-time keys, pad names the offer", "one-time keys and the offer in the pad: w1 before any message", on(copies, "boxes")), ("tag on the store", "tag on the store of a helper: the key", on(stored)),
    ("own run, a new run empties the list", "own run and the empty list: the hidden lock key", on(twice, "move")), ("a new run empties the list", "the empty list: the key from two helpers in turn", on(in_turn)),
    ("a new run ends all work", "a new run ends all work: a false release", on(between, "move")),
    ("link of a report", "link of a report: taken", on(reports, "link")), ("fresh string", "fresh string: taken", on(reports, "old")), ("key and run", "key and run: taken", on(reports, "run")),
    ("least T", "least T: taken", on(reports, "least")), ("all names", "all names: taken", on(reports, "names")),
    ("own t", "own t: a false release", on(false_key, "t")[:1]), ("T names", "T names: the key; a false key in a load", on(sets, "short") + on(reloaded, "short")),
    ("rising at a helper", "rising names at a helper: the key", on(sets, "repeat")), ("rising at a helper, rising at a signer", "rising names at both: w1 before any message; a false release in form K", on(sets, "sixteen") + on(scaled, "repeat")),
    ("prints at a helper", "fingerprints at a helper: the key", on(twice, "prints")), ("name holds the old batch", "the old batch in the name: the key", on(renamed)),
    ("name holds the form", "the form in the name: one pad on two messages", on(engine, "form")), ("own fresh value of an evaluator", "own fresh value of an evaluator: a second exchange", on(engine, "restart")),
    ("an evaluator spends it", "an evaluator spends it: the same", on(engine, "again")), ("seeds are kept", "seeds are kept: a false release", on(between, "seeds")), ("token", "token: a false release", on(olds, "token")),
    ("same pool at an evaluator, same pool at a signer", "the same pool at evaluators and signers: a false release", on(shifted, "pool") + on(olds, "form")),
    ("hash of the old request, same pool at a signer", "hash of the old request and the pool at a signer: the same", on(shifted, "hash")),
    ("rows wait for deliver, verdicts wait for deliver", "rows and verdicts wait: a false release", on(spoiled)), ("rows wait for deliver, first verdict", "rows wait and the first verdict: the same", on(spoiled)),
    ("masks on both pieces", "masks on both pieces: the key", on(parts)), ("label names the attempt", "labels name the attempt: the key", on(low_twice, "label")),
    ("own fresh value", "own fresh value of a signer: the key", on(low_twice, "replay")), ("a signer spends it", "a signer spends it: the key", on(nonce, "again")),
    ("marks name the batch", "marks name the batch: the key", on(nonce, "lifted")), ("held as free, free nonce", "held as free, at both steps: the key", on(nonce, "lost")),
    ("approval names the key", "approval names the key: a forgery", on(forged, "key")), ("approval names the registration", "approval names the registration: a forgery", on(forged, "prints")),
    ("mu is formed", "mu is formed: a forgery", on(forged, "mu")), ("approval ends", "approval ends: two signatures", on(forged, "ends")),
    ("unused attempt", "unused attempt: the key", on(low_twice, "unused")), ("free nonce", "free nonce: the key", on(nonce, "spent")), ("step 1 closes the others", "step 1 closes the others: the key", on(nonce, "side")),
    ("step 2 once", "step 2 once: the key", on(low_twice, "once")), ("range of e", "range of e: a false release", on(told, "e")), ("step 3 once", "step 3 on an open attempt: the key", on(nonce, "closed")),
    ("T1 and T2", "T1 and T2: a false release", on(told, "low")), ("step 3 marks the nonce", "step 3 marks the nonce: the key", on(nonce, "spent")), ("T3", "T3: a false release", on(told, "psi")),
    ("low part from the record", "low part from the record: a false release", on(told, "record")), ("step 4 once, approval ends", "step 4 once and the end of the approval: a false release", on(told, "twice")),
    ("high bits under the lock", "high bits under the lock: a false release", on(told, "outside") + on(told, "outside", "seeds")),
    ("range of the seeds", "range of the seeds: a false release", on(told, "seed", "seeds")), ("first verdict", "first verdict, on a list: a false release", on(listed, 2) + on(listed, 2, "bare")),
    ("second verdict", "second verdict: the same", on(listed, 1) + on(listed, 1, "bare")), ("verdict covers the list", "verdicts cover the list: the same", on(listed, None) + on(listed, None, "bare")),
    ("verdict on two seeds", "keys of verdicts on two seeds: the same", on(listed, 2)), ("preimages", "preimages: a false release", on(preimage, True)),
    ("hash of d at a signer", "hash of d at a signer: a false release", on(part, "signer")), ("hash of d at a helper", "hash of d at a helper: the same", on(part, "helper")),
    ("one move", "one move: the same", on(part, "second")), ("moves keep the hash of d", "moves keep the hash of d: the same", on(part, "refresh")),
    ("the move has a new name, a new run empties the list, hash of d at a helper", "new name, empty list and hash of d: the hidden lock key", on(twice, "part")),
    ("polynomials name the list", "polynomials name the list: the key", on(dealing, "lists")), ("private coins", "private coins: the key", on(dealing, "coins")), ("pads on both seeds", "pads on both seeds: the key", on(dealing, "pads")),
    ("MAC on a share", "MAC on a share: a false share is stored", on(dealing, "mac")), ("hash of a share", "hash of a share: the same", on(dealing, "hash")), ("receipts of all", "receipts of all: the key is lost", on(dealing, "erased")),
    ("roles at a signer", "roles at a signer, form K: the key", on(exposed, "roles")), ("same plan", "the same plan at a signer, form K: the key", on(exposed, "plan")),
    ("registration of the shares", "registration of the shares: the key", on(exposed, "other")), ("approved trio", "approved trio: the key; shares are lost", on(exposed, "load") + on(overwritten, "strangers")),
    ("tries on the old trio end", "tries on the old trio end: the key from two helpers in turn", on(duties, "after") + on(duties, "after", "restart")),
    ("the survivors drop what waits", "the survivors drop what waits: the same", on(duties, "early", "restart")), ("no word on the old trio", "no word on the old trio: the same", on(duties, "late")),
    ("tag on the store of a signer", "tag on the store of a signer: the key", on(exposed, "store")), ("points from the dealing", "points from the dealing: a false release", on(scaled, "points")),
    ("T names, T names at a signer", "T names at both, form K: a false release", on(scaled, "short")), ("newer dealing", "a newer dealing: shares are lost", on(overwritten, "older")),
    ("hash of the view", "hash of the view, form K: a false release", on(mean)), ("lock on d", "lock on d: a false key is taken", on(reloaded, "lock")),
    ("label names d", "the label names d: the same", on(reloaded, "label")), ("echo on d", "echo on d: the same", on(reloaded, "echo")))

IDLE = (
    ("one run", "one run in three offers alone", on(offered, "run")), ("offer names the signer", "the name in an offer alone", on(renewed, "other")),
    ("offer names the key of the signer", "the key of the name in an offer alone", on(renewed, "other")), ("reply names the offer", "the offer in a reply", on(copies, "named")), ("one-time keys", "one-time keys alone", on(copies, "boxes")),
    ("pad names the offer", "the offer in the pad alone", on(copies, "boxes")), ("own run", "own run alone", on(twice, "move")), ("the move has a new name", "the new name alone", on(twice, "part")), ("own rho", "own rho", on(false_key, "rho")),
    ("roles at a helper", "roles at a helper", on(others, "roles")), ("roles at a helper, roles at a signer", "roles at both, form P", on(others, "roles")), ("caps", "caps", on(others, "caps")), ("own prints", "own fingerprints", on(others, "prints")),
    ("rising at a signer", "rising names at a signer alone", on(sets, "sixteen")), ("form of its settings", "a form of the settings", on(loose, "form")), ("each nonce has an attempt", "each nonce has an attempt", on(loose, "unnamed")),
    ("a timeout spends the nonce", "a timeout spends the nonce", on(loose, "timeout")), ("new pieces end the dealing", "new pieces end the dealing", on(described)),
    ("same pool at an evaluator", "the pool at an evaluator alone", on(olds, "pool")), ("same pool at a signer", "the pool at a signer alone", on(olds, "pool") + on(olds, "hash")), ("hash of the old request", "the hash of the old request alone", on(olds, "hash")),
    ("old request at the dealer", "the old request at the dealer", on(olds, "pool", 2)), ("held as free", "held as free alone", on(nonce, "lost")), ("rows wait for deliver", "rows wait alone", on(spoiled)), ("verdicts wait for deliver", "verdicts wait alone", on(spoiled)), ("first verdict, second verdict", "both verdicts, plain form", on(spoiled)),
    ("step 4 once", "step 4 once alone", on(told, "twice")), ("step 5 follows step 4", "step 5 follows step 4", on(preimage, False)), ("T names at a signer", "T names at a signer alone", on(scaled, "short")))

if __name__ == "__main__":
    print("1. Honest runs, three signatures each")
    runs = [(3, "plain", (0, 1, 2), ""), (17, "plain", (2, 0, 1), ""), (3, "seeds", (1, 0, 2), "restart")]
    for i, r in enumerate(runs):
        check("T = %d, form %s, roles %s %s" % r, signs(World(i), *r))
    g = Group(World(0), 2, 2, 0)
    sig = sign(g, sorted(g.S), b"m")
    check("the verifier refuses a changed bit and another message", g.verifies(sig, b"m") and not g.verifies(bytes([sig[0] ^ 1]) + sig[1:], b"m") and not g.verifies(sig, b"n"))
    print("\n2. Moves that fail under all rules and work with the rules of their row dropped")
    controls(check, TABLE, IDLE, [relied, reshared, repaired], World)
    print("own t: %d of %d uniform low parts that pass (T1) fail (T2), so the move takes about %d attempts in the mean" % rare())
    print("\n3. Limits under all rules, each beside a control")
    for text, play, *both in LIMITS:
        a, b = (sum(bool(play(World(i), *x)) for i in range(3)) for x in both)
        check("%s: %d of 3; %d of 3" % (text, a, b), a == 3 and b == 0)
    sys.exit(bool(bad))
