"""The forms of the stored value on three and four helpers, on messages (proofs/stored-value.md, Tables A and B and section 4). It also plays a form that pads V from three seeds, signers that hold dealt shares of the key, and a set of four helpers.

Run:  python3 stored_forms_inputs.py   (about five minutes)

Part 1 signs at full size for the ML-DSA-65 verifier of the package cryptography. Part 2 plays moves that must fail under all rules and work with the rules of their row dropped, at T = 2 or 3 and on one key.
Key generation, moves, the adder with its check, the KEM and the links are ideal. Streams and G come from a generator that SHAKE256 seeds. An ask takes one range of bits at all places of a vector.
Tests of the base that stand in a row of three_helpers_toy.py are made here too, and are played there.
"""
import re
import sys

import _stored_forms_four as four
import three_helpers_toy as base
from _inputs_kit import controls
from _stored_forms_plays import *

bad, made = [], []
on = lambda f, *a, forms=OURS: [lambda n, x=x: f(n, *a, x) for x in forms]
ON3 = ("late", "none", "three")


def check(name, holds):
    holds = holds and all(a == b for a, b in re.findall(r"(\d+) of (\d+), and", name))      # a move must work in all its plays
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def signs(net, T, form, roles, kind):
    """Three signatures in this form and one in the plain form, under one key."""
    g = Trio(net, T, T + 1, 0)
    names = sorted(g.S)[1:]
    if kind == "kept":
        deal_out(g)
    if kind == "restart":
        [restart(p) for p in g.H + list(g.S.values())]
    made.extend([bool(signed(g, names, b"m%d" % i, form, roles=roles)) for i in range(3)] + [bool(sign(g, names, b"p", roles=roles))])
    return all(made) and not net.refused


def interrupted(net, form, kept):
    """A signature, a timeout, a stray part at one signer, a restart of all parties, and a second signature."""
    g = Trio(net, 3, 3, 0)
    names = sorted(g.S)
    if kept:
        deal_out(g)
    made.append(bool(signed(g, names, b"a", form)))
    t = Try(g, g.batch(names, [0], form=form), 0, b"b")
    t.start(g.approve(names, b"b")), t.each("close", timeout=True), g.S["h00"].part(d=net.rng.integers(0, Q, (5, 256)))
    [restart(p) for p in g.H + list(g.S.values())]
    g.free = {}
    made.append(bool(signed(g, names, b"b", form)))
    return all(made) and not net.refused


def mixed_forms(net):
    """One key and one set sign in all five forms, twice in turn."""
    g = Trio(net, 3, 3, 0)
    made.extend(bool(sign(g, sorted(g.S), b"p%d" % i) if f == "plain" else signed(g, sorted(g.S), b"m%d" % i, f)) for i in range(2) for f in ALL)
    return all(made) and not net.refused


HONEST = [functools.partial(signs, T=T, form=f, roles=r, kind=k) for T, f, r, k in (
    (3, "late", (0, 1, 2), ""), (3, "none", (1, 2, 0), "restart"), (17, "none", (2, 0, 1), ""), (3, "three", (0, 2, 1), ""), (17, "three", (1, 0, 2), ""), (3, "early", (2, 1, 0), "restart"),
    (17, "early", (0, 1, 2), ""), (3, "late", (1, 2, 0), "kept"), (5, "none", (2, 0, 1), "kept"), (3, "three", (0, 1, 2), "kept"), (5, "early", (1, 0, 2), "kept"))] + [mixed_forms] + [
    functools.partial(interrupted, form=f, kept=i % 2) for i, f in enumerate(OURS)]

TABLE = (
    ("name holds the form", "the form in the name: the key", on(two_forms, forms=("late", "none"))),
    ("settings note the least T", "settings note the least T: a reader took a key that was read", on(lowered)),
    ("no part at a helper, no part at a signer", "no part at the signers, at both ends: a false release", on(with_part, True)),
    ("no part at a helper, hash of d at a helper", "no part at a helper, and the test of the base on its hash: the same", on(with_part, False)),
    ("early plan at a helper, early plan at a signer, step 1 marks the nonce", "early, both tests on the plan and the mark: the key", on(twice_on, "next", forms=["early"]) + on(twice_on, "named", forms=["early"])),
    ("label names the attempt", "no V, the stream names the attempt: the key", [one_mask] * 2),
    ("subkeys name the attempt", "subkeys name the attempt: the key", [lambda n: other_pads(n, "late", "attempt")] * 2),
    ("seeds of V name the attempt", "seeds of V name the attempt: the key, beside the further sum", [lambda n: other_pads(n, "three", "attempt")] * 2),
    ("seeds of V have a use of their own", "seeds of V have a use of their own: the same", [lambda n: other_pads(n, "three", "use")] * 2),
    ("rows wait for deliver, verdicts wait for deliver", "rows and verdicts wait: a release on false high bits", on(shifted)),
    ("verdict covers the list", "verdicts cover the list: the same", on(false_list)),
    ("form from the record", "the form from the record: the key", on(twice_on, "form", forms=ON3)),
    ("approval names the key", "approval names the key: a forgery", on(unapproved, "key")),
    ("approval names the registration", "approval names the registration: the same", on(unapproved, "prints")),
    ("mu is formed", "mu is formed: the same", on(unapproved, "mu")), ("approval ends", "approval ends: two signatures", on(unapproved, "ends")),
    ("unused attempt", "unused attempt: the same", on(unapproved, "unused", forms=ON3)),
    ("free nonce, mark of this attempt", "free nonce and the mark of this attempt: the key", on(twice_on, "next", forms=ON3)),
    ("step 1 closes the others, mark of this attempt", "step 1 closes the others and the mark: the key", on(twice_on, "side", forms=ON3)),
    ("open at step 2, mark of this attempt", "open at step 2 and the mark: the key", on(twice_on, "late", forms=ON3)),
    ("open at step 3, mark of this attempt", "open at step 3 and the mark: the key", on(twice_on, "closed", forms=ON3)),
    ("held as free, free nonce, mark of this attempt", "a nonce that a restart has dropped, at open and at steps 1 and 3: the key", on(twice_on, "lost", forms=ON3)),
    ("marks name the batch", "marks name the batch: the key", on(twice_on, "lifted", forms=ON3)),
    ("step 2 once", "step 2 once: the key", on(other_c, "once")), ("c from the record", "c from the record: the key", on(other_c, "told")),
    ("range of the seeds", "range of the seeds: a release on false high bits", on(raised)),
    ("response after the mark", "bits of the response after the mark: the key", on(twice_on, "bits", forms=ON3)),
    ("step 3 marks the nonce", "step 3 marks the nonce: the key", on(twice_on, "next", forms=ON3)),
    ("step 4 after step 3", "step 4 after step 3: a false release", on(guessed, forms=ON3)),
    ("step 4 once, approval ends", "step 4 once and the end of the approval: the same", on(lied, "twice")),
    ("T1 and T2", "T1 and T2: the same", on(lied, "low")), ("T3", "T3: the same", on(lied, "psi")),
    ("seeds from the record", "seeds from the record: a release on false high bits", on(lied, "record")),
    ("seeds under the lock", "seeds under the lock: the same", on(lied, "outside")), ("low part under the lock", "low part under the lock: a false release", on(lied, "lock")),
    ("roles at a signer", "dealt shares, roles at a signer: the key", on(bared, "roles")),
    ("registration of the shares", "dealt shares, fingerprints of the shares: the key", on(bared, "strangers")), ("hash of the view", "dealt shares, hash of the view: a false release", on(averaged)),
    ("lock keys of the stage", "dealt shares, lock keys of the stage: 11 equations on the key in one attempt", on(two_keys)),
    ("storing ends all batches", "dealt shares, storing ends all batches: the key", on(redealt)))

both = on(twice_on, "next", forms=["early"]) + on(twice_on, "named", forms=["early"])
every = [p for how in ("next", "side", "late", "closed", "lost") for p in on(twice_on, how, forms=ON3)]
moved = [lambda n, x=x: moved_form(n, *x) for x in (("early", "late"), ("early", "none"), ("three", "late"), ("late", "none"))]
IDLE = (
    ("early plan at a helper", "early, the test of a helper alone", both), ("early plan at a signer", "early, the test of a signer alone", both),
    ("early plan at a helper, early plan at a signer", "early, both tests", both), ("step 1 marks the nonce", "early, the mark alone", both),
    ("same pool at an evaluator, same pool at a signer", "the form of a named nonce, among these forms", moved),
    ("no part at a helper", "no part, at a helper alone", on(with_part, True) + on(with_part, False)), ("no part at a signer", "no part, at a signer alone", on(with_part, True) + on(with_part, False)),
    ("mark at step 4", "the mark at step 4", on(guessed_after, forms=ON3)),
    ("free nonce", "a free nonce alone", every), ("mark of this attempt", "the mark of this attempt alone", every), ("step 1 closes the others", "step 1 closes the others alone", every),
    ("open at step 2", "open at step 2 alone", every), ("open at step 3", "open at step 3 alone", every), ("open at an ask", "open at an ask", on(closed_ask, forms=ON3)),
    ("step 4 once", "step 4 once alone", on(lied, "twice")))

# Plays of three idle rows, with the rules that stop them dropped too: they can win, and they need the rules of their row dropped.
POOL, STOPS = ("same pool at an evaluator", "same pool at a signer"), ("step 1 closes the others", "mark of this attempt")
REACH = (("the form of a named nonce", moved, POOL, STOPS), ("open at an ask", on(closed_ask, forms=ON3), ("open at an ask",), ("response after the mark",)),
         ("the mark at step 4", on(guessed_after, forms=ON3), ("mark at step 4",), ("free nonce", "step 4 after step 3")))

TABLE, IDLE = TABLE + four.TABLE, IDLE + four.IDLE
rules = lambda rows: {r for row in rows for r in row[0].split(", ")}
ELSEWHERE = rules(base.TABLE + base.IDLE) - rules(TABLE + IDLE)


class Met(set):
    def add(s, rule): return rule in ELSEWHERE or super().add(rule)


def make(seed, drop):
    net = World(seed, drop)
    net.met = Met()
    return net


if __name__ == "__main__":
    controls(check, TABLE, IDLE, HONEST + four.HONEST, make)
    for text, plays, own, more in REACH:
        won = [sum(bool(p(make(i, d))) for i, p in enumerate(plays)) for d in (own + more, more)]
        check("control, the plays on %s: %d of %d work without %s too, and %d with the rules of the row kept" % (text, won[0], len(plays), " and ".join(more), won[1]), won == [len(plays), 0])
    check("%d signatures in %d honest runs on three helpers, each the stock pass on its nonce and accepted by the verifier" % (len(made), len(HONEST)), all(made))
    check("%d signatures in %d honest runs on four helpers, the same" % (len(four.MADE4), len(four.HONEST) - 1), all(four.MADE4))
    print("%d rows with %d plays, and %d rows with %d plays where none was found" % (len(TABLE), sum(len(r[2]) for r in TABLE), len(IDLE), sum(len(r[2]) for r in IDLE)))
    sys.exit(1 if bad else 0)
