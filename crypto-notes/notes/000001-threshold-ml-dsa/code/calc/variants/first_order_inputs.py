"""Nunatak on oblivious transfer, with batches in the order of section 2: tests of the protocol's rules, and sessions beside a move of the key (proofs/nunatak-ot.md).

Run:  python3 first_order_inputs.py          (under two minutes)

Parties take messages. The signer is that of carried_inputs.py, at full size, with real tags on blocks under digits below 8, two combinations and a key step on one residue, over adders, proofs, transfers and channels that are ideal.
Here tags leave with the combinations and are tested there, step 7 has two hashes, and the echo comes last. The move of the key is ideal.
Each play is a move of a lying coordinator with corrupt parties. It must fail under all rules and work with the rules of its row dropped.
A false release is one that the tests refuse on the true values, or that is no pass of FIPS 204's loop on the true nonce under the same challenge.
"""
import sys
from functools import partial

import _first_order_plays as E
from _inputs_kit import controls

C, bad = E.C, []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        bad.append(name)


def on(f, *hows, n=2): return [partial(f, how=h) for h in hows for _ in range(n)]
def also(plays): return plays + [C.beside(plays[0])]      # once more, with two honest signers beside one cheater


key, made = partial(on, C.false_share), partial(on, C.made)
ROWS = (
    ("exact weights", "weights that reach the width of a mask and no further: a false release, at 3 of 5 in up to 400 attempts", [E.wide] * 2),
    ("relation", "each attempt meets the relation for xi': a false release", also(made("point"))),
    ("relation", "the same rule: X' moves by 8q, and the release verifies on a twin message under a function H built for it", on(E.twin, "u2")),
    ("one dither", "the dither of an attempt is one entry: the same", on(E.twin, "u2b")),
    ("named nonce", "the relation reads the Y of the nonce that the request names: a false release", also([E.swapped] * 2)),
    ("one dither", "each dither is one entry, for attempts and for nonces: the same", on(E.dither, "attempt", "nonce")),
    ("roots first", "piece 2 waits for all first roots: a false share under true tags, and a false release", also([E.late_root] * 2)),
    ("new keys first", "it waits for the keys on new blocks: a false release", also(on(E.late_tags, "new"))), ("mask keys first", "on mask blocks: the same", also(on(E.late_tags, "mask"))),
    ("keys first", "on shares: a false share under true tags, and a false release", also([C.late_share] * 2)),
    ("same combinations", "the proof reads the first copy of the combinations: a false release", also(on(E.copies, "combos"))),
    ("batch tags", "tags are tested in step 6: the same", also([C.columns] * 2)), ("old tags", "a carried Y on its old tags: the same", also(on(C.moved, "plain"))),
    ("Y apart", "Y and u have tags apart: the same", also(on(C.moved, "dither"))), ("failure ends", "a failed test of tags ends the session: all digits, then a false release", [C.digits]),
    ("same y", "the first copy of y is final: a false share under true tags, and a false release", also(on(E.copies, "y"))),
    ("first hashed", "the verifier sends a hash and not the tag: the same", also(on(E.answered, "plain"))), ("key hash", "the second hash is tested: the same", also(key("plain"))),
    ("two labels", "the two hashes have two labels: the same", also(on(E.answered, "back"))),
    ("first hash, second hashed", "the prover tests the first hash, and answers by a hash: a sum on the share", [E.shown_tag] * 2),
    ("echo", "equal echoes: two honest signers pass on two values of one cheater", on(C.views, "attempt", "nonce")),
    ("first batch", "a later batch waits for batch 1: a false share under true tags, and a false release", also(key("later"))), ("share tags", "the share on the tags of the set-up: the same", also(key("untied"))),
    ("claim", "y by the matrix: the same", also(key("claim"))), ("piece waits", "piece 2 waits for the check: the same", also(key("early"))),
    ("fresh nu", "a fresh nu: a sum on the share", on(C.sums_on_share, "nu")), ("pad for each partner", "a second pad for each partner: the same", on(C.sums_on_share, "pad")),
    ("weights hashed", "the prover hashes the weights: the same", on(C.sums_on_share, "weights")),
    ("last check", "the last check under the signer: a false release", made("top")), ("tie", "engine, the adder takes the bits of the matrix (a flag of the ideal proof): the same", [E.untied] * 2), ("slack", "indices within their slack: the same", made("index")),
    ("ranges", "ranges of masks: the same", made("m", "m2")), ("combinations", "combinations by the matrix: the same", on(C.moved, "combos")),
    ("carried free", "a carried nonce is free: c times the share within a cell", also(on(C.stalled, "nonce"))),
    ("batch passed, nonce free", "an attempt of a batch that has passed, and a free nonce: the same", on(C.stalled, "attempt", "carried")),
    ("join locks", "the join locks: c times the share", also(on(C.spoiled, "plain"))), ("own locks", "a pass lifts its own locks: the same", also(on(C.spoiled, "other"))), ("locks stay", "locks stay after a drop: the same", on(C.spoiled, "drop")),
    ("own record", "a session reads its own record, beside a newer one: s1, from 29 attempts on one approval", on(E.across, "beside")),
    ("own record, erase ends", "the same when the old record is erased, which also ends the session: s1", on(E.across, "erased")),
    ("erase ends", "erasure ends the sessions on a record: a signature after it", [E.erased] * 2))
IDLE = (("first hash", "the test of the first hash alone", [E.shown_tag] * 2), ("second hashed", "the hash on the answer alone", [E.shown_tag] * 2),
        ("echo after tests", "the echo after all tests", [E.ahead] * 2), ("request in name", "the request in the name", on(C.split, "stock", "programmed", "three")),
        ("batch passed", "a batch that has passed, alone", on(C.stalled, "attempt", "carried", n=1)), ("nonce free", "a free nonce alone", on(C.stalled, "attempt", "carried", n=1) + on(C.spoiled, "plain", n=1)),
        ("transfer check", "the check of each transfer", [C.tested_bits] * 2), ("drop is final", "a drop is final", on(C.spoiled, "drop")),
        ("all commitments, commitments once, coin opens, sender named", "the rules of a coin, on honest relays (their plays are those of the engine's toy)", key("plain", n=1)))
HONEST = [C.honest(3, 2, (1, 3), 14), C.honest(3, 2, (2, 3), 10), C.honest(5, 3, (1, 2, 5), 10), C.honest(5, 3, (2, 3, 4), 6), C.honest(3, 2, (1, 2), 10, "programmed"), E.both]
print("Honest runs: 40 signatures in the stock form at 2 of 3 and 3 of 5, equal to those of FIPS 204's loop, 10 in the programmed form, on new and carried nonces, and 4 on the old and the new record after a move, all accepted by the verifier")
controls(check, ROWS, IDLE, HONEST, E.World)
nets = [E.World(i, drop) for drop in ((), ("echo after tests",)) for i in (0, 1)]
check("control: in the play on the early echo the second honest signer passes only with the rule dropped", [E.ahead(n) or n.passed for n in nets] == [False, False, True, True])
sys.exit(1 if bad else 0)
