"""Nunatak on oblivious transfer with carried nonces: its sums and the tests of its rules (proofs/nunatak-ot.md).

Run:  python3 carried_inputs.py          (under four minutes)

Parties take messages. The signer runs at full size, with real tags on blocks under digits below 8, two combinations of blocks in a batch and a key step on one residue and 40 transfers, over adders, proofs, transfers and channels that are ideal.
Honest releases go to the ML-DSA-65 verifier of the package cryptography. Each play is a move of a lying coordinator with corrupt parties, or of a cheater beside an honest coordinator in the rows on Verify. It must fail under all rules and work with the rules of its row dropped.
A false release is one that the tests refuse on the true values, or that is no pass of FIPS 204's loop on the true nonce under the same challenge.
A batch that nobody has passed may be spoiled, and then shows its indices and the carried pieces. Where the share shows, the play computes all of it, one part from the answers and the other from the public image.
"""
import math
import os
import sys
from functools import partial

import _carried_plays as C
from _inputs_kit import controls

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        bad.append(name)


lg, q = math.log2, 8380417
add = lambda *bits: lg(sum(2.0 ** b for b in bits))
batch = lambda T: add(-126.4, lg(T * T / 4) + add(-129, 1 - 9 * lg(q), -206.8), lg(T) - 144)
print("The term of a batch with the key step: 2^%.2f at T = 17 and 2^%.2f at T = 40" % (batch(17), batch(40)))
check("it stays under 2^-122.7 and 2^-120.3", batch(17) < -122.7 and batch(40) < -120.3)
check("control: it passes 2^-120 at T = 48", batch(48) > -120)
src, env = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "ot_rounds.py")).read(), {}
exec(src[:src.index("rnd = ")], env)
T, N, p = 17, 25, math.prod(env["rates"](17, 20, 16, 9))
s, b, ses = 64 - lg(p), 64 - 5, 64 - 8
links, calls = ses + lg(T * (T - 1) / 2), add(b + lg(T * (T - 1)), ses + lg(T * (T - 1) * 2.5))      # in a session, for an ordered pair: the trees of tags, the key step and half a turning call
stat = lambda sigma: add(links + add(8 - 220, -125), calls + lg(1.5) - sigma, 2 * links - 256, b - 126.4, ses + batch(T), add(s, b, ses) + lg(T) - 144, s - 298)
each = add(links - 248.9, -206.8, -9 * lg(q), -253, -254, -255)
print("17 of 25, 2^64 signatures: attempts 2^%.1f, batches 2^%.0f, links 2^%.1f, calls 2^%.1f; terms of MLWE 2^%.1f for masks and 2^%.1f for base transfers" % (s, b, links, calls, s + lg(2 * (N - T + 1) + 1), links + 9))
coarse = lambda sigma: add(links + add(8 - 220, -125), calls + lg(1.5) - sigma, 2 * links - 256, add(b, ses) - 120, add(s, b, ses) + lg(T) - 144, s - 298)
print("   statistical terms 2^%.2f, or 2^%.2f with weights of 256 bits; with 2^-120 for each batch and session 2^%.2f and 2^%.2f; for each oracle call 2^%.2f" % (stat(128), stat(256), coarse(128), coarse(256), each))
def sizes(n): return [] if n == 1 else [n] + sizes(n // 2) + sizes(n - n // 2)
def own(n, i): return [] if n == 1 else [n] + (own(n // 2, i) if i < n // 2 else own(n - n // 2, i - n // 2))
rows = lambda f: sum(f(own(T, i)) for i in range(T)) / T * 9 * 17 * 24500 / 8e6
every, near = rows(lambda g: sum(sizes(T)) - len(g)), rows(lambda g: sum(g) - len(g) + len(sizes(T)) - len(g))
print("   product rows received in a batch at M = 24,500: %.1f MB of all groups, %.1f of the own groups with the sums of the others, %.2f more for a signature; weights of 256 bits add %d bytes to a call" % (every, near, (every - near) / 32, 128 * 31 // 8 + 257 * 16))
check("control: the count of base transfers for three pairs and 2^64 sessions is the printed 2^73.6", round(64 + lg(3 * 256), 1) == 73.6)


def on(f, *hows, n=2): return [partial(f, how=h) for h in hows for _ in range(n)]
def also(plays): return plays + [C.beside(plays[0])]      # once more, with two honest signers beside one cheater


ask, key, made, twice, reply = (partial(on, f) for f in (C.approval, C.false_share, C.made, C.twice, C.reply))
ROWS = (
    ("size", "S has T parties: a false release", on(C.sets, "short")), ("distinct", "they are distinct: the same", on(C.sets, "repeat")), ("points", "all L_j from the record: the same", on(C.sets, "points")),
    ("row", "margins from the record: the same", on(C.margins, "row")), ("form", "the form from the record: the same", on(C.margins, "form")), ("t0", "t0 from the record: the same, in up to 1,200 attempts", on(C.hinted, "t0", n=1)),
    ("memory only", "only the record returns: the share", [C.restored] * 2), ("failure ends", "a failed test ends the session: all digits, then a false release", [C.digits]),
    ("approved", "an approval stands: a forgery", ask("none")), ("approval kid", "it names kid: the same", ask("kid")), ("approval set", "it names S: a signature on an approval for another set", ask("set")),
    ("approval context", "it names the context: a forgery", ask("context")),
    ("first batch", "a later batch waits for batch 1: a false share under true tags, and a false release", also(key("later"))), ("keys first", "piece 2 waits for the keys on the share: the same", also([C.late_share] * 2)),
    ("share tags", "the share on the tags of the set-up: the same", also(key("untied"))),
    ("claim", "y by the matrix: the same", also(key("claim"))), ("piece waits", "piece 2 waits for the check: the same", also(key("early"))), ("key hash", "the hash of the tag: the same", key("plain")),
    ("fresh nu", "a fresh nu: a sum on the share", on(C.sums_on_share, "nu")), ("pad for each partner", "a second pad for each partner: the same", on(C.sums_on_share, "pad")),
    ("weights hashed", "the prover hashes the weights: the same", on(C.sums_on_share, "weights")), ("hash only", "the hash and never the tag: the same", on(C.sums_on_share, "tau")),
    ("last check", "the last check under the signer: a false release", made("top")), ("slack", "indices within their slack: the same", made("index")), ("ranges", "ranges of masks: the same", made("m", "m2")),
    ("relation", "X' on Y and the masks: the same", also(made("point"))), ("batch tags", "tags of new blocks: the same", [C.columns] * 2),
    ("old tags", "a carried Y on its old tags: the same", also(on(C.moved, "plain"))), ("Y apart", "Y and u have tags apart: the same", also(on(C.moved, "dither"))), ("combinations", "combinations by the matrix: the same", on(C.moved, "combos")),
    ("echo", "engine, equal digests: two honest signers pass on two values of one cheater", on(C.views, "attempt", "nonce")),
    ("carried free", "a carried nonce is free: c times the share within a cell", also(on(C.stalled, "nonce"))),
    ("batch passed, nonce free", "an attempt of a batch that has passed, and a free nonce: the same", on(C.stalled, "attempt", "carried")),
    ("join locks", "the join locks: the share", also(on(C.spoiled, "plain"))), ("own locks", "a pass lifts its own locks: the same", also(on(C.spoiled, "other"))), ("locks stay", "locks stay after a drop: the same", on(C.spoiled, "drop")),
    ("close taken, close holds lock", "a close needs a taken attempt that holds the lock: the same", on(C.spoiled, "close")),
    ("nonce free, close holds lock", "the nonce is free, and a close needs the lock: the same", on(C.unheld, "locked")), ("closed, close holds lock", "a close is final, and it needs the lock: the same", on(C.unheld, "again")),
    ("nonce free, step 1 keeps locks", "the nonce is free, and step 1 lifts no lock of a batch: the same", on(C.spoiled, "plain")), ("nonce free, lock", "the lock at steps 1 and 3, beside a spoiled batch: the same", on(C.spoiled, "plain")),
    ("unused, nonce free", "an attempt is taken once, and its nonce is free: the share", twice("taken")), ("unused, closed", "it is taken once, and a close is final: the same", twice("retaken")),
    ("first sum", "the first sum is final: the same", also(twice("sum"))), ("nonce free, spent is final", "the nonce is free, and spent is final: the same", twice("spent")),
    ("nonce free, lock", "the lock at steps 1 and 3: the same", also(twice("open"))), ("closed, lock", "a close is final, and the lock: the same", twice("closed")),
    ("nonce formed", "the nonce from the request: a release on another nonce", twice("named")),
    ("mu formed", "it forms mu: a forgery", ask("mu")), ("c formed", "it forms c: the same", ask("c")), ("approval spent", "a release spends the approval: two signatures", ask("again", n=1)),
    ("low window", "the window at step 3: a false release", [C.plain_run] * 2), ("hints", "the count of hints: the same, in up to 1,200 attempts", on(C.hinted, "hints", n=1)), ("high window", "the window at step 4: the same", [C.plain_run] * 2),
    ("weights formed", "it forms the weights: the same", reply("named")), ("weights read sums", "they read the sums: the same", [C.kernel] * 2), ("tags", "tags are tested: the same", also(reply("plain"))),
    ("own values", "its own values from memory: the same", reply("own")), ("all partners", "tags from each partner: a false release, on tags from nobody", reply("only")), ("verify", "an honest coordinator verifies, in the stock form with the hints of MakeHint: a false signature", on(partial(C.bad_output, fips=True), "m")),
    ("verify, tags", "the same with hints against w1, and the tags: a false signature", on(C.bad_output, "zeta")),
    ("verify", "it verifies in the programmed form, with hints against w1: the same", on(partial(C.bad_output, key="programmed"), "m2", "point")))
IDLE = (("transfer check", "the check of each transfer", [C.tested_bits] * 2), ("request in name", "the request in the name", on(C.split, "stock", "programmed", "three")), ("drop is final", "a drop is final", on(C.spoiled, "drop")),
        ("batch passed", "a batch that has passed, alone", on(C.stalled, "attempt", "carried", n=1)), ("unused", "an unused attempt alone", twice("taken", "retaken", n=1)),
        ("lock", "the lock at step 3 alone", twice("open", "closed", n=1) + on(C.spoiled, "plain", n=1)),
        ("nonce free", "a free nonce alone", twice("open", "spent", "taken", n=1) + on(C.spoiled, "plain", "other", "drop", "close", n=1) + on(C.stalled, "attempt", "carried", n=1) + on(C.unheld, "locked", n=1)),
        ("closed", "a final close alone", twice("closed", "retaken", n=1) + on(C.unheld, "again", n=1)),
        ("close taken", "a taken attempt at a close, alone", on(C.spoiled, "close", n=1)), ("close holds lock", "the lock at a close alone", on(C.spoiled, "close", n=1) + on(C.unheld, "locked", "again", n=1)),
        ("weights read mu", "mu in the weights", [C.other_mu] * 2), ("verify", "Verify at the coordinator alone, in the stock form with hints against w1", on(C.bad_output, "u", "m", "zeta", "m2", "point", n=1)),
        ("all commitments, commitments once, coin opens, sender named", "the rules of a coin, on honest relays (their plays are in transfer_engine_toy.py)", key("plain", n=1)))
HONEST = [C.honest(3, 2, (1, 3), 14), C.honest(3, 2, (2, 3), 10), C.honest(5, 3, (1, 2, 5), 10), C.honest(5, 3, (2, 3, 4), 6), C.honest(3, 2, (1, 2), 10, "programmed")]
print("Honest runs: 40 signatures in the stock form at 2 of 3 and 3 of 5, equal to those of FIPS 204's loop, and 10 in the programmed form, on new and carried nonces, all accepted by the verifier")
controls(check, ROWS, IDLE, HONEST, C.Ideal)
last = lambda seed, drop, how: (lambda n: not C.bad_output(n, how) and n.refused[-1][1:])(C.Ideal(seed, [drop]))
check("without Verify a moved share of step 5 leaves a triple with no encoding, in both plays", [last(0, "verify", "u"), last(1, "verify", "m")] == [("output", "encoding")] * 2)
check("without the tags alone Verify refuses the triple on a false share of zeta, in both plays", [last(i, "tags", "zeta") for i in (0, 1)] == [("output", "verify")] * 2)
check("without Verify alone the tags refuse a false share of zeta", last(2, "verify", "zeta") == ("fifth", "tags"))
check("without Verify alone the ranges and the relation refuse a moved X' in the stock form", [last(3, "verify", "m2"), last(4, "verify", "point")] == [("batch_check", "ranges"), ("batch_check", "relation")])
nets = [(C.Ideal(i, ["request in name"]), how) for i, how in enumerate(("stock", "programmed", "three"))]
check("without the request in the name, slack or the relation refuses the split batch", all(not C.split(n, how) and n.refused and {x[1:] for x in n.refused} <= {("batch_check", "slack"), ("batch_check", "relation")} for n, how in nets))
nets = [C.Ideal(i, ["weights read mu"]) for i in range(4)]
check("without mu in the weights the tags refuse two messages, and one message is released", all(not C.other_mu(n) and n.refused[-1][1:] == ("fifth", "tags") for n in nets[:2]) and all(C.other_mu(n, True) for n in nets[2:]))
sys.exit(1 if bad else 0)
