"""The key test with parties that take messages and make the tests of Table K (proofs/nunatak-ot-keys.md), with its terms and bytes.

Run:  python3 key_test_inputs.py          (under two minutes)

Plays run over F_257 with elements of degree 4, eight session trees and 24 product trees on digits of four bits. Two searches on the hash run over F_241 with elements of degree 3, the plays on repeated seeds and on tries at the last hash or at the later test have elements of degree 2, and four rows or runs take the sizes of the text.
Each play is a move of corrupt parties against one honest party. It must fail under all rules and work with the rules of its row dropped.
The ideal tags take a second call under one label, so the row on held keys also stands for the rule that a label serves once. No public key is dealt, and the key has 3^7 values in the search over short keys.
The plays on the limits of the text keep all rules. They copy the process of the honest party, or pay for a search over the whole field.
"""
import sys
from functools import partial
from math import comb, log2

import _key_test_plays as P
from _inputs_kit import controls
from _key_test_parties import FULL, World

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        bad.append(name)


def on(f, *hows, n=2, **k): return [partial(f, how=h, **k) for h in hows for _ in range(n)]


lie, same, share = partial(on, P.false_share), partial(on, P.same_digits), partial(on, P.share)
ROWS = (
    ("waits for the session call", "the seed waits for the call on the share: a false share passes", lie("session late")),
    ("waits for the session call", "the same at the sizes of the text", lie("session late", n=1, z=FULL)),
    ("waits for the product call", "the seed waits for the call on nu: the same", lie("product late")),
    ("keys are held", "one call for a label, whose keys are held: the same", lie("second call")),
    ("first seed fresh", "the first seed is fresh: the same", lie("known")),
    ("seed once", "step 2 runs once: the same, by seeds until the weight on the error vanishes", [P.seeds] * 2),
    ("session tags", "tags on the session trees: the same", lie("true y")),
    ("count of tags", "the count of tags: the same", lie("no tags")),
    ("last hash", "the last hash: the same", lie("plain")),
    ("last hash", "the same at the sizes of the text", lie("plain", n=1, z=FULL)),
    ("y from step 4", "y from step 4: the same", lie("other y")),
    ("keys of this partner", "stored keys of this partner: the same", lie("who")),
    ("all partners", "a pass toward each partner: the same", lie("skip")),
    ("later tags", "the later test, which stands for signing: a false value passes", lie("later")),
    ("a failure ends", "a failure ends the session: a false value passes, by tests on quarters of the digits and tries at the later test", [P.tries] * 2),
    ("a failure ends, trees passed", "the same end, with the start on trees that have passed: the key of the session by halving, then a false value", [P.halves] * 2),
    ("a failure ends, turns once", "the same end, with one try of step 4: this key by tries, then a false value", [P.digits] * 2),
    ("only the record returns", "only the record returns, for the digits of a session: the same", [P.returns] * 2),
    ("a failure ends, all partners", "the end, with a pass toward each partner: a false share, on digits that four others halved", [P.five] * 2),
    ("a failure ends, one try", "the end, with one try of the last hash: a false share, by tries on the lasting key", [P.last_tries] * 2),
    ("digits for a session", "digits for this session: the lasting key, then a false share", same("sessions")),
    ("digits for a session", "the same at the sizes of the text, from eight values delta", same("sessions", n=1, z=FULL)),
    ("only the record returns", "only the record returns, at a verifier: the same", same("sessions")),
    ("digits for a partner", "digits for this partner, among nine: the same", same("partners")),
    ("turns once", "step 4 runs once: the same", same("again")),
    ("starts once", "the start at a verifier runs once: the same", same("starts")),
    ("count of trees", "the count of trees is formed: the same", [P.few_trees] * 2),
    ("product tags, second seed after the check", "tags on the product trees, with the late seed: the same, by one guess in each session", [P.coordinates]),
    ("product tags, second seed fresh", "these tags, with a fresh second seed: the same", [P.coordinates]),
    ("nu for a session", "nu for this session: the share shows", share("nu session")),
    ("only the record returns", "only the record returns, at a prover: the same", share("nu session")),
    ("nu for a partner", "nu for this partner: the same", share("nu partner")),
    ("a for a session", "a for this session: the same", share("a session")),
    ("a for a partner", "a for this partner: the same", share("a partner")),
    ("shows once", "step 3 runs once: the same", share("again")),
    ("the hash and not the tag", "the hash and never the tag: the same", share("tag")),
    ("pad", "a pad in the record: the same, by a search over short keys", share("search")),
    ("tags once", "one answer in step 5: the same, by one search on 512 answers", on(P.targets, "answers", n=1)),
    ("name in the hash", "the name in the last hash: the same, by one search on 512 sessions", on(P.targets, "names", n=1)),
)
IDLE = (
    ("product tags", "tags on the product trees alone", [P.coordinates]),
    ("second seed after the check", "the late seed alone", [P.coordinates]),
    ("second seed fresh", "a fresh second seed alone", [P.coordinates]),
    ("a failure ends", "the end at a failure, by the four plays that drop a second rule", [P.halves, P.digits, P.five, P.last_tries] * 2),
    ("trees passed", "the start on trees that have passed alone", [P.halves] * 2),
    ("one try", "one try of the last hash alone", [P.last_tries] * 2),
    ("name in the hash", "the name in the last hash, by a replay", lie("replay")),
    ("count at the prover", "the prover's count of trees, on keys and digits that a verifier names", share("named")),
    ("binds once", "step 1 once, by a repeat before each new seed", share("bind")),
)
controls(check, ROWS, IDLE, [P.honest, partial(P.honest, T=5), partial(P.honest, T=2, z=FULL)], World)

nets = [World(i, ("product tags", "second seed fresh")) for i in range(6)]
won = sum(P.coordinates(w) for w in nets)
check("the guesses on coordinates of the lasting key work in %d of 6 runs, after %s sessions" % (won, ", ".join(str(w.count) for w in nets)), won == 6 and 400 < sum(w.count for w in nets) / 6 < 600)
nets = [World(i, ("a failure ends",)) for i in range(2)]
check("with only the end dropped, the fifth prover passes step 6 on a false share, and the pass toward each partner refuses the use", all(not P.five(w) and set(w.ps[0].ok) == {5} and w.refused[-1][1:] == ("opened", "all partners") for w in nets))
print("Limits, under all rules")
for text, play, control in (("a copy of a prover after step 1, in each session: the share shows", partial(P.share, how="copy"), ("one process", partial(P.share, how="again"))),
                            ("a copy of a verifier that draws the same seed: a false share passes", partial(P.copied_seed, how="same"), ("copies that draw apart", partial(P.copied_seed, how="apart"))),
                            ("eight copies of a verifier that draw apart: the lasting key, then a false share", partial(P.same_digits, how="copies"), ("one process", partial(P.same_digits, how="again"))),
                            ("copies of a verifier that go on after a failed test: the key of the session, then a false value", partial(P.copied_tests, how="copies"), ("one process", partial(P.copied_tests, how="one")))):
    won, lost = (sum(bool(f(World(i))) for i in range(2)) for f in (play, control[1]))
    check("%s: %d of 2, and %d with %s" % (text, won, lost, control[0]), (won, lost) == (2, 0))
w = World(0)
won = P.searched(w)
check("a false delta and a search for nu on the hash, on 257^2 elements: the share shows after %d calls in four sessions" % w.calls_made, won)

q = 8380417
field, guess = 9 * log2(q), 9 * log2(256 * 256 * 127)
left = lambda bits: (field - bits) / 2 - 1
cols = comb(18, 2) + comb(62, 2) + 18 * 63
total = log2(2 ** left(8 * 62) + cols * 2 ** -field + 2 ** -guess)
print("log2 q^9 = %.2f; a guess of the lasting key 2^-%.2f, of a session key 2^-%.2f" % (field, guess, guess * 6 / 9))
print("control: 463 bits give 2^%.2f" % left(463))
check("the control returns the 2^-129 of step 7 on transfers", -129.1 < left(463) <= -129)
print("62 digits give 2^%.2f; columns %d q^-9 = 2^%.2f; one run 2^%.2f" % (left(496), cols, log2(cols) - field, total))
check("the terms of a run stay under 2^-145.5, also with 2^53 runs of key generation", log2(2 ** total + 2 ** (53 - guess)) < -145.5 and log2(cols) - field < -195)
for T in (2, 3, 5, 9, 17, 33):
    print("T = %d: a session costs 2^%.1f" % (T, -145.5 + log2(T * T // 4)))
res = lambda k: -(-23 * k // 8)
prover = dict(share=res(18 * 2825), trees=62 * 640, nu=res(62 * 18), show=res(9 * 82), seed=32, last=64)
verifier = dict(transfers=31 * (512 + 256) // 8 + 4112, seeds=64, delta=res(9))
print("bytes for a partner: as prover %s, as verifier %s" % (prover, verifier))
one = sum(prover.values()) + sum(verifier.values())
print("in all %d bytes: %d for corrections on the share, %d for the product trees with their transfers, %d for the rest" % (one, prover["share"], prover["trees"] + verifier["transfers"], one - prover["share"] - prover["trees"] - verifier["transfers"]))
print("sent and received alike, kB for a session: " + ", ".join("T = %d: %.0f" % (T, (T - 1) * one / 1e3) for T in (2, 3, 5, 9, 17)))
old = 31 * (512 + 256) // 8 + 4112 + 32 + res(463 * 18) + res(464 * 9) + 32 + res(9) + 64
print("product, shown values and hashes for a partner: %.1f kB here, %.1f kB in step 7 on transfers, beside its matrix" % ((one - prover["share"]) / 1e3, old / 1e3))
print("with the tags on the share: %.0f kB here, %.0f kB there; that step at 496 transfers %.1f kB" % (one / 1e3, (old + res(256 * 45)) / 1e3, (old + res(33 * 18) + res(33 * 9)) / 1e3))
print("not counted, the start of 18 session trees: %.1f kB; residues that each end expands: %.1f million; joined tags on a share: %.1f kB" % ((18 * 640 + 31 * (192 + 256) // 8 + 4112 + 32 + 18) / 1e3, 256 * (18 * 2825 + 62 * 18) / 1e6, res(6 * 2816) / 1e3))
print("at sigma = 160: %d bytes more for a partner" % (2 * 31 * 32 // 8 // 2 + 257 * 4))
for pairs, which in ((17 * 16, "ordered pairs"), (17 * 17 // 4, "pairs of an honest sender and a corrupt receiver")):
    print("calls of the link at T = 17, at 1.5 2^-sigma each, on %d %s: 2^%.2f at 128, 2^%.2f at 160" % (pairs, which, log2(1.5 * pairs) - 128, log2(1.5 * pairs) - 160))
print("a copy of a verifier: two values delta leave 2^%.1f, and three 2^%.1f" % ((2 * field - 496) / 2 - 1, (3 * field - 496) / 2 - 1))
print("copies of a prover that give the share beside its image: %d, for %d unknowns at 18 sums each; a quantum search for nu: 2^%.1f steps" % (-(-(1280 + 9) // 18), 1280 + 9, field / 2))
for a, b in ((18, 9), (16, 8)):
    print("no end at a failure, tests on sets of %d, %d and %d values: all hit in one session of 2^%.1f, and 2^%.1f keys are left" % (a, a, b, 6 * log2(256 / a * 256 / a * 127 / b), 6 * log2(a * a * b)))
print("shaped errors, one guess in each session: 2^%.1f sessions in the mean" % log2(9 * 256 * 256 * 127 / 2))
print("stored for a partner: %d bytes of MACs and as many of keys" % res(314 * 9))
sys.exit(bool(bad))
