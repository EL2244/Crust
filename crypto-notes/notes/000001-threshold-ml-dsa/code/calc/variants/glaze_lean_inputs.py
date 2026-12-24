"""A toy of Glaze with a lean statement (proofs/glaze-lean.md): signers that take messages and make the tests of Tables A to C and of a stand-in with own links, and the moves of cheaters with a lying coordinator.

Run: python3 glaze_lean_inputs.py   (from code/calc/variants; needs numpy and sympy; about four minutes)

The relation, the test of shortness, the key block, the tie, links for four attempts with their MAC check, the merges of the comb of 64 points and the check by vector OLE run as written, at the sizes of _lean_relation.py.
Ideal: the engine, stores of correlations, the commitment under the hash-based argument (its combinations are hashed as written), steering, nonces and responses. A stand-in has own links under an ideal tie, one leaf and the comb.
Each play fails under all rules and works with the rule of its row dropped, or with the rules that the row names together.
The plays on the numbers of the row and on the tag need another build or a changed store, which lie outside the model.
"""
import sys

from _lean_leaks import *

bad = []


def check(name, ok):
    bad.extend([] if ok else [name])
    print("ok  " if ok else "FAIL", name, flush=True)


OFF, LONG = "a release off the test", "a release off the test, on a direction that is not short"
halves, quarters = (play(form, true, ground(n), lambda net, d=d: dict(leaves=over(net, d)), B=40, pools=2) for form, d, n in (("hash", 2, 6000), ("pairwise", 4, 20000)))
more_U, more_masks = play("pairwise", false, more("U")), play("shared", false, more("masks"))
moved, moved_share = (play("hash", true, plain_test, next_quartet, both=True, reply=functools.partial(ahead_by_one, share=x)) for x in (False, True))
TABLE = [
    ("numbers at take, numbers at list", "A and B, the numbers of the row at the taking of a key and at List together, under another build: a release on a kappa under its rest", each(rescaled, "take")),
    ("numbers at load, numbers at list", "A and B, the same at a load and at List together, under another build: the same", each(rescaled, "load")),
    ("row tag", "A, the tag covers the row, against a changed store: the same", each(rescaled, "write")),
    ("one row", "A, no check at another row: the verdict shows on 16 keys", each(late_check)),
    ("comb of row, coins named", "A and B, the comb from the row and the name on the coins together: the phase of honest scores shows under four points", each(coarse)),
    ("cut range", "A, the range of the first cut: a half, or a quarter, wraps: " + OFF, halves + quarters), ("slack range", "A, the top weight of the slack: " + OFF, play("pairwise", top, plain_test, B=100, pools=2)),
    ("digits", "A, digits on the remainder of the cut: the same", play("hash", free_cut, plain_test) + play("shared", free_cut, plain_test)),
    ("new nu", "A, a new mask of the tie for each pool: kappa shows", each(ties, "hash", "same")[:1]), ("nu apart", "A, it is no value of the engine: the same", each(ties, "hash", "engine")[:1]),
    ("new trial", "A, draws name the trial: z leans along the direction", each(leans, "hash", 0)), ("own draws", "A, draws name the verifier: exact sums of the direction show", each(sums, "pairwise")),
    ("stream names call", "A, the stream names the call: on short bytes, exact sums of one direction show", each(guessed)),
    ("twin once", "B, a twin serves once: three signs of each coin show", each(twins)), ("mask once", "B, a first mask serves once: differences of honest scores show", each(masks, "hash", "mask")),
    ("mu unread", "B, a second mask serves no opening: honest scores show", each(masks, "pairwise", "mu")), ("mu once", "B, it serves one quartet: differences of honest scores show", each(masks, "shared", "two")),
    ("all pads", "B, pads on all four places: scores of a second honest signer show", each(bare, "hash")[:1] + each(bare, "pairwise")[:1]),
    ("count of coins", "B, the count of coins by quartets, against that of the base: an honest pool stalls", each(stall, "hash", (0, 1, 2))), ("count of links", "B, the count of links: the same", each(stall, "pairwise", (0, 1, 2))),
    ("entries of provers", "B, entries for provers only: the same", each(stall, "hash", (0, 1, 2))), ("sends path", "B, an entry holds digest and path: the same", each(stall, "hash", ())),
    ("late wipe", "B, the late wipe: an honest block stalls", each(stall, "shared", (0, 1, 2))), ("wipe by state", "B, the wipe follows states and not numbers: the same", each(stall, "hash", (1, 0, 2))),
    ("wipe at end", "B, the wipe comes at the end of a step: the same", each(stall, "pairwise", (0, 1, 2))),
    ("coefficients", "B, a coefficient for each value of a link: a pool is ready on a false link", each(zero_sum, "hash") + each(zero_sum, "pairwise")),
    ("coefficients", "B, the same, on columns below 64: " + OFF, each(lucky_sum, "hash") + each(lucky_sum, "pairwise")),
    ("no late names", "B, no late name for the places of y: " + LONG, lengthy("pairwise", solved("late")) + lengthy("shared", solved("late"))),
    ("columns", "B, a column for each place: " + OFF, play("hash", true, plain_test, lambda net: dict(leaves=shifted)) + play("pairwise", true, plain_test, lambda net: dict(leaves=shifted))),
    ("key proof", "B, the proof on the key block: " + OFF + ", on a fifth for kappa", play("hash", true, plain_test, in_key)), ("names nobody", "B, its failure names nobody: an honest signer is named", each(split)[:1]),
    ("k in pool", "C, the attempt is counted in its pool: differences of honest scores show", each(reread, "hash") + each(reread, "pairwise")),
    ("label of ring", "C, under V1 to V3, the list in the label: " + OFF, [functools.partial(lists, "split", x) for x in ((), (2,))]),
    ("listed share", "C, under V1 to V3, the share from the list: the same", [functools.partial(unlisted, x) for x in ((2,), (1, 3))]),
    ("block path", "C, under V1 to V3, the path of the block: the same", [functools.partial(new_block, x) for x in ((2,), (1, 3))]),
    ("no name in ring", "C, under V1 to V3, no name: an honest signer is named", [functools.partial(lists, "name", x) for x in ((), (2,))]),
    ("rejection", "C, the coin of a trial: z leans along the direction", each(leans, "hash", 0)), ("fair sign", "C, a fair sign: the same", each(leans, "shared", 0)), ("erased", "C, dropped trials are erased: z with them leans along the direction", each(leans, "hash", 1)),
    ("one test", "C, one test on shared places: exact sums of the direction show", each(sums, "shared")),
    ("coins read z", "C, later coins hash z: " + OFF, play("hash", false, fitted) + play("pairwise", false, fitted)),
    ("d once", "C, one copy of d: " + LONG, lengthy("hash", solved("twice")) + lengthy("shared", solved("twice"))), ("z once", "C, one copy of z: the same", lengthy("hash", odd_z("twice")) + lengthy("pairwise", odd_z("twice"))),
    ("all equations", "C, all equations of the test: the same", lengthy("hash", odd_z("rows"))),
    ("count of z, all equations", "C, the count of z and all equations of the test together: the same", lengthy("hash", odd_z("none"))), ("width", "C, the width of z, under words that wrap: the same", lengthy("hash", ground(6000, True))),
    ("width, bound", "C, width and bound together: the same", lengthy("hash", odd_z("raw"))), ("G reads d", "C, G reads d: the same", lengthy("hash", solved("free")) + lengthy("pairwise", solved("free"))),
    ("G reads statement", "C, G reads the statement: the same", ahead("hash") + ahead("pairwise")), ("sign", "C, the square of the sign: the same", lengthy("pairwise", odd_z("sign"))),
    ("held", "C, no difference at the places of nu: " + OFF + ", on a fifth for kappa", play("hash", true, with_held, in_blocks)), ("kept t", "C, t from memory: the same", play("hash", true, with_t, in_blocks)),
    ("tie", "C, the equations of the tie: the same", play("hash", true, plain_test, in_blocks)),
    ("count of U, end of sums", "C, the count of coefficients and the end of the sums together: " + OFF, more_U), ("count of masks, end of sums", "C, the count of masks and the end of the sums together: the same", more_masks),
    ("place", "C, the place from the attempt: the same", play("hash", elsewhere, lambda J: plain_test(J, place=J.more[0])) + play("shared", elsewhere, lambda J: plain_test(J, place=J.more[0]))),
    ("own share", "C, the own share from memory: the same", play("hash", true, plain_test, raised, start=by, reply=closing) + play("pairwise", true, plain_test, raised, start=by, reply=closing)),
    ("quartet, own share", "C, the quartet from the attempt and the own share from memory together: the same", moved_share),
    ("proof", "C, the proof: the same", play("hash", false, plain_test)), ("equation", "C, the equation: the same", play("pairwise", false, plain_test) + play("shared", false, plain_test)),
    ("key proof", "with own links, the proof on the key block: " + OFF + ", on a fifth for kappa", play("own", true, plain_test, in_key)),
    ("new nu", "own links, a new mask of the tie: kappa shows", each(ties, "own", "same")[:1]), ("nu apart", "own links, it is no value of the engine: the same", each(ties, "own", "engine")[:1]),
    ("tables", "own links, tables from code: the best guess of r is right over three times as often", each(second, "named")), ("own cells", "own links, bits of its own for each table: the same", each(second, "own")),
    ("cells closed", "own links, no cell opens: the same", each(second, "open")),
]
IDLE = [
    ("numbers at take", "the numbers of the row at the taking of a key alone", each(rescaled, "take")), ("numbers at load", "the numbers of the row at a load alone", each(rescaled, "load")),
    ("numbers at list", "the numbers of the row at List alone", each(rescaled, "take") + each(rescaled, "load")),
    ("count of z", "the count of z alone", lengthy("hash", odd_z("none"))),
    ("count of U", "the count of coefficients alone", more_U), ("count of masks", "the count of masks alone", more_masks), ("end of sums", "the end of the sums alone", more_U + more_masks),
    ("quartet", "the quartet from the attempt alone", moved),
    ("comb of row", "the comb from the row alone", each(coarse)), ("coins named", "the name on the coins alone", each(coarse)), ("bound", "the bound on z alone", lengthy("hash", odd_z("raw"))),
    ("G reads leaf", "the leaf in the hash for G", lengthy("hash", solved("free"))), ("all keys", "one entry for each prover", play("hash", true, plain_test, in_key, start=omit)),
    ("key place", "the place of the key block", play("hash", true, plain_test, lambda net: dict(digits=spare_keys) | in_blocks(net), start=other_place)),
    ("t hashed", "t in the hash of its proof", play("hash", true, plain_test, lambda net: in_key(net) | dict(t=fit_t), start=by)),
]


def honest(form, link, cheats, N, count):
    def run(net):
        count.append(Pool(Group(net, form, cheats, link, N), 9).make().sign())
        return not net.refused and not net.off() and not net.low()
    return run


if __name__ == "__main__":
    signed = []
    runs = [honest(form, link, cheats, N, signed) for form in ("hash", "pairwise", "shared", "own") for link in ((4, 1) if form != "own" else (1,)) for cheats, N in (((), 3), ((2,), 3), ((1, 2), 3), ((1, 3), 3 if form == "own" else 4))]
    controls(check, TABLE, IDLE, runs, World)
    check("%d honest pools released %d times" % (len(signed), sum(signed)), min(signed) > 0)
    print("%d rows with %d plays, %d rows without a play, %d failed" % (len(TABLE), sum(len(x[2]) for x in TABLE), len(IDLE), len(bad)))
    sys.exit(1 if bad else 0)
