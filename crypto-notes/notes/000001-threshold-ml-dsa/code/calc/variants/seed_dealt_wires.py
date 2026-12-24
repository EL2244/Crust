"""The engine of proofs/seed-engine-dealt.md on wires over GF(32) and GR(16, 5), with parties that take messages and make the tests of Tables B and C that concern wires.

Run:  python3 seed_dealt_wires.py

Real: dealings, rounds, echoes, lists, the check and step 8. Given: keys of pairs and groups, a carried wire, a lasting wire and tag keys. Residues, ties and set-ups are in seed_dealt_inputs.py.
The low part is a stand-in over GF(32), a drawn value plus the lasting wire times a bit for each element, with a window that three values in four meet. The lasting wire stands for the key.
The subset of an owned number is a stand-in too: its four low bits are not all one. The binary top has no dithers, and the product of leaves has one opened coin and no tie.
The top is one block with one run of openers, and all attempts of a batch read it. Carried items have no states, and only the low part is marked spent.
So two attempts that end on this block would show carries by their tops, which the text forbids. The plays on carries end one attempt, but for the one on a shared blind.
An address holds the kind of an item and its digits, with no lanes, ring or domain. One play sets a coin by hand.
Each move is played under all rules, where it must fail, and with the rules of its row dropped, where it must work. It is played at two sizes:
3 or 4 parties with f = 1 on pair keys at 35 bits, and 5 parties on pair keys or 7 on keys of three with f = 2 at 260 bits. Among three a dealer lists only parts off the domain.
Moves that read a false point from the last lists take spare parties, and their victim sits in the panel of the first level only.
Where a list fixes factors or carries, these have fewer bits than the list. On longer programs it gives sums of them.
"""
import sys
from multiprocessing import Pool

import numpy as np

from _dealt_wires_later import *
from _dealt_wires_lead import World
from _dealt_wires_plays import *
from _inputs_kit import controls

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        bad.append(name)


def honest(*a, **k):
    """A new block with two attempts and a batch that carries it. Each attempt gives the true top to all honest signers."""
    def play(n):
        w, good = World(n, *a, **k), True
        for kind in ("new", "again"):
            good &= w.batch(kind, 2 if kind == "new" else 1, [(w.rid, BLOCK)] if kind == "again" else []) == w.good
            b = w.block() if kind == "new" else b
            for t in range(w.req[1]):
                W = (w.top(t, b)[0] + (w.dithers(t) if w.pro["form"] == "ring" else 0)) % 16
                text = pick(w, t, W) if w.pro["form"] == "ring" else b"m"
                out = w.sign(t, text) if text else None
                good &= out is None or sorted(out) == w.good and all((x == W).all() for x in out.values())
                n.signed = getattr(n, "signed", 0) + (out is not None)
        return good
    return play


nobody = lambda n: three(n, ())
HONEST = [honest(3, 1, 2, d=52, tree=True), honest(4, 1, 3, (2,), d=52, form="binary"), honest(5, 2, 2, (1, 3), tree=True), honest(5, 2, 3), honest(6, 2, 2, (0,), form="binary", tree=True),
          honest(7, 2, 3, (0, 5)), honest(7, 3, 3, (1, 2, 6), form="binary")]
TABLE = [
    ("own salt", "one opening and replays of its name up to round 4 give the lasting wire", [same_name]),
    ("end of the salt", "the same", [same_name]),
    ("digit in an address", "a block carried with two digits swapped gives a false carry", [swapped]),
    ("groups of five", "weights of the field on wires stall an honest run", [stalls(nobody)]),
    ("owners skip units", "a number outside its subset passes", [outside]),
    ("own lists", "fresh notes are replaced, and last lists give a carried wire", [ahead(lambda w, l: {"note": b"x"}, True)]),
    ("slices once", "a false point after the test of form, and last lists fix right factors", [point("xyE", late=True)]),
    ("fresh notes", "round 2 is fixed ahead, and last lists give a carried wire", [ahead(lambda w, l: {} if "fresh notes" in w.net.drop else {"note": b"x"})]),
    ("notes that are not known before the slices", "the same", [ahead(lambda w, l: {"note": H("early", w.rid, l)})]),
    ("first echo", "two coins give a form in hidden values with no blind, which unused masks still cover", [two_coins]),
    ("first echo", "an honest digit moves by a polynomial that fits, and a false sum passes", [run(three, false_sum, slices=honest_digit)]),
    ("slices in the words", "the same", [run(three, false_sum, slices=honest_digit)]),
    ("seeds in the words", "two seeds, and last lists leave on points that do not fit", [two_seeds]),
    ("test of form", "last lists give a carried wire", [point()]),
    ("degree: form", "the same", [point()]),
    ("own point: form, MACs: form", "the same", [point(lists="mend")]),
    ("own point: form, M lists: form, MACs of all preparers: form", "the same", [point(lists="omit")]),
    ("masks in the test of form", "last lists fix right factors", [point("mask")]),
    ("last masks in the test of form", "the same", [point("xyE")]),
    ("blind of the test of form", "after round three at most 8 of 64 values of six carries fit the list", [in_batch("form")]),
    ("rows of kept places", "a false carry passes", [run(three, false_sum, public=flip("c0.2"))]),
    ("rows of lifted bits", "a false carry against J passes", [run(three, wrong, public=flip("C0"))]),
    ("rows of lifted squares", "a false square passes", [run(three, wrong, public=flip("sqC0", by=2))]),
    ("rows of opened witnesses", "a false trace passes", [run(lambda n: three(n, tree=True), false_traces, public=flip("ow"))]),
    ("rows of opened coins", "a false coin passes", [run(lambda n: three(n, tree=True), false_coin, public=flip("coin"))]),
    ("range of a reply", "a reply out of range at a lifted bit passes, and the points give a false top", [run(three, wrong, public=flip("C0", by=2))]),
    ("rows on traces", "rows on whole products stall an honest run", [stalls(nobody)]),
    ("own claims", "a false input passes", [lie("in", false_sum)]),
    ("rows on whole wires", "a false product of leaves passes", [lie("root", false_root, tree=True)]),
    ("last claim of the tree", "the same", [lie("leaf", false_root, tree=True)]),
    ("domain rows: masks", "a false sum passes, with nobody corrupt", [run(nobody, false_sum, slices=lambda w: shift("mask", slice(2, 6), w.E.rest[0])(w))]),
    ("domain rows: owned wires", "a false sum passes", [run(three, false_sum, slices=lambda w: shift("num1", slice(18, 30), w.E.rest[0])(w))]),
    ("domain rows: drawn wires", "a false top passes", [run(nobody, wrong, K=2, slices=lambda w: [shift(k, slice(None), w.E.rest[0])(w) for k in ("lf0", "lf1")])]),
    ("domain rows: plain wires", "a false product passes", [plain_off]),
    ("a weight for each lane", "two false lanes cancel", [run(three, false_sum, public=flip("c0.2", (0, 1)))]),
    ("weights from round r0", "masks leave the image in the kernel of the weights, and a false sum passes", [early_weights]),
    ("mask x0", "after round three at most 8 of 64 values of six carries fit the last list", [in_batch("left")]),
    ("mask y0", "the last list gives a carried wire among the right factors", [run(few, bare_y)]),
    ("no node", "with the coin set by hand, the same", [at_node]),
    ("second echo", "two coins give a carried wire among the right factors", [two_levels]),
    ("M lists: last, MACs of all preparers: last", "a false carry passes", [bend("few")]),
    ("own point: last", "the same", [bend("own")]),
    ("MACs: last", "the same", [bend("others")]),
    ("degree: last", "the same", [bend("one")]),
    ("product", "the same", [run(three, false_sum, public=flip("c0.2"))]),
    ("factors from memory", "a false top is taken as true", [told_factors]),
    ("fresh dithers", "the top shows with no dither before its test", [old_dither]),
    ("no opening at fill", "a hidden bit shows", [at_fill]),
    ("top is zero at fill", "honest attempts fail their tags", [honest_stall]),
    ("told top is zero at fill", "a top with a value at fill is taken as true in the ring form", [fill_top]),
    ("tag", "a false top is taken as true", [false_bits((0, 0, 0))]),
    ("a mask for each tag", "the same", [old_tag]),
    ("whole masks of tags", "30 of 35 bits of a tag show, or 255 of 260", [bare_tag]),
    ("each step once, mark", "openings under several challenges give the lasting wire", [twice]),
    ("each step once, ready", "a second Top joins two views, and bare points of several attempts give the lasting wire", [split_top(True)]),
    ("MACs: round one", "bare points on two views give sums on a block that stays shut", [shut_sums]),
    ("MACs: round one", "they give the lasting wire on blocks of unequal length, where the sums outnumber the places that stay shut", [split_top(False, uneven)]),
    ("T lists: round two", "dithers show on a false low part", [false_low("few")]),
    ("own point: round two", "the same", [false_low("own")]),
    ("MACs: round two", "the same", [false_low("others")]),
    ("degree: round two", "the same", [false_low("one")]),
    ("zero: round two", "the same", [false_low(None)]),
    ("each step once", "the same, after a second reply", [zero_low]),
    ("window", "dithers show outside the window", [off_window]),
    ("hash of a dither", "a cheater moves the top after the honest sum", [late_dither(bytes(48))]),
    ("one dither for each opener", "the same", [late_dither(None)]),
    ("T lists: round three, MACs of all signers: round three", "a false top is taken as true", [false_top("few")]),
    ("own point: round three", "the same", [false_top("own")]),
    ("MACs: round three", "the same", [false_top("others")]),
    ("degree: round three", "the same", [false_top("one")]),
    ("trace", "the same", [false_top(None)]),
    ("weights read the digest", "the same, on 38 places, or on 263", [false_top(None, in_kernel, ({"N": 13, "spares": 9}, {"N": 88, "spares": 40}))]),
    ("weights read the digest, domain rows: blinds", "the same, through a blind off its domain", [false_top(None, first, slices=off_kernel)]),
    ("blind of the trace test", "at most 8 of 64 values of six carries fit", [carries]),
    ("a blind for each trace test", "two lists give a form with no blind, which at most 8 of 64 values fit", [one_blind]),
    ("each step once", "the same, from two signers under two digests", [two_weights]),
]
IDLE = [
    ("Join", "Join, on split names", [run(three, lambda w: any(w.left.values()), ask=other_name)]),
    ("order", "the number of the round, on replies that come again or under a false number", [repeat(r) for r in (1, 3, 4, 12, 14)] + [repeat(4, False)]),
    ("skipped units", "the test on a cheater's skipped units", [run(three, false_sum, public=many_skips)]),
    ("MACs: form", "the MACs of the test of form alone", [point(lists="mend")]),
    ("own point: form", "the own point in the test of form alone", [point(lists="mend")]),
    ("M lists: form", "the count of lists in the test of form alone", [point(lists="omit")]),
    ("own point: form, M lists: form", "the own point and the count in the test of form, if the MACs are those of all preparers", [point(lists="omit")]),
    ("M lists: last", "the count of last lists alone", [bend("few")]),
    ("MACs of all preparers: last", "the rule that the MACs on last lists are those of all preparers alone", [bend("few")]),
    ("T lists: round three", "the count of lists in round three alone", [false_top("few")]),
    ("MACs: round one", "the MACs of round one, for any sum on the lasting wire on equal blocks, where the places that stay shut outnumber the sums", [split_top(False, whole=False)]),
    ("open places wait", "the wait of lifted squares", [early_square]),
    ("sets from round 4", "the wait of values of a set", [two_seeds]),
    ("even squares", "the test on even squares", [run(three, wrong, public=flip("sqC0", by=3))]),
    ("private replies held", "the test on private replies", [lambda n: (lambda w: w.batch(private=no_tags) == w.good and took(w, w.sign(0, top=add("top", np.eye(2, 3, dtype=np.int64), 2)), w.held(0)))(three(n, form="binary"))]),
    ("domain rows: blinds", "the rows on the blind of a trace test alone", [false_top(None, first, slices=off_kernel)]),
    ("told top is zero at fill", "the zero that a signer puts at fill in the binary form", [false_bits((0, 1, 2))]),
    ("mark", "the mark at the opening alone", [twice]),
    ("ready", "the test of ready at Top alone", [split_top(True)]),
    ("blind is erased", "the erasure of the blind alone", [second_list]),
    ("dithers of 48 bytes", "the length of a dither", [late_dither(bytes(32))]),
    ("the attempt in the expansion", "the attempt in the expansion", [old_dither]),
    ("the opener in hash and expansion", "the opener in hash and expansion", [late_dither(bytes(48))]),
]

ROWS = TABLE + IDLE


def job(at):
    """One play at one size, or an honest run. Gives the outcome with the rules that were met and the refusals."""
    row, k, size, drop = at
    n = size(k, drop)
    out = bool((HONEST if row is None else ROWS[row][2])[k](n))
    return out, n.met, n.refused, getattr(n, "signed", 0)


def fit(at): return fitting(Small(*at))


if __name__ == "__main__":
    jobs = [(i, k, size, drop) for size in (Large, Small) for i, (r, _, p) in enumerate(ROWS) for k in range(len(p)) for drop in ((), tuple(r.split(", ")))]
    jobs += [(None, k, Small, ()) for k in range(len(HONEST))]
    with Pool() as pool:
        done = dict(zip(jobs, pool.map(job, jobs, 1)))
        bare, blind = (pool.map(fit, [(k, drop) for k in range(100, 140)]) for drop in (["blind of the trace test"], []))

    def told_by(row, k, size):
        def play(n):
            out, met, refused, _ = done[row, k, size, tuple(ROWS[row][0].split(", ")) if n.drop else ()]
            n.met, n.refused = met, refused
            return out
        return play
    both = [[told_by(i, k, size) for size in (Small, Large) for k in range(len(p))] for i, (_, _, p) in enumerate(ROWS)]
    controls(check, [(r, "without %s, %s" % (r.replace(", ", " and "), t), p) for (r, t, _), p in zip(TABLE, both)],
             [(r, t, p) for (r, t, _), p in zip(IDLE, both[len(TABLE):])], [told_by(None, k, Small) for k in range(len(HONEST))])
    check("under all rules false slices move a drawn wire by a known amount inside its domain, and the batch passes with true outputs", in_domain(Small()) and in_domain(Large()))
    check("each move works at both sizes", all(out for (i, _, _, drop), (out, *_) in done.items() if drop and i < len(TABLE)))
    check("values of six carries that fit in 40 runs: with no blind one in %d runs and at most %d, and with the blind %d" % (bare.count(1), max(bare), min(blind)), 0 < min(bare) and max(bare) <= 8 and min(blind) == 64)
    print("attempts that gave the true top in honest runs: %d; rows %d, idle %d" % (sum(x[3] for x in done.values()), len(TABLE), len(IDLE)))
    sys.exit(1 if bad else 0)
