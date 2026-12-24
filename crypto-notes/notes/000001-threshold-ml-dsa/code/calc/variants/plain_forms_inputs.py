"""Three forms on cores with the hash left alone (proofs/nunatak-plain-cores.md) as messages between parties, with the tests of Tables E and F: short masks at the signers, wide masks, and short masks at helpers.

Run:  python3 plain_forms_inputs.py   (about five minutes, 2 GB of memory)

It plays the moves of Table 2 in section 5, then moves against masks at helpers and against wide masks. Each must fail under all rules and work with the rules of its row dropped. Last come the drops for which no play was found.
All runs have the sizes of ML-DSA-65. Names, sources from seeds, inputs of masks, squares and cubes, twins with their test and covers, the difference and all steps after the message are messages.
Key generation, set-ups, Join, adders with the digits that they open, the check of a batch and the check by tags are ideal. Items come from leaders only. Twins are dealt, one dealing from each preparer, and all else comes from seeds.
A weight in F is 11 residues, and eight weights in GF(32) stand for one weight on bits. A value of a list of points is read from its first points, in the order of the parties.
Honest runs sign for OpenSSL, and each release is compared with the loop of FIPS 204 on the same nonce. A foreign release is a true response that this loop does not give. No play goes on from such a release, or from a bound, to the key.
Plays run among three parties with one cheater, but among five for twins and for too many holders of masks, among four for a helper with dithers, and among seven with three cheaters for the run in a pad.
Plays on tests of a profile or of its rule for roles take a profile that fails the test. The rows below show which.
"""
import os
import sys

os.environ.setdefault("OMP_NUM_THREADS", "1")
from _plain_forms_short import *

fails = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    fails.extend([] if holds else [name])


two = lambda play: [play, play]
SHORT = dict(kind="short", masks="signers")
FORMS = (SHORT, dict(kind="short", bad=(1,)), dict(kind="band", bad=(1,)))      # masks at the signers, masks at a helper and a signer, wide masks
flip = lambda tops: {k: v ^ (16 if k == "eta" else 32) for k, v in tops.items()}
ROWS = (
    ("nine", "E1, 9 divides the widths: s2", two(same_masks(W=1, W2=1))),
    ("primes", "E1, no prime above 3, if a build rounds up to bits: a foreign release", [lies(300, W2=90, I2=5, **SHORT)]),
    ("piece name", "E3, the stream for v names batch and attempt: s2", two(same_masks(W=9, W2=9))),
    ("weights", "E3, the weights of a piece: a foreign release", [lies(400, W2=135, I2=1, before=ones, **SHORT)]),
    ("square row", "E5, a square is a row: the same", two(lies(W2=9, I2=2, before=replies("squares", 2, lambda v: 25 * v), **SHORT))),
    ("kept row", "E5, a kept square is a row: the same", two(lies(90, 1, before=replies("squares", 3, first_place(lambda v: v + 1)), **SHORT))),
    ("cube row", "E5, a cube is a row: the same", two(lies(before=replies("cubes", 3, lambda v: 8 * v), **SHORT))),
    ("spare", "E6, a zero takes a spare, if a build inverts 0 to 0, on a planted zero: the same", two(lies(60, W2=9, I2=2, opts=true_zero, **SHORT))),
    ("trit plus one", "E7, a trit plus 1: the same", [lies(400, W=9, I=1, W2=1, I2=243, **SHORT)]),
    ("own index", "E9, J and the remainder are formed: the same", [lies(more=lambda x: dict(J={a: v["J"] + 200 for a, v in x.items()}, rest={a: v["rest"] for a, v in x.items()}), **k) for k in FORMS]),
    ("tie", "E10, the tie: the same", [lies(before=at_stage("difference", lambda x, g: {a: (v + 300) % Q for a, v in x.items()}), **k) for k in FORMS]),
    ("tie", "the tie, under another fixed hash: a forgery", two(forged("term"))),
    ("same bits", "E10, ties read the bits of the adders: a foreign release", [lies(opts=second_copy, **k) for k in FORMS]),
    ("anchor size", "E12, anchors of kappa holders, among five: joint bits show", two(joint_bits("one", anchors=[(1,), (2,)]))),
    ("cover keys", "E12, the keys of the family at the join: the same", two(joint_bits("one", anchored=False))),
    ("one radix", "E13, one radix in a twin: all residues of the twin show", two(mixed)),
    ("blind", "E15, the blind: sums on joint residues show", two(blind_sums(range(DEG)))),
    ("whole blind", "E15, a blind on the whole field: the same", two(blind_sums(range(1, DEG)))),
    ("blind dealers", "E15, f + 1 dealers of the blind: the same", two(blind_sums(range(DEG), blind=1))),
    ("late weights, rows on single points", "E15 and E19, weights after the slices, and rows on single points: a foreign release", two(uneven("late"))),
    ("agree, rows on single points", "E16 and E19, the forms agree, and rows on single points: the same", two(uneven("plain"))),
    ("packed degree", "E16, the degree of the packed list: the residues of a twin show", two(off_packed)),
    ("late weights", "E15, weights after the slices: one residue of a twin shows", two(known_offset("late"))),
    ("agree", "E16, the forms agree: the same", two(known_offset("plain"))),
    ("single degree", "E16, the degree of the single lists: the same", two(known_offset("list"))),
    ("cover", "E17, the cover: joint bits show", two(joint_bits("one"))),
    ("cover position", "E17, a position for each cover: the same", two(joint_bits("pair"))),
    ("cover digest", "E17, the digest in a cover: the same", two(joint_bits("batches"))),
    ("ball", "F1, the further test, at 61 bytes: a release that a loop with this bound does not give", [lies(80, ball=61, **k) for k in (SHORT, {})]),
    ("holders", "no fewer than f + 1 hold masks, if the signers also send the difference: a refused low part shows", two(low_part("few"))),
    ("holders", "no more than f + 1 hold masks, among five: a foreign release", [lies(800, kind="short", masks="helpers", N=5, bad=(1,), W2=135, I2=1, before=ones)]),
    ("kept holders", "the set of holders stays with the nonce, if a new holder draws its own u: a foreign release, long on most places", two(moved)),
    ("helper erases", "a helper has no later step, if it then hands out m' and u' on request: a refused low part shows", two(low_part("asked"))),
    ("bits with the release", "bits open with the release: a bound on c s1", [early_bits]),
    ("signers", "T = 2f + 1: a foreign release", two(lies(T=2, size=1, on=two_points))),
    ("centre", "c0 = 0: the same", two(lies(c0=1000))),
    ("line", "the line of ones: the same", [lies(600, bm=8, bm2=8, line=(2, 1))]),
    ("chain", "a chain of additions alone: the same", two(lies(300, bm=8, bm2=8, less=1))),
    ("open digits", "five and six digits open: a refused response shows", two(all_masks("digits"))),
    ("counts, cap bound", "the counts and the bound on the cap: over 150 masks open", two(many(K0=3000))),
    ("counts, cap", "the counts and the cap: the same", two(many())),
    ("parts", "parts hold each place once: sums on the key", two(lambda n: split(n, parts=[[(0, 426), (426, NZ), (426, NZ)], cut(NW, 3)]))),
    ("one run", "one run for a part: the same", two(lambda n: split(n, rule="shared part", parts=[[(0, 426), (426, NZ), (NZ, NZ)], [(0, 512), (512, NW), (NW, NW)]]))),
    ("dither set", "no more than f + 1 hold dithers, at b' = b2 = 20, on a picked attempt and message: a foreign release", two(more_dithers)),
    ("no item", "the request names no item, where a second attempt names the nonce of the first and opens alone: a foreign release, long on most places", two(named_nonce)),
    ("no item, spent mark", "the request names no item, and the mark on items: s2", two(two_challenges("named"))),
    ("position attempt", "positions name the attempt: s1", two(two_challenges("attempts"))),
    ("position item", "positions name the item: values of c s1", two(same_stream)),
    ("mask tie", "the tie of a wide mask: a foreign release", two(lies(bad=(1,), opts=shifted))),
    ("top row", "an open digit is a row: the same", two(lies(before=at_stage("opened", lambda x, g: {k: v if k[2] == "xi" else flip({k[2]: v})[k[2]] for k, v in x.items()})))),
    ("approved", "an approval: a forgery", two(forged("unapproved"))),
    ("runs from memory", "runs from memory: sums on the key", two(lambda n: split(n, runs=lambda j: [(j, 3)] * 3))),
    ("tops from memory", "intervals from memory: a foreign release", two(lies(tops=lambda at: flip(at["tops"])))),
    ("top from all", "weight and pad over all signers: a part of the top shows before all approve", two(early_top)),
    ("top pad", "the pad of the top alone: the same", two(stripped_top)),
    ("one challenge, spent mark", "the reply to step 1 comes once, and the mark on items: s1", two(two_challenges("again"))),
    ("one term", "value and mask in one term: a refused response shows", two(all_masks("apart"))),
    ("pad run", "pads name the run, among seven: sums on the key", two(lambda n: split(n, "run", f=3, bad=(1, 2, 4)))),
    ("pad digest, pad attempt", "pads name the digest, and the attempt: the same", two(old_pad)),
    ("pad vector", "pads name the vector: the same", two(lambda n: split(n, "vector"))),
    ("pad place", "pads name the place: the same", two(lambda n: split(n, "place"))),
    ("macs first", "MACs before points, beside an empty part: the same", two(bare_point)),
    ("check top", "the wire of the top, under another fixed hash: a forgery", two(forged("top"))),
    ("check response", "the second wire holds the response: a bound on c s1", [lies(600, on=empty(0), judge=Group.beyond)]),
    ("check low part", "the second wire holds the low part: a foreign release", two(lies(on=empty(1)))),
    ("true first", "the band waits for true: the same", two(lies(on=empty(0, 1), skip=("points",)))),
    ("lower end", "the lower end of a window is not reduced: the same", two(lies())),
    ("cut of masks", "windows hold the cut of the masks: the same", two(lies(80, bm=8, bm2=8))),
    ("band of the response", "the band on the response: a bound on c s1", [lies(600, judge=Group.beyond)]),
    ("band of the low part", "the band on the low part: a foreign release", two(lies())),
    ("band of hints", "the band at the start of a hint, with 40 for 55: the same", [lies(400, omega=40)]),
    ("lists first", "the release waits for the lists: the same", two(lies(skip=("band",)))),
    ("all lists", "T lists: the same", two(false_lists("few"))),
    ("own point", "the own list: the same", two(false_lists("own"))),
    ("list macs", "MACs on the lists: the same", two(false_lists("macs"))),
    ("mac ends", "MACs name both ends: the same", two(false_lists("ends"))),
    ("mac digest", "MACs name the digest: the same", two(false_lists("digest"))),
    ("degree", "lists of degree f: the same", two(false_lists("degree"))),
    ("range of the response", "the range of the response: a bound on c s1", [lies(600, judge=Group.beyond)]),
    ("range of the low part", "the range of the low part: a foreign release", two(lies())),
    ("margin of the response", "the margin of 8 beta: a bound on c s1", [lies(600, judge=Group.beyond)]),
    ("margin of the low part", "the margin of 16 beta: a foreign release", two(lies())),
    ("hints", "the count of hints, with 40 for 55: the same", two(lies(80, omega=40))),
    ("hints off the band", "hints on all places, with 40 for 55: the same", two(lies(80, omega=40))),
    ("mac order, rising", "the order in the string, and rising attempts: the same", two(false_lists("order"))),
)
IDLE = (
    ("window", "the values that (T1), (T2) and (T4) leave", [lies(8, W=9 << 16, I=1, **SHORT), lies(8, W2=9 << 16, I2=1, **SHORT)]),
    ("root", "the test for a root", [lies(16, W2=9, I2=2, before=replies("squares", 2, first_place(lambda v: 10 * v)), **SHORT)]),
    ("rows on single points", "rows on single points alone", [uneven("late"), uneven("plain")]),
    ("counts", "the counts alone", [many()]), ("cap bound", "the bound on the cap alone", [many(bm=7, bm2=8, K0=3000), lies(K0=3000)]), ("cap", "the cap alone", [many(bm=7, bm2=8), lies()]),
    ("runs", "the size of runs", [lambda n: split(n, rule="short runs"), lies(12, rule="short runs")]),
    ("dither set", "the lower bound and the place of the set that holds dithers", [lies(12, rule="few dithers"), lies(12, N=4, rule="helper dithers")]),
    ("one challenge", "one reply to step 1 alone", [two_challenges("again")]),
    ("spent mark", "the mark on items alone", [two_challenges("named"), two_challenges("again")]),
    ("pad digest", "the digest in a pad alone", [old_pad, lambda n: split(n, "digest")]), ("pad attempt", "the attempt in a pad alone", [old_pad]),
    ("mac order", "the order in the string alone", [false_lists("order")]), ("rising", "rising attempts alone", [false_lists("order")]),
)
HONEST = [signs(12, "band"), signs(8, "band", f=2), signs(6, "band", N=4), signs(3, "band", f=3), signs(10, "short"), signs(8, "short", f=2, stages=3), signs(6, "short", I=1, N=4),
          signs(6, "short", masks="signers"), signs(8, "short", **TWINS), signs(4, "short", **(TWINS | dict(f=2, N=7, blind=3, anchors=[(1, 2), (3, 4), (5, 6)])))]
if __name__ == "__main__":
    controls(check, ROWS, IDLE, HONEST, World)
    print("signatures that OpenSSL accepts, by form, signers and preparers:", {k: SIGNED.count(k) for k in sorted(set(SIGNED))})
    sys.exit(1 if fails else 0)
