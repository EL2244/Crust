"""A toy of the batch proof of the pooled pick (specs/glaze-pooled-proof.md): honest runs, the extractor, the simulator, and plays with rules dropped.
Run: python3 pooled_batch_toy.py   (about five minutes). Sizes: a prime of 31 bits with a field of degree 4, a ring of degree 8, long columns of 256 rows, short columns of 128 with 16 random entries,
2,048 points, 11 positions after 8 bits of work, and two levels. At these sizes positions inside a set under the agreement come with chance 2^-24.5 per call, and positions inside one half of a tree take 2^19 calls.
Real: steps List to Check as messages, all clauses (R1) to (R8), steps 1 to 8 of the argument on bytes, and trees and challenges on SHAKE256 with a log of calls.
Ideal: the engine and the check on MACs, so the toy signs nothing. The hedge holds no own key. The extractor runs Sudan's decoder on one random sum of the columns, at an agreement of 724 points.
Rows A1 to A21 are plays on soundness and B22 to B32 plays on what a proof shows. P22 to P35 are tests of Table 2 of the specification, with their numbers in Table A of proofs/glaze-pooled-pick.md."""
from _pooled_batch_hiding import *

checks = []


def check(name, ok):
    checks.append(ok)
    print("ok  " if ok else "FAIL", name, flush=True)


print("1. The extractor reads the log when a list is accepted: named the columns, size of the list, the proof passed (None if no proof is made)")
for text, case, want in (
    ("a clean first tree", spoilt(0, passes=True), (True, 1, True)),
    ("900 false leaves in the first tree", spoilt(0, errors=900, passes=True), (True, 1, True)),
    ("900 missing leaves in the second tree, which add the zero word", spoilt(1, missing=900, passes=True), (True, 2, True)),
    ("1,300 false leaves, past half the distance", spoilt(0, errors=1300), (True, 1, None)),
    ("three code words in the first tree", spoilt(0, words=3), (True, 3, None)),
    ("three code words in the second tree", spoilt(1, words=3), (True, 3, None)),
    ("control, 1,340 false leaves, under the agreement", spoilt(0, errors=1340), (False, 0, None)),
    ("control, a false value outside", spoilt(0, value=1, passes=True), (False, 1, False)),
):
    got = case(Net(len(checks)))
    check("%s: %s" % (text, got), got == want)

print("2. Coins for a second witness on another key give the same proof, byte for byte. The solver is given h, and leaves that do not open keep their digests")
check("under all rules, for both witnesses: 3 of 3", all(fits(Net(i)) == (True, True, set()) for i in range(3)))
for rule in ("random blocks", "random entries past the positions"):
    check("control, without %s such coins are found for the true witness alone" % rule, fits(Net(0, [rule])) == (True, False, set()))
check("without link masks a second witness with drawn values misses the four sums, and no coins fit it", fits(Net(0, ["link masks"])) == (True, False, {"R8"}))
check("without link masks a second witness whose dithers are fitted to the four sums is good, and coins fit it", fits(Net(0, ["link masks"]), nonces=20, fitted=True) == (True, True, set()))
for rule in ("M", "one pad a message", "a_i", "free values", "M'"):
    check("the solver is no test of %s: with this rule dropped it fits neither witness" % rule, fits(Net(0, [rule]))[:2] == (False, False))

print("3. Plays")
check("a proof on foreign trees at an honest place passes under all rules, and the four sums end the pool: 2 of 2", all(foreign(x)(Net(i)) for i, x in enumerate((False, True))))
false = "a false latent passes"
table = [
    ("shape formed", "A1 no position is asked, or a larger mean is taken", [given("shape"), larger_mean]),
    ("tags", "A1 a limb is found among the latents", [among_latents]),
    ("party in context, party in statement, party in shifts", "A2 B28 a simulated proof passes at the cheater's place, and the four sums end the pool", [copied]),
    ("pool in context, pool in statement, view in statement, shifts formed, weights formed", "A2 A3 B28 with view, shifts and weights: a proof of another pool passes, and the four sums end the pool", [moved]),
    ("kept digests", "A3 indices are chosen after the toss", [late_first(True)]),
    ("shifts formed", "A3 the request names the shells", [given("shifts")]),
    ("weights formed", "A3 zero weights pass a false input", [given("weights")]),
    ("sums in statement", "A4 moved sums close the gap of a false latent: the proof passes, and the four sums end the pool", [site("sums in statement", passed="four sums")]),
    ("sums in statement, R8", "A4 a second statement on honest digests passes a false input", [restated(2)]),
    ("sums below p", "A4 a second string for a sum passes", [big_sum]),
    ("no byte short or left", "A5 a second string passes, with one byte left over", [longer]),
    ("values below p", "A5 a proof passes on a tree that names nothing", [raw_leaves]),
    ("roots bind, view in statement, sums in statement", "A6 counts are fitted to alpha and beta", [early_alpha]),
] + [(x, "A6 %s: %s" % (x, y), [site(x, c)]) for x, c, y in (
    ("layer rounds bind", wide, "a limb passes its range"), ("layer values bind", wide, "a limb passes its range"), ("root rounds bind", far, false), ("weights bind", far, false),
    ("row rounds bind", far, false), ("gamma binds", far, false), ("sigma binds", far, false), ("e binds", far, false), ("level rounds bind", far, false))] + [
    ("listed 1", "A7 indices are chosen after the toss", [late_first()]),
    ("listed 2", "A7 dithers are fitted to the weights, and a false input passes", [late_second]),
    ("v_1", "A7 the maker takes the other code word after the toss", [pick(0)]),
    ("v_2", "A7 the other code word passes with its inputs, or after the weights, where the four sums end the pool", [pick(1), pick(1, late=True)]),
    ("point outside reads the root", "A8 two code words meet one value, and the three moves above pass", [pick(0, True), pick(1, True), pick(1, True, late=True)]),
    ("X tied", "A10 X: " + false, [site("X tied")]),
    ("Y tied", "A10 Y: " + false, [site("Y tied")]),
    ("root numerator", "A11 root of the fractions: a limb passes its range", [site("root numerator", wide)]),
    ("layer condition", "A11 layers: a limb passes its range", [site("layer condition", wide)]),
    ("roots condition", "A11 step 3: " + false, [site("roots condition")]),
    ("last condition", "A11 step 4: " + false, [site("last condition")]),
    ("R1", "R1 b is 2 or 3, on a filler", [sign_two]),
    ("R2", "R2 all values are zero", [small]),
    ("lookup shell", "R3 shell: a size that is not that of the index, on a filler", [play(two=shell_off)]),
] + [("lookup d%d" % k, "R3 d%d: a size two cells off its shell" % k, [cell(LO + k)]) for k in (1, 2, 3, 4)] + [
    ("lookup u", "R3 u: a dither past its room", [big_latent]),
    ("lookup r1", "R3 r1: a limb past its range", [play(two=wide)]),
    ("lookup r2", "R3 r2: a latent two steps off", [play(two=high_limb)]),
    ("lookup s", "R3 s: a limb of a low input past its range", [play(one=low_input)]),
    ("R4", "R4 " + false, [play(two=far)]),
    ("R5", "R5 a false error of the square", [play(one=side(1, 0, 1))]),
    ("R6", "R6 a spectrum past its cap", [spread_key]),
    ("R7", "R7 a false slack at a root", [play(one=side(4, 0, 1))]),
    ("R8", "R8 a false input", [false_input()]),
    ("value of h", "A12 " + false, [site("value of h")]),
    ("o tied", "A13 o_i: with a false triple the cheater takes each sign", [false_triple("o tied")]),
    ("sacrifice", "A13 all triples: the cheater takes each sign", [false_triple(None)]),
    ("product of w", "A14 product: " + false, [site("product of w")]),
    ("w at the positions", "A14 positions: " + false, [site("w at the positions")]),
    ("first values", "A16 first level: " + false, [site("first values")]),
    ("second values", "A16 second level: " + false, [site("second values")]),
    ("last claim", "A18 claim: " + false, [site("last claim")]),
    ("last values", "A18 values: " + false, [site("last values")]),
    ("work", "A19 a proof passes on a tree under the agreement", [thin, thin]),
    ("first positions bind", "A20 h or w is fitted to the first positions", [site("first positions bind"), site("w after positions")]),
    ("second positions bind", "A20 second positions: " + false, [site("second positions bind")]),
    ("last positions bind", "A20 last positions: " + false, [site("last positions bind")]),
    ("paths", "A21 leaves are fitted to h in each tree, or to a second statement on honest roots", [site(x + " paths") for x in ("first", "second", "last")] + [forged]),
    ("fresh seeds", "B22 the indices show, since the hedge holds no own key", [tells(known_coins)]),
    ("random blocks", "B23 none: leaves show values of the side column, which tell the witness", [tells(leaf_values)]),
    ("random entries past the positions", "B23 as many as positions: v_1 or the next leaf tells the witness", [tells(value_outside), tells(next_leaf)]),
    ("link masks", "B24 four sums of the inputs show", [tells(bare_sums)]),
    ("M", "B25 M: leaves of a level show sums of the columns, which tell the witness", [tells(bare_h)]),
    ("M'", "B25 M': w shows the pads, and so kappa at a point", [tells(bare_pads)]),
    ("a_i", "B25 a_i: o_i shows kappa at a point", [tells(bare_x)]),
    ("one pad a message", "B25 one pad for all: kappa at a point less the slack of (R6) shows", [tells(same_pad)]),
    ("one proof a commitment", "B27 two proofs show kappa at two points, and all pads", [tells(twice), all_pads]),
    ("own test", "B27 after a fault the error shows a latent value", [faulty(lambda two: None)]),
    ("uniform indices", "B29 with all indices at zero the shifts show the signs", [tells(bare_signs)]),
    ("least counter", "B32 a search that starts at four bits of an index, in steps of 16, shows them", [tells(bare_counters)]),
    ("order", "P22 a second list steers the toss", [relisted]),
    ("own entry, own secret", "P26 P27 the coordinator gives all secrets and steers the toss", [own(1)]),
    ("secrets open", "P27 a late secret steers the toss", [steered]),
    ("own sums", "P33 moved sums pass a false input", [restated(1)]),
    ("each proof", "P34 a false input passes", [false_input()]),
    ("four sums", "P35 a false input passes", [false_input(true=True)]),
]
idle = [
    ("party in context", "A2 the party in contexts alone", [copied]),
    ("pool in context, pool in statement", "A2 B28 the pool in contexts and statement alone", [moved]),
    ("view in statement", "A3 the view in the statement alone", [early_alpha]),
    ("roots bind", "A6 the roots before alpha alone", [early_alpha]),
    ("length cap", "A5 the cap on the length, against bytes left over", [lambda net: Cheat(net).run(sent=lambda proof: proof + bytes(1 << 16))]),
    ("eta binds", "A6 the value of h before eta, against a false triple that is not fitted to eta", [false_triple("eta binds")]),
    ("xi binds", "A6 the leaves before xi, against a false latent that is not fitted to xi", [site("xi binds")]),
    ("value of a level at z", "A16 h(z)", [site("first values"), site("second values")]),
    ("free values", "B25 the free values, where no move is tried", []),
    ("range verdict", "B26 the verdict on ranges", [faulty(wide)]),
    ("own entry", "P26 the own entry alone", [own(1), own(2)]),
    ("own secret", "P27 the own secret alone", [own(1)]),
    ("own digest", "P30 the own second digest", [own(3)]),
]
honest = [beside(False), beside(True), beside(True), pick(0, take=0), pick(1, take=0),
          lambda net: not Cheat(net, honest=2, simulated=True).run(two=far, site="last claim"), lambda net: not Cheat(net, simulated=True).run(two=wide, site="value of h")]
kit.controls(check, table, idle, honest, Net)
print("%d of %d checks hold" % (sum(checks), len(checks)))
