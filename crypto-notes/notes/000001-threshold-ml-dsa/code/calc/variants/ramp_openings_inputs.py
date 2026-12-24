"""Rime on a ramp with other forms of rounds 5 to 7: parties take messages and make the tests of Tables A and B of proofs/rime-wider-quantum.md.

Run: python3 ramp_openings_inputs.py   (one to two minutes)
The toy has the ring of ML-DSA-65, the Galois ring of degree 5 over Z_1024, values packed at their true lengths and SHAKE256 for each label, on rows of its own.
A piece of a ramp is uniform in 768 steps of the grid, so its fraction fixes it. Pieces and the masks of pairs come from a generator that a hash seeds.
Identity keys, ML-KEM and signing are ideal, and there is no key check. Each play must fail under all rules and work with the rules of its row dropped.
The plays that read the key off values need few hidden pieces, or narrow ones. The last lines try these readings on the rows of specs/rime-wider.md that have all holder sets.
"""
import sys

from _inputs_kit import controls
from _ramp_openings_plays import *

bad = []


def check(text, ok):
    print("ok  " if ok else "FAIL", text, flush=True)
    bad.extend([] if ok else [text])


def on(play, *how): return lambda net: play(net, *how)


KEY, PLANT, DEAD, VETO, NAME = "the key and a forgery", "a planted key is certified and signs", "a key is certified that honest parties cannot sign under", "a veto", "an honest party is named"
SHORT = "a key with t as short as t0 is certified, and anyone signs"
both = lambda judge: [on(veto, "pads", judge), on(veto, "bare", judge)]
table = [
    ("form from the caller", "the request names the form: all parties hold a key with " + VETO, both("parties")),
    ("form from the caller, form in did", "the same, and did names no form: CheckRecord passes a key with " + VETO, both("relying")),
    ("form from the caller, form at CheckRecord", "the same, and the certificate names the form: CheckRecord passes a key with " + VETO, both("told")),
    ("room", "no test of N - f >= T, at 5 of 6 with two cheaters: " + PLANT, [no_room]),
    ("own points", "the request names the points: " + DEAD, [scaled_points]),
    ("masks on a ramp", "no masks, at 3 of 4: " + KEY, [on(read_values, 0)]),
    ("masks on a ramp", "the same at 5 of 7 with two cheaters", [read_halves]),
    ("places after the pieces", "masks take the places of pieces, at 3 of 4: " + KEY, [on(shared_places, SMALL, (3,))]),
    ("places after the pieces", "the same at 5 of 7 with two cheaters", [on(shared_places, WIDER, (2, 3))]),
    ("digests of mask seeds", "(V3) leaves out the seeds of masks: " + DEAD, [unequal_masks]),
    ("two bytes for a value", "one byte for each value of a mask of fractions, at 3 of 4: " + KEY, [narrow_masks]),
    ("masks in the whole ring", "masks of fractions in Z_1024, at 3 of 4: " + KEY, [on(read_values, 1)]),
    ("salt in a mask", "no salt in a mask, beside sources that repeat, at 3 of 4: " + KEY, [repeated_bytes]),
    ("one build", "an honest party reads the values of a mask coordinate by coordinate: " + DEAD, [other_build]),
    ("signatures on values", "no signatures on values: " + NAME, [on(changed, "party")]),
    ("signatures on values, own value", "the same, and no test of the own value: " + PLANT, [on(relayed, "one")]),
    ("signatures on values, values in the record", "the same, and no values in the record: " + PLANT, [on(relayed, "each")]),
    ("degree of images", "no test of degree on images: " + PLANT, [on(false_part, "images")]),
    ("degree of fractions", "no test of degree on fractions: " + SHORT, [on(false_part, "fractions")]),
    ("all five coordinates", "the test reads one coordinate of five: " + SHORT, [on(false_part, "coordinates")]),
    ("degree below T", "degree T passes: " + PLANT, [one_degree_more]),
    ("seeds of masks stay secret", "seeds of masks show after round 8, at 3 of 4: " + KEY, [on(from_the_log, "masks")]),
    ("seeds of masks stay secret", "the same at 5 of 7 with two cheaters", [read_halves]),
    ("val of a piece stays secret", "fractions of pieces show after round 8, at 3 of 4: " + KEY, [on(from_the_log, "val")]),
    ("reports of all", "the key is published with no reports: it signs only with the cheater", [withheld]),
    ("bound of the row", "decoding at 5 of 7 at radius 1: " + NAME, [on(two_fit, WIDER, 6)]),
    ("degree in decoding", "decoding at 3 of 7 takes degree T: " + NAME, [on(two_fit, FEW, 5)]),
    ("signatures at the judge", "the judge tests no signature: " + NAME, [on(changed, "judge")]),
    ("one view", "the judge takes a view for each entry: " + NAME, [on(changed, "views")]),
    ("keys of the judge", "the judge takes keys from the claim: " + NAME, [on(changed, "ids")]),
    ("points at the judge", "the judge takes points from the claim: " + NAME, [on(changed, "points")]),
    ("digest at each place", "bare, no test of digests: " + PLANT, [on(late_opening, "all")]),
    ("kept entries of round 5", "bare, the request names the digests: " + PLANT, [on(late_opening, "list")]),
    ("image in the digest", "bare, no image in the digest: " + PLANT, [on(late_opening, "image")]),
    ("fraction in the digest", "bare, no fraction in the digest: " + SHORT, [late_fraction]),
    ("a false opening ends the run", "bare, a run outlasts (V5): a key is certified though the first request that was taken failed", [second_try]),
    ("time-out", "bare, no time-out: a key is certified after a long window", [on(long_window, "silent")]),
    ("clock from the opening", "bare, the clock starts at the first request: the same", [on(long_window, "silent")]),
    ("own clock", "bare, requests tell the time: the same", [on(long_window, "told")]),
    ("a refusal leaves the clock", "bare, a refusal starts the clock again: the same", [on(long_window, "refused")]),
    ("a reading for each run", "bare, the opening of a second run starts the clock again: the same", [on(long_window, "runs")]),
    ("a reading after the last byte", "bare, the clock is read at the first byte: the same", [on(long_window, "parts")]),
    ("a taken request stops the clock", "bare, the clock runs through Load: an honest run stalls", [stalls]),
]
idle = [
    ("form from the caller", "the form from the caller, alone, judged at CheckRecord", both("relying") + both("told")),
    ("form in did", "the form in did, alone", both("relying")),
    ("form at CheckRecord", "the own form at CheckRecord, alone", both("told")),
    ("signatures on values", "signatures on values, alone, for a planted key", [on(relayed, "one"), on(relayed, "each")]),
    ("own value", "the test of the own value, alone", [on(relayed, "one")]),
    ("values in the record", "the values in the record, alone", [on(relayed, "each")]),
    ("range of values", "the range of values", [on(other_form, "points")]),
    ("false values end the run", "the end of a run at false values", [on(false_part, "images", True)]),
    ("place in the digest", "the place in a bare digest", [copies]),
    ("range of openings", "the range of openings", [on(other_form, "bare")]),
]
runs = [honest(r, "points") for r in (SMALL, WIDER, ROOMY, FEW)] + [honest(r, f) for f in ("pads", "bare") for r in (SMALL, WIDER, MOST)]
controls(check, table, idle, runs + [names(ROOMY, (0,), [0]), names(FEW, (0, 1), [0, 1]), names(WIDER, (0, 1), [])], Clocked)
met = [other_form(n := Clocked(0), f) or {r for _, _, r in n.refused} for f in ("points", "bare")]
check("the tests of range refused in these plays", "range of values" in met[0] and "range of openings" in met[1])
for row, cheats, hidden in ((SMALL, (0,), 3), (WIDER, (0, 1), 10), (Row(True, 7, 10, 3), (0, 1, 2), 35)):
    got = [sums(Clocked(1), row, cheats, c) for c in (5, 1, 0)]
    check("sums on the %d hidden pieces that the fractions fix at %d of %d: exactly %d, and at least %d with masks in Z_1024, %d with no masks" % (hidden, row.T, row.N, *[g[0] for g in got]), got[0] == (1, True) and 1 < got[1][0] <= got[2][0] <= 1 + 5 * (row.T - 1 - row.f))
PRINTED = ((7, 10, 3, (8738330, 347056)), (9, 13, 4, (3324659, 132044)), (13, 19, 6, (359523, 14279)), (17, 25, 8, (29849, 1186)))
missed = lambda T, N, f: comb(N - f, N - T + 1)
print("with no masks the fractions fix at most 1 + 5 (T - 1 - f) sums:", ", ".join("%d on %d hidden pieces at %d of %d" % (1 + 5 * (T - 1 - f), missed(T, N, f), T, N) for T, N, f, _ in PRINTED))
print("pieces that the best f cheaters still miss if masks take the places of pieces:", ", ".join("%d of %d at %d of %d" % (still_hidden(*x), missed(*x), *x[:2]) for x in [(3, 4, 1), (5, 7, 2)] + [p[:3] for p in PRINTED[:3]]))
print("val of pieces shows, at the widths of the specification, on three keys (values of s2 that this reading misses, of 1536; a forgery verifies):")
for (T, N, f, var), logged in zip(PRINTED, ("val", "val", "val", "fractions")):
    got = [[true_widths(np.random.default_rng(k), T, N, f, var, x) for k in range(3)] for x in (logged, "")]
    check("%d of %d, from %s: %s, and under the rule %s" % (T, N, logged, *got), (T < 13 or all(x[1] for x in got[0])) and not any(x[1] for x in got[1]))
print("rows with a play: %d; idle rows: %d; keys of honest runs, each with two signatures: %d; bytes of a value on the ramp: %d" % (len(table), len(idle), len(runs), SMALL.size(5)))
sys.exit(bool(bad))
