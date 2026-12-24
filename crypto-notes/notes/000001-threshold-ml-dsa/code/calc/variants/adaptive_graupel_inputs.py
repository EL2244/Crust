"""Graupel under falls, with parties that take messages: one play for each row of Tables A and B in proofs/adaptive-graupel.md that a toy can drop.
Rows A14 to A16 and B9 are rules of ideas/test-hidden/graupel-cheaters.md, and B4 and B5 of ideas/test-hidden/graupel-seed.md.

Run:  python3 adaptive_graupel_inputs.py   (about two minutes)

Signing runs on the parties of graupel_variants_toy.py, where values are linear forms over a field of 15 bits and encryption, locks and hashes are ideal. The other rows have small models of their own. security/adaptive-graupel-count.py plays rows A9 and A10 at full size.
A play must fail under all rules and work with the rule of its row dropped. Rows whose drop shows nothing are listed apart. The counts are no evidence of security.
"""
import sys

from _adaptive_graupel_link import *

S3, S4, HOSTS = dict(N=3, T=3, C=(3,)), dict(N=4, T=4, C=(2, 4)), [(1,), (2,), (3,), (1, 2), (1, 3), (2, 3), (1, 2, 3)]
def P(f, *a, n=2, **k): return [functools.partial(f, *a, **k)] * n
APART = {1: (1, True), 4: (2, True)}
LATER = P(moves, {1: (1, True), 2: (2, False), 3: (3, False)}, True, 4, again=(1,), strict=True)
SHOWN = P(moves, {1: (1, False), 2: (2, False)}, True, 4, strict=True) + P(moves, {1: (1, False), 4: (2, True)}, True, 5, strict=True)
def views(how, *gates, shapes=(S3, S4)): return [functools.partial(two_views, g, s, how) for g in gates for s in shapes]


TABLE = (
    ("form from the operator", "A2, the form from the operator: a response on the picked one of two challenges", views("form", "base", "long", "one")),
    ("view holds mu", "A3, the view holds mu: the same", views("", "base", "long", "one")),
    ("view holds view0", "A3, the view holds view0: the same, from values of earlier batches", [functools.partial(replayed, g, s, True) for g in ("base", "long", "one") for s in (S3, S4)]),
    ("view holds attempts", "A3, the view holds the attempts: the same, from values of earlier sessions", [functools.partial(replayed, g, s, False) for g in ("base", "one") for s in (S3, S4)]),
    ("view holds attempts, value names attempt", "A3, B2, the attempts in the view and in a value: the same", [functools.partial(replayed, "long", s, False) for s in (S3, S4)]),
    ("copy of mu", "A3, A15, the copy of mu is equal: two honest parties are marked", P(drift)),
    ("value names view", "A4, B2, B3, a value names the view: a response on the picked one of two challenges", views("", "base", "long", "one")),
    ("value names receiver", "A4, B2, a value names its receiver: the same", views("", "base", "long")),
    ("all others", "A4, B2, values from all other signers, against two neighbours: the same", views("", "base", "long", shapes=(S4,))),
    ("input names the pair", "A6, the input names the pair: one search meets 16 keys", P(search, "keys")),
    ("a key for each place", "A9, a key for each place: reads of two hosts over five committees give the key", P(moves, APART, True, 5)),
    ("a key for each place, a lost key counts in each list", "A9, A10, the same in the strict reading of the count, with the first count below: reads of three hosts over four committees give the key", LATER),
    ("a key for each place, a read counts for each place", "A9, A10, the same in the strict reading, with the second count below: reads of two hosts over four or five committees give the key", SHOWN),
    ("a lost key counts in each list", "A10, a lost key counts in each list that holds it: two falls in other committees give the key", P(copied)),
    ("a read counts for each place", "A10, a read counts for each place that it shows: two old shares give the key", P(moves, {1: (1, False), 2: (2, True)}, True, 4)),
    ("a number counts from its handing", "A10, a number counts from its handing to a holder that is not honest: one fall gives the key", P(handed)),
    ("a fallen number loses its key", "A10, the key at a fallen number is lost: one ML-KEM key and T - 1 link keys give the opening key, at T = 2 and 17, from three failed runs at degree 16", P(links, 2, True) + P(links, 17, True, n=1)),
    ("hash in place of the value", "A14, the hash in place of the value: a response on the picked one of two challenges", views("ask", "base")),
    ("hash names view", "A14, the view in the hash: one search meets the values of 16 sessions", P(search, "sessions")),
    ("hash names ends", "A14, the numbers in the hash: one search meets the values of 16 partners", P(search, "partners")),
    ("ask those that fail", "A15, only signers whose openers fail are asked: an honest party is named", P(framed, "opener")),
    ("values as sent", "A15, the value that the partner sent in R1: the same", P(framed, "value")),
    ("half names the party, half reads the own seed", "A16, number and seed in a half: the opening key, from two whole samples", P(two_samples, "half")),
    ("vector names the party, vector reads the own seed", "A16, number and seed in a vector: the same, from four registrations with four vectors each, at degree 16", P(two_samples, "vector")),
    ("guards from places", "B3, guards from the places: a response on the picked one of two challenges", views("guards", "one")),
    ("set size", "B4, V members, with falls between two sessions: a sum on the key", [functools.partial(late_sets, g) for g in ("base", "long", "one")]),
    ("approval on the set of the name", "B5, the approval names the set of the name: a response of a set that nobody approved", [functools.partial(unapproved, g) for g in ("base", "long", "one")]),
    ("gate on the set of the name", "B5, the gate runs on this set: honest runs stall", [functools.partial(absent, g) for g in ("base", "long", "one")]),
    ("a printed row", "B6, a printed row: the key of a small model, by a mean", P(averaged)),
    ("uploads: form from the operator", "B7, the form from the operator: a sum on the values of one uploader", P(uploads, "form", (3, 4))),
    ("uploaders from the committee", "B7, the set from the committee: the same", P(uploads, "set", (3, 4))),
    ("pad reads the digest", "B7, the pad reads the digest: the same", P(uploads, "views", (3, 4))),
    ("one stream", "B7, one stream over the fields, against one pad for all values of a field: the same", P(uploads, "", (3, 4))),
    ("pad among uploaders", "B7, the first T parties, against all N: honest sums keep a pad", P(uploads, "honest", ())),
    ("seven more bits", "B7, B8, seven more bits: honest sums wrap among 128", P(wrapped)),
    ("no raise", "B7, no raise by half the range: the same", P(wrapped)),
    ("matrices from the build", "B9, matrices from the build: a sum on the key", P(committed, "matrices")),
    ("randomness for each registration, opening names number and registration", "A7, B9, randomness from the key of the registration, with number and registration in its input: the same", P(committed, "")),
    ("randomness for all rows", "B9, a matrix onto all rows, with three random values for three rows against two: the same", P(committed, "")))
IDLE = (
    ("mask names view", "the view in a mask", views("", "base", "one")), ("mask names party", "the party in a mask", views("", "base", "one")),
    ("mask names attempt", "the attempt in a mask", views("", "base", "one")), ("value names attempt", "the attempt in a value of B2 alone", views("", "long") + [functools.partial(replayed, "long", s, False) for s in (S3, S4)]),
    ("view holds attempts", "the attempts in the view of B2 alone", [functools.partial(replayed, "long", s, False) for s in (S3, S4)]), ("a key for each place", "a key for each place alone, in the strict reading of the count", LATER + SHOWN),
    ("value names receiver", "the receiver in a value of B3", views("", "one")), ("asked once", "one answer on the gate", views("twice", "base")),
    ("hash on the own view", "the own view in this answer", views("other", "base")),
    ("half names the party", "the number in a half alone", P(two_samples, "half")), ("half reads the own seed", "the seed in a half alone", P(two_samples, "half")),
    ("vector names the party", "the number in a vector alone", P(two_samples, "vector")), ("vector reads the own seed", "the seed in a vector alone", P(two_samples, "vector")),
    ("label of uploads", "the label of the pads on uploads", P(uploads, "", (3, 4)) + P(uploads, "views", (3, 4))), ("pad reads the round", "their round", P(uploads, "", (3, 4)) + P(uploads, "views", (3, 4))),
    ("randomness for each registration", "the key of the registration alone", P(committed, "")), ("opening names number and registration", "number and registration in the input alone", P(committed, "")))
HONEST = ([functools.partial(signing, g, f, C, falls) for g in ("base", "long", "one", "none") for f in ("main", "spare") for C, falls in (((), ()), ((2,), (3,)), ((), (2, 3)))]
          + [functools.partial(judged, how) for how in ("opener", "value", "short", "silent")] + [lambda w: moves({n: (1 + n % 3, False) for n in range(4)}, True, 4, w) is False, lambda w: not uploads("honest", (), w), lambda w: not wrapped(w)] + P(links, 2, False, n=1))

if __name__ == "__main__":
    bad = []

    def check(name, holds):
        print(("ok   " if holds else "FAIL ") + name, flush=True)
        bad.extend([] if holds else [name])
    controls(check, TABLE, IDLE, HONEST, Falls)
    print("rows %d, plays %d; rows with no play found %d" % (len(TABLE), sum(len(p) for _, _, p in TABLE), len(IDLE)))
    A9, FIRST, SECOND = "a key for each place", "a lost key counts in each list", "a read counts for each place"
    check("A9, A10: the plays in the strict reading fail if only the count of their row is dropped", not any(p(Falls(n, [r])) for r, plays in ((FIRST, LATER), (SECOND, SHOWN)) for n, p in enumerate(plays)))
    kept, gone = list(schedules((), (), False)), [x for again in HOSTS for x in schedules([A9], again, True)]
    check("A9, schedules of reads on up to five committees: the key shows in %d of %d under all rules, and in %d of %d without A9 alone in the strict reading, over the 7 sets of hosts that take keys again" % (sum(kept), len(kept), sum(gone), len(gone)), {*kept, *gone} == {False})
    check("control: the search finds the key without A9 alone on the count as printed, and without A9 and the first count in the strict reading", any(schedules([A9], (1,), False)) and any(schedules([A9, FIRST], (1,), True)))
    check("limit, B1: with no gate the pick of one of two challenges works under all rules", all(p(Falls(n)) for n, p in enumerate(views("", "none"))))
    check("limit, B3: a signer answers R2 on a foreign commitment before its view closes, and nothing shows after the fall", all(foreign("one", Falls(n)) for n in range(2)))
    check("the same move fails in both directions", not any(foreign(g, Falls(n)) for g in ("base", "long") for n in range(2)))
    nets = [(g, f, Falls(n)) for g in ("base", "long", "one") for f in ("main", "spare") for n in range(6)]
    fails = sum(walk(*x) for x in nets)
    check("random walks under all rules: a claim fails in %d of %d, with %d honest messages of R1, %d closed views (%d finished) and %d falls" % (fails, len(nets), *np.sum([w.seen for _, _, w in nets], 0)), not fails)
    for g, f, rule in (("base", "main", "value names view"), ("long", "main", "value names receiver"), ("one", "main", "value names view"), ("base", "main", "all others"), ("base", "spare", "marks last")):
        check("control: some walk of 6 fails without the rule %s (%s, %s)" % (rule, g, f), any(walk(g, f, Falls(n, [rule])) for n in range(6)))
    tuned, flat = abs(1 - slope(TUNED)), abs(1 - slope(FLAT))
    need = 2 * np.log2(9 * 7 * sqrt(86354.6**2 + 17 * 7887.62**2) / (49 * flat))
    check("B6 at the true constants: flat maps meet the widths of the remark; the mean slope is off by %.1e, and by under 1e-6 on the printed maps; a mean rounds s1 after 2^%.1f signatures at T = 17" % (flat, need), remark(FLAT) and tuned < 1e-6 and need < 60)
    print("A16 at the sizes of the specification, by a count: a whole sample takes %d disputes of its party or more, and elimination on 80 values a registration takes %d registrations" % (-(-704 // 40), 15360 // 80))
    sys.exit(1 if bad else 0)
