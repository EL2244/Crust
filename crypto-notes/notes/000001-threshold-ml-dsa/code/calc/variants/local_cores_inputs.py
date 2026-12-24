"""Local tests on cores, joined to the engine, as messages between parties with the tests of Tables A to E (proofs/cores.md, cores-joined.md, local-cores.md).

Run:  python3 local_cores_inputs.py

Runs for pair keys, names, entries, tops, low parts, step 8 and the release are messages. The KEM, set-ups, key generation, the rounding and the verdict of a batch are ideal. Honest runs at full size sign
for a stock verifier. Plays run among five or seven parties (one among three) with two cheaters, on polynomials of ten coefficients unless they end in a signature. There each value also carries a
linear form, and the rank of the view decides whether it fixes a sum on the key, or more than the functionality shows, but plays under bare() run on numbers only.
"""
from _local_inputs_after import *

fails = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    fails.extend([] if holds else [name])


lone_top = dict(stop="top", who=[1, 4, 5])
small, twice_named = Size(False), plays(shown, key, dict(stop="open0"), dict(prep=(1, 3, 4, 5, 6, 7, 7)), N=7, T=5)
short_top = false(on=lambda s, k, at, v: (at[1:], v[1:]) if s == "bit" else (at, v))
ROWS = (
    ("sizes", "A2, T > 2f: a release on a false value", plays(small_set, "profile", wrap=bare)),
    ("cover", "A2, blocks hold each place: a release with places that no test reads", plays(lifts, 30, cover=20, wrap=bare)),
    ("code", "A3, the code bears f: the key", plays(shown, key, dict(stop="open0"), dealers=2, **dict(zip(("lo", "up"), ranges([8, 8], 2))))),
    ("lines", "A3, a line serves one place: the key", plays(shown, key, dict(stop="open0"), share=2)),
    ("groups", "A3, the groups hold each middle digit: a false lift", plays(lifts, 30, groups=[0, 1], wrap=bare)),
    ("ranges", "A3, ranges of Lemma 3: a false lift", plays(lifts, 60, b=[5, 5], lo=[0, 0], wrap=bare)),
    ("margin", "A3, the margin of the window: a false lift", plays(lifts, 120, margin=0, wrap=bare)),
    ("admitted", "A4, an admitted set-up: the key", plays(alone, "list")),
    ("salt names", "A5, the set-up of the salt: the key", plays(alone, "salt")),
    ("dealers", "A7, dealers are distinct: the key", plays(shown, key, dict(stop="open0"), again=1)),
    ("preparers, dealers", "A6 and A7, this test and preparers that stand once, on a list with a repeat: the key", twice_named),
    ("signers", "A6, an admitted set of signers: more than the functionality shows", plays(small_set, "few")),
    ("signers, signers once, openers", "A6, A7 and (J3), this test, signers that stand once and distinct openers, on a list with repeats: the same", plays(small_set, "repeat")),
    ("roles", "A7, roles from the profile: the key, on two turns of the runs that the name does not hash", plays(turned)),
    ("openers", "A7, runs of openers, with one honest caller of Top: more than the functionality shows", plays(shown, more, lone_top, run=1)),
    ("roles, openers", "A7, both, on runs of one that the request names: the same", plays(shown, more, lone_top, dict(run=1))),
    ("dither holders", "A7, f + 1 hold dithers: top and carry of a core show", plays(shown, bare_top, dict(stop="top"), dither="held", held=2)),
    ("memory", "A9 and A18, items come from memory: the key", plays(carried, "restart")),
    ("item kid", "A9, the key of an item: a false lift", plays(moved, "kid", wrap=bare)),
    ("places", "A9, the places of an item: a false lift", plays(moved, "places", wrap=bare)),
    ("same S, helper", "A9, the signers of an item, and no signing on what a helper holds: the key", plays(helped)),
    ("state", "A9, a spent item is refused: the key", plays(carried, "spent")),
    ("own salt", "A10, the own salt stands: the key", plays(carried, "replay")),
    ("salt names, own salt", "A5 and A10, both tests, at parties that hold no salt: the key", plays(no_salt)),
    ("forget salt", "A10, the salt is forgotten: the key", plays(carried, "again")),
    ("grid", "A13, J lies on its grid: a false lift", plays(lambda n: (G := Group(n), G.approve(b"m"), G.until(30, G.false, lambda: G.batch(low=1)))[2], wrap=bare)),
    ("width", "A13, J has r_2 bits: a false lift", plays(lambda n: (G := Group(n), G.approve(b"m"), G.until(30, G.false, lambda: G.batch(over=Q // 64)))[2], wrap=bare)),
    ("own pass", "A15, no output before the own pass: a false lift", plays(tie, wrap=bare)),
    ("approved", "B1, an approval: a forgery", plays(forged, "none", n=2, wrap=full)),
    ("context", "B1, at most 255 bytes of context: a forgery", plays(forged, "context", n=2, wrap=full)),
    ("form M", "B1, the signer forms M': a forgery", plays(forged, "bare", n=2, wrap=full)),
    ("own mu", "B1, mu from the own tr: a forgery", plays(forged, "mu", n=2, wrap=full)),
    ("approval kid", "B2, the key of the approval: a forgery", plays(forged, "key", n=2, wrap=full)),
    ("ready", "B2, the attempt leaves ready: two bits on one nonce", plays(two_bits, "top", wrap=bare)),
    ("once", "(I4), one reply to the top: the same", plays(two_bits, "reply", wrap=bare)),
    ("openers from memory", "B3, openers: the key", plays(split, "openers", "key", "open0")),
    ("own J", "B3, J: a release on false values", plays(lambda n: (G := Group(n), G.approve(b"m"), G.until(30, G.false, extra=lambda s, j: dict(J=next(iter(G.p[5].atts.values()))["J0"] + 1) if s == "bit" else {}))[2], wrap=bare)),
    ("digest message", "B3, digests read M': the key", plays(split, "message", "key")),
    ("digest replies", "B3, digests read replies: the key", plays(split, "top", "key")),
    ("digest batch", "B3 and D8, digests read the batch: more than the functionality shows", plays(top_again)),
    ("pad item", "B3, pads name the item: the same", plays(zero_bit, "pads")),
    ("count, all weights", "B4 and B9, a value for each place and weights on all places: a release on another challenge, on a top that leaves a place out", short_top),
    ("count, all weights, all values", "B4, B9 and E11, a value for each place, weights on all places and all values in the window: a release beside places outside the window", plays(short_reply, wrap=bare)),
    ("spend", "B6, an item is spent as it opens: the key", plays(carried, "spent")),
    ("close at join, bound", "A9 and B6, the close at a join and the test that an item is bound: more than the functionality shows", plays(twice, "kept")),
    ("open first", "B8, step 7 before step 8: more than the functionality shows", plays(shown, more, dict(stop="skip"))),
    ("macs first", "B8, MACs before points: the same", plays(split, "top", "more")),
    ("mac ends", "B8, MACs name sender and receiver: the same", plays(split, "reflect", "more")),
    ("all points", "B9, T lists: a release on a false value", false(on=shift_one, lists=fitted("few"))),
    ("own point", "B9, the own point: the same", false(on=shift_one, lists=fitted("own"))),
    ("point macs", "B9, MACs on lists: the same", false(on=shift_one, lists=fitted("macs"))),
    ("weights", "B9, weights from the own digest: the same", false(on=shift_one, extra=lambda s, j: dict(chi=(np.zeros((2, 30), np.int64), np.zeros((32, 30), np.int64))) if s == "check" else {})),
    ("degree", "B9, degree f: the same", false(on=shift_one, lists=fitted("degree"))),
    ("value", "B9, value 0: the same", false(on=shift_one)),
    ("verify", "B10 and E12, Verify: a signature that does not verify goes out", plays(bad_output, wrap=full)),
    ("peer keys", "C2, keys from the record: the key", plays(alone, "keys")),
    ("run salt", "C3, the own salt in a run: unequal keys are stored under one name", plays(replayed_run, wrap=bare)),
    ("run macs", "C5, MACs of the run: the same", plays(unequal, wrap=bare)),
    ("run holders, run list", "C6 and C9, an own run lists the holders, at the set-up and at admission: the key", plays(alone, "run")),
    ("run list", "C9, the list of a dealt run at admission, by (S1): the key", plays(other_list)),
    ("setup list, run list", "C9, the lists of set-up and run at admission, by (S1): the key", plays(alone, "named")),
    ("form run name, run origin, admit origin", "C6, C8 and C9, the formed name of a dealt run, with its origin at the set-up and at admission, on a copied name: the key", plays(copied_run)),
    ("admit origin", "C9, the origin of the run at admission, on a foreign first set-up: the key", plays(foreign_first)),
    ("later origin", "C9, the origin of the run of a later set-up, where all callers name another dealer: the key", plays(dealt_run, b"liar", b"liar")),
    ("all holders", "C11, all holders prepare: a key with one honest piece", plays(keygen, "few", wrap=bare)),
    ("fresh piece", "C11 and E2, a piece for one name: a key on pieces that have shown", plays(keygen, "piece", wrap=bare)),
    ("store at pass", "C13, the own pass: a key that has shown is reported", plays(keygen, "stored", wrap=bare)),
    ("form kid", "C15 and E3, the holder forms kid: the key", plays(dealt, "first")),
    ("form kid, once a kid", "C15 and E3, both tests, and a late string: the key", plays(dealt, "late")),
    ("all reports", "C17, N reports: a key that one honest holder has is published", plays(published, "few", wrap=bare)),
    ("one name", "C17, one name: the cheaters' key is published", plays(published, "name", wrap=bare)),
    ("own record", "C17, the own record: a key under another profile is published", plays(published, "profile", wrap=bare)),
    ("blind sum", "D13, the sums are zero: a release on a false value", plays(lifts, 30, dict(on=shift_one), check="blinds", wrap=bare)),
    ("low before dither", "D14 and D15, a true low part first: dithers show", plays(shown, Group.early, dict(on=shift_one), dither="own", wrap=bare)),
    ("dither window", "D15, the window first: dithers show", plays(out_of_band, Group.early, dither="own", wrap=bare)),
    ("dither hash", "D16, the note: a release on a top that a cheater picked", plays(new_seed, "seed", wrap=bare)),
    ("spend at first part", "D18, spent at the first part: the key", plays(carried, "part")),
    ("release window", "D19 and E11, the window on whole values, top bits first: a false lift", plays(out_of_band, Group.false, b=[6, 6], wrap=bare)),
    ("check first", "D20, Check before the release: a release on a false value", false(on=shift_one, stop="early")),
    ("row", "E1, the table: a refused nonce is released", plays(lambda n: (G := Group(n, table="ones"), G.kid and (G.approve(b"m"), G.until(90, G.refused))[1])[1], wrap=bare)),
    ("row", "E1, the filter: a bit on a shift over the bound", plays(long_shift, True, filter=99, wrap=bare)),
    ("piece test", "E2, the test of a piece: the same", plays(long_shift, wrap=bare)),
    ("filter", "E7, the filter: the same", plays(long_shift, True, wrap=bare)),
    ("own bit", "E7 and E8, the own bit: a refused nonce is released", plays(zero_bit, "release", wrap=bare)),
    ("release pad", "E11, the pad of the release: more than the functionality shows", plays(lone_release)),
    ("spend", "control on the walks, an item is spent: a walk finds a fault", plays(walk_finds)), ("macs first", "control on the walks, MACs first: the same", plays(walk_finds)),
    ("value", "control on the walks, value 0: the same", plays(walk_finds)),
    ("stage window, release window", "E9 and E11, both tests of the window: a false lift", plays(lifts, 60, b=[6, 6], wrap=bare)),
)
IDLE = (
    ("preparers", "preparers that stand once alone", twice_named),
    ("count", "a value for each place alone", plays(short_reply, wrap=bare) + short_top + false(1, on=lambda s, k, at, v: (at[::-1], v) if s == "bit" else (at, v)) + false(1, on=lambda s, k, at, v: (at[v > 0], v[v > 0]) if s == "bit" else (at, v))),
    ("count, all values", "this test and all values in the window", plays(short_reply, n=1, wrap=bare) + short_top[:1]),
    ("form", "the ranges of replies: a digit, a residue or top bits", sum((false(1, on=lambda s, k, at, v, x=x, e=e: (at, v + e * (at == 0)) if s == x else (at, v)) for x, e in (("bit", 16), ("bit", -16), ("low", Q), ("low", -Q))), []) + plays(lifts, 30, dict(on=lambda s, k, at, v: (at, v + 2 ** (23 - CUT) * (at == 0)) if s == "part" else (at, v)), parts=True, n=1, wrap=bare)),
    ("top mod 16", "the reduction of the top modulo 16 (the hash reads four bits of each place)", false()),
    ("top mod 16, form", "this step and the range of a digit", sum((false(1, on=lambda s, k, at, v, e=e: (at, v + e * (at == 0)) if s == "bit" else (at, v)) for e in (16, -16)), [])),
    ("signers once", "signers that stand once alone", plays(small_set, "repeat")), ("signers, signers once", "this test and an admitted set, on a list with repeats", plays(small_set, "repeat")),
    ("signers, openers", "an admitted set and distinct openers, on the same list", plays(small_set, "repeat")),
    ("run holders", "the list of the run at the set-up alone", plays(alone, "run") + plays(other_list)), ("run list", "the list of an own run at admission alone", plays(alone, "run") + plays(alone, "named")),
    ("setup list", "the list of the set-up at admission alone", plays(alone, "named")),
    ("form run name", "the formed name of a dealt run alone", plays(copied_run)), ("form run name, run origin", "this rule and the origin at the set-up", plays(copied_run)),
    ("form run name, admit origin", "this rule and the origin at admission, on a copied name", plays(copied_run)),
    ("run origin", "the origin of the run at the set-up alone", plays(dealt_run) + plays(dealt_run, b"liar") + plays(copied_run)),
    ("admit origin", "the origin of the run at admission alone, on later set-ups and on a copied name", plays(dealt_run) + plays(dealt_run, b"liar") + plays(copied_run)),
    ("run origin, admit origin", "both tests of the origin, on later set-ups and on a copied name", plays(dealt_run) + plays(copied_run)),
    ("roles", "roles from the profile, on turns that stand in the request", plays(turned, {1: 3, 3: 2}, True, n=1) + [p for t in (1, 2, 3, 4) for p in plays(turned, dict.fromkeys(range(1, 6), t), True, n=1)]),
    ("named once", "the test on an item that is named twice", plays(twice, "named")), ("locked", "the lock", plays(twice, "locked")), ("drop at fail", "the drop at a failed batch", plays(twice, "failed")),
    ("close at join", "the close at a join alone", plays(twice, "kept")), ("bound", "the test that an item is bound alone", plays(twice, "kept")),
    ("reply once", "one reply to the terms (the rounding is ideal)", plays(two_replies)), ("run once", "one answer in a run for pair keys", plays(answered_twice, False, n=1) + plays(answered_twice, True, n=1)), ("same S", "the signers of an item alone", plays(helped)), ("helper", "the rule on helpers alone", plays(helped)),
    ("own void", "the own void (cells carry no form)", plays(voided, "hidden")), ("void drops", "the drop of void blocks (the same)", plays(voided, "kept")), ("enter once", "one entry (the same)", plays(entered)),
    ("spend all", "the marks at step 8", plays(pushed, n=1) + plays(pushed, n=1, parts=True)), ("macs first", "MACs before points, for the key", plays(split, "top", "key")), ("once a kid", "one string for a kid alone", plays(dealt, "late")),
    ("own note", "the own note", plays(new_seed, "note")), ("layer kid", "kid in the layer key (labels of pads and MACs name kid or the digest too)", plays(two_keys)), ("band", "a formed band", plays(out_of_band, Group.false, True, b=[6, 6], wrap=bare)),
    ("stage window", "the window at each stage alone", plays(lifts, 30, b=[6, 6], wrap=bare)), ("release window", "the last window alone, on whole messages", plays(lifts, 30, b=[6, 6], wrap=bare)),
)

forms = [dict(), dict(dither="held"), dict(dither="own"), dict(check="blinds"), dict(parts=True), dict(parts=True, dither="own"), dict(parts=True, check="blinds")]
honest = [quiet(**x) for x in forms + [dict(N=7, T=5)]] + [walk(**x) for x in (forms + [dict(N=7, T=5)]) * 3] + [signs(4, **x) for x in forms] + [signs(3, N=7, f=3), signs(3, N=25, f=12)]
if __name__ == "__main__":
    controls(check, ROWS, IDLE, honest, World)
    print("signatures that the stock verifier accepts, by the number of signers:", {T: SIGNED.count(T) for T in sorted(set(SIGNED))})
    print("24 random walks of a lying coordinator, among the runs under all rules:", WALKED)
    sys.exit(1 if fails else 0)
