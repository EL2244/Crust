"""The stateless signer on fixed groups of seeds, as messages between parties (proofs/stateless-seven.md, Tables A to C).

Run:  python3 stateless_seven_inputs.py   (three to seven minutes; words after the name pick rows of part 3)

Part 1 runs at full size and signs for a stock verifier. Part 2 puts liars beside an honest coordinator. Part 3 plays moves that must fail under all rules
and work with the rule of their row dropped, and lists the rules for which no play was found. Parts 2 and 3 run on four polynomials of 8 values,
where World.verify stands for the stock verifier. The head of _seven_parties.py names the ideal parts.
"""
import sys
from itertools import islice

from _seven_plays import *

bad, used = [], set()


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def full(N, form, count, sessions, lies=()):
    """Messages are picked to need this number of sessions for attempts, which keeps the run short. No message serves twice at one size."""
    w = World(0, z=FULL, N=N)
    words = list(islice((m for m in (b"m%d" % i for i in range(99)) if (N, m) not in used and sum(-(-len(x[1]) // 2) for x in story(w, m)[0]) == sessions), count))
    used.update((N, m) for m in words)
    w.lies, w.quits, ok, links = lies, lies[0][0] if lies else None, True, 0
    for msg in words:
        L = Lead(Scene(w, [msg], Liar), form)
        sig = L.sign(msg, 2)
        ok, links = ok and sig is not None and H(sig) == H(story(w, msg)[1]) and w.stock(msg, sig), links + L.links
        w.memo.clear()
        raw.cache_clear()
    check("full size, %d parties, %s, %d silent: the signatures on %s equal those in the clear and pass a stock verifier, with %d links" % (N, form, w.f * bool(lies), b" and ".join(words).decode(), links), ok and len(words) == count)


LIES = [(a, b) for a, kinds in dict(enter="silent false hash tags absent mute junk", round="silent false", prove="false tags absent mute junk", ends="tags all", compose="silent false tags absent mute junk", show="false tags", unmask="false tags", tops="tags fact",
                                    low="false tags", low_test="tags fact", high="false", high_test="tags fact", tired="fact", release="silent false").items() for b in kinds.split()]
LIES += [("enter", "turn"), ("prove", "turn"), ("compose", "turn")]
REACH = {("low_test", "tags"): passes(False), ("high_test", "tags"): lambda mu, tries: tries()[0][0][3] and not tries()[0][0][5], ("tired", "fact"): passes(False, False, False, False)}      # messages on which the lie has a reply to change


def lies(N, todo):
    ok, named = True, 0
    for i, lie in enumerate(todo):
        w = World(i, N=N)
        msg = find(w, REACH.get(lie, lambda mu, tries: lie[0] != "compose" or knows(w, mu, 0, both) is not None), start=i)
        w.lies, w.quits = [lie] + [("enter", "false", 1)] * (lie[0] in ("compose", "show")) + [("prove", "tags")] * (lie[0] == "ends"), (None, "ends", "accept")[i % 3] if lie[0] in STEPS[:4] else None
        L = Lead(Scene(w, [msg], Liar), ("tree", "ripple")[i % 4 == 3])
        sig = L.sign(msg)
        ok, named = ok and sig is not None and H(sig) == H(story(w, msg)[1]) and lie[0] in w.told and L.named <= set(range(w.f)), named + bool(L.named)
    check("%d parties, %d kinds of lie: each lie changes a reply, each message gets the signature in the clear, no honest party is named, and %d runs name a liar" % (N, len(todo), named), ok)


def more(lies_):
    """The wider form, and a list on two nonces with a pass that waits."""
    w = World(1, wide=True)
    w.lies, w.quits = lies_, None
    ok = H(Lead(Scene(w, [b"m0"], Liar)).sign(b"m0")) == H(story(w, b"m0")[1])
    w = World(2)
    w.lies, w.quits = lies_, None
    msg = find(w, lambda mu, tries: (lambda a, b: a[0][3] and not a[0][5] and b[0][3] and b[0][5])(*tries()), 2)
    L = Lead(Scene(w, [msg], Liar))
    L.session(msg, [0, 1])
    d = L.session(msg, [(0, 0), (0, 1), (1, 0)])
    ps = high(d, (1, 0))
    d.open("high", (1, 0))
    early = set(d.release((1, 0))) - {0, 1}
    d.open("high", (0, 0))
    return ok and not early and H(d.finish((1, 0), ps, L.values(d, (1, 0)))) == H(story(w, msg)[1])


same = lambda w, mu: w.shift(mu, 0) == w.shift(mu, 1)
PAIR = ((0, 0), (0, 1))
KEY, INDEX = "the key", "the hidden index"
KEPT = [twice((False, True), 1, list(PAIR), (0, 0), kept=True), rejected(True)]
TURN = lambda bad: [beside([("enter", "turn")], "ends", bad), beside([("prove", "turn", 0)], None, bad)]
TABLE = [
    ("blocks of 2f", KEY, moved(lambda d, j, _: say(d, 0, j, (0, 1)), lambda K: K == {0, 1}, world=small_block)),
    ("each set lies in a block", KEY, uncovered),
    ("approval", "a forgery", unapproved),
    ("mu is formed", "a forgery", forged),
    ("the shift is formed", KEY, other_form(shift=lambda w, msg: w.shift(w.mu(msg), 0) + 1)),
    ("the width is formed", KEY, other_form(wide=lambda w, msg: True)),
    ("a listed form", KEY, other_sum("short")),
    ("the list rises", INDEX, repeat),
    ("no gap in an interval", KEY, twice((False, True, True), 1, [(0, 0), (0, 2)], (0, 2))),
    ("numbers in range", KEY, below_zero),
    ("the span of nonces", "a pair above the count", far([(0, 0), (1, 0), (2, 0)])),
    ("the length of an interval", "a pair above the count", far([(0, a) for a in range(4)])),
    ("the tag hashes the rules", KEY, other_order, other_margins),
    ("V0 names the form", "eight places of the hidden index", two_forms),
    ("V0 names mu", INDEX, one_mask(True)),
    ("V0 names the list", KEY, moved(lambda d, j, _: lambda i: {(0, j): d.other.vouches(i)[0, j]}, move=other_list, marks=(False,))),
    ("g is a fact", KEY, false_g(False)),
    ("attempts below the interval failed", KEY, twice((True, True), 0, [(0, 1)], (0, 1))),
    ("unlisted lower nonces failed", "a pair above the count", far([(2, 0)])),
    ("the cookie of a fact is tested", KEY, twice((True, True), 0, [(0, 1)], (0, 1), write((), bytes(32)))),
    ("tags on a fact are tested", KEY, twice((True, True), 0, [(0, 1)], (0, 1), write(range(7)))),
    ("f + 1 tags on a fact", KEY, twice((True, True), 0, [(0, 1)], (0, 1), write((0, 1)))),
    ("distinct tags on a fact", KEY, twice((True, True), 0, [(0, 1)], (0, 1), write((0, 0, 0)))),
    ("facts name mu", KEY, twice((True, True), 0, [(0, 1)], (0, 1), borrow([(0, 0)], ("low", 0, 0), True))),
    ("facts name the nonce", KEY, twice((True, True), 0, [(0, 1)], (0, 1), borrow([(0, 0), (1, 0)], ("low", 1, 0)), lambda w, mu, tries: not tries()[1][0][3], (0, 1))),
    ("facts name the attempt", KEY, twice((True, True, False), 0, [(0, 1)], (0, 1), borrow([(0, 0), (0, 1), (0, 2)], ("low", 0, 2)))),
    ("facts name the value", KEY, false_g(True)),
    ("signatures are tested", KEY, moved(signed(False))),
    ("keys from the store", KEY, moved(signed(True))),
    ("masks of entries name mu", KEY, two_items((0, 0), (0, 0), True)),
    ("masks of entries name the nonce", KEY, two_items((0, 0), (1, 0))),
    ("masks of entries name the attempt", KEY, two_items((0, 0), (0, 1))),
    ("masks of entries have a kind", "three places of the hidden index", dither_as_mask),
    ("masks of entries name the place", "the hidden index up to one bit", one_place),
    ("the view absorbs entries", INDEX, two_entries),
    ("entries are bits", INDEX, no_bit),
    ("replies are bits", INDEX + " but for its lowest place", late_row(2)),
    ("masks read the view", INDEX + " but for its lowest place", late_row(1)),
    ("places name the item", INDEX, one_mask(False)),
    ("eta reads the view", "four more bits of the sum", search(False)),
    ("a zero on a top bit with a product", "the carry into the top places", no_zero),
    ("zeros lie in the field", "nine in ten places of the hidden index", thin_zero),
    ("a zero has f parts", "nine in ten places of the hidden index", one_part),
    ("a top bit with a product has a full window", KEY, other_sum(short=True)),
    ("each group is vouched or linked", KEY, moved(lambda *_: None)),
    ("all knowers vouch", KEY, moved(lambda d, j, _: say(d, 0, j, (0, 1)), both)),
    ("distinct vouches", KEY, moved(lambda d, j, _: say(d, 0, j, (0, 0, 0)))),
    ("vouches are tested", KEY, moved(junk)),
    ("the hash of entries is formed", KEY, moved(old_hash)),
    ("a vouch names V0", KEY, moved(lambda d, j, _: lambda i: {(0, j): d.other.vouches(i)[0, j]}, move=other_list, marks=(False,))),
    ("a vouch names the nonce", KEY, moved(lambda d, j, _: lambda i: {(0, j): d.vouches(i)[1, j]}, zero, same, ((0, 0), (1, 0)), move=lambda d, j: d.entries[1][j])),
    ("a vouch names the group", KEY, moved(other_group, both, lambda w, mu: twin(w, mu, knows(w, mu, 0, both)) is not None, move=lambda d, j: d.entries[0][twin(d.w, d.c.mu, j)])),
    ("its own word needs equal entries", "four more bits of the sum", search(True)),
    ("a passed link names V1", KEY, moved(old_link)),
    ("a passed link names the group", KEY, moved(next_link)),
    ("a passed link names its items", KEY, moved(part_link(True), items=PAIR)),
    ("links cover all items", KEY, moved(part_link(False), items=PAIR)),
    ("a prover holds its own entries", "twelve hidden bits", on_false_entries),
    ("W0 names V1", KEY, looks(other_word)),
    ("W0 names the group", KEY, looks(replayed, test=shares)),
    ("W0 names the items", KEY, looks(other_item, PAIR)),
    ("the prover is a knower", KEY, looks(bent(lambda K: 0))),
    ("the tag of the prover", KEY, looks(bent(max))),
    ("a prover knows its message", KEY, looks(bent(max))),
    ("a link proves the flags", KEY, moved(prove(lambda k: [k.w.F], lambda k: [k.w.flags]), move=skip_pair)),
    ("a link proves the residues", KEY, moved(prove())),
    ("a link proves the lowest bit of a residue", KEY, moved(prove(), move=lowest)),
    ("a link proves the larger preimage", "a false entry passed", smaller),
    ("a coin for each relation", KEY, moved(prove(lambda k: [k.w.F]), move=both_rows)),
    ("the first coin reads the bits", KEY, moved(prove(fit_low), move=high_bit)),
    ("chi reads k", KEY, moved(prove(high_F, bend=fit_k), move=high_bit)),
    ("the coin of the proofs reads the flags, the coin of the proofs reads e and k", KEY, moved(prove(bend=fit_flags))),
    ("the last coin reads the last values", KEY, moved(prove(bend=fit_last))),
    ("e is the opened value", KEY, moved(prove(high_F, bend=fit_e), move=high_bit)),
    ("the last test on bits", KEY, moved(prove())),
    ("the last test of the tree", KEY, moved(prove(high_F), move=high_bit)),
    ("a pass before eta", "four more bits of the sum", unchecked),
    ("a pass before the tags on eta", "four more bits of the sum", guessed),
    ("a pass names V", KEY, moved(reuse_pass)),
    ("c is formed", KEY, other_sum(ct=bytes(48))),
    ("what it took names V", KEY, twice((True, True), 0, [(0, 1)], (0, 1), shifted)),
    ("what it took holds w1", KEY, other_top),
    ("openings name the view", KEY, twice((True, True), 0, [(0, 1)], (0, 1), swapped(True))),
    ("openings name the attempt", KEY, twice((True, True), 0, [(0, 1)], (0, 1), swapped(False))),
    ("a fact follows an accepted opening", KEY, twice((True, True), 0, [(0, 1)], (0, 1), asked)),
    ("psi needs a pass of the low part", KEY, twice((False, True), 1, list(PAIR), (0, 0))),
    ("a kept pass names its attempt, a kept pass names c", "the key; masks of a failed attempt", *KEPT),
    ("a kept pass names its vector", "masks of a failed attempt", other_vector),
    ("step 6 rests on what it took", KEY, unstarted),
    ("lower listed attempts failed", KEY, twice((True, True), 0, list(PAIR), (0, 1))),
    ("all attempts failed", "a second valid signature", second_signature(True)),
    ("all lower nonces failed", "a second valid signature", second_signature(False)),
    ("a release needs a pass of psi", "masks of a failed attempt", rejected(False)),
    ("a release opens its own attempt", "masks of a failed attempt", rejected(False, True)),
    ("no mask of an entry opens", KEY, open_cover),
    ("any knower on request", "a stall", beside([("enter", "silent")], "enter", "stall")),
    ("a link runs on the entries of its prover", "a stall", beside([("enter", "false"), ("compose", "silent")], None, "stall")),
    ("a complaint on a vouch", "a stall", beside([("enter", "tags")], "ends", "stall")),
    ("a complaint on the tag of a link", "a stall", beside([("enter", "false", 1), ("compose", "tags")], "accept", "stall", lambda w, mu: knows(w, mu, 0, both) is not None)),
    ("the coordinator tests a signature", "a stall", beside([("enter", "junk")], "ends", "stall"), beside([("prove", "junk")], "prove", "stall")),
    ("a signature is tested on the earlier reply, the sum or hash of a signed answer is tested", "a stall", *TURN("stall")),
    ("the coordinator forms facts", "a stall", beside([("tops", "fact")], None, "stall", signs=passes(False, True)), beside([("low_test", "fact")], None, "stall", signs=passes(False, True))),
    ("a complaint on an absent tag", "a stall", beside([("enter", "absent")], "ends", "stall"), beside([("prove", "absent")], "prove", "stall")),
    ("a refused pass keeps nobody off", "a stall", beside([("prove", "mute"), ("ends", "all")], None, "stall")),
    ("names are used", "a stall", beside([("enter", "false", 0), ("compose", "false", 0)], None, "stall"), beside([("round", "false", 0)], None, "stall")),
    ("false entries name a knower", "a liar was never named", beside([("enter", "hash"), ("compose", "silent")], None, "free")),
    ("a failed link names its prover at once", "a liar was never named", beside([("compose", "flee"), ("enter", "silent", 1)], None, "free", lambda w, mu: knows(w, mu, 0, both) is not None)),
    ("points off the polynomial name their sender", "a liar was never named", beside([("low", "false")], None, "free")),
    ("the sum or hash of a signed answer is tested", "a liar was never named", beside([("enter", "slip")], "ends", "free"), TURN("free")[1]),
    ("a signature is tested on the earlier reply", "a liar was never named", beside([("enter", "slip")], "ends", "free")),
    ("2f + 1 points fit before a name", "an honest party was named", beside([("enter", "mute"), ("show", "false")], None, "name")),
    ("equal copies", "a stall", beside([("release", "false")], None, "stall")),
    ("2f + 1 points of an opening fit", "a stall", beside([("low", "false")], None, "stall")),
    ("2f + 1 points of bits fit", "a stall", beside([("release", "false")], None, "stall")),
    ("equal copies, verify", "a triple that has no encoding left", beside([("release", "false")], None, "false")),
]
IDLE = [
    ("V0 names the kind", "the kind in V0", [lambda w: Drive(scene(w, b"m0"), b"m0", [0]).c.V0 == Drive(scene(w, b"m0"), b"m0", [(0, 0)]).c.V0]),
    ("only knowers vouch", "vouches from knowers only", [moved(lambda d, j, _: say(d, 0, j, (0, 1)), lambda K: not K & {0, 1})]),
    ("the coin of the proofs reads the flags", "the flags alone in the coin of the proofs", [moved(prove(bend=fit_flags)), moved(prove(bend=late_flags))]),
    ("the coin of the proofs reads e and k", "e and k alone in the coin of the proofs", [moved(prove(bend=fit_flags)), moved(prove(bend=late_flags))]),
    ("a kept pass names its attempt", "the attempt alone in a kept pass", KEPT),
    ("a kept pass names c", "c alone in a kept pass", KEPT),
    ("a signature is tested on the earlier reply", "the earlier reply alone under a signature, for a stall", TURN("stall")),
    ("verify", "Verify at the coordinator", [beside([("release", "false")], None, "false")]),
]

if __name__ == "__main__":
    only = sys.argv[1:]
    if not only:
        full(7, "tree", 2, 1)
        full(7, "ripple", 1, 1, [("enter", "silent")])
        full(10, "tree", 1, 1)
        lies(7, LIES)
        lies(10, LIES[::7])
        check("the wider form, and lists on two nonces, sign in calm, through links and through a dispute", all(more(x) for x in ([], [("enter", "false")], [("release", "false")])))
    rows_ = [(r, "%s [%s]" % (r, t), list(p)) for r, t, *p in TABLE if not only or any(x in r for x in only)]
    controls(check, rows_, IDLE * (not only), [lambda w, f=f: H(Lead(Scene(w, [b"m1"]), f).sign(b"m1")) == H(story(w, b"m1")[1]) for f in ("tree", "ripple")], World)
    print("%d rows, %d plays" % (len(rows_), sum(len(p) for *_, p in rows_)))
    print("FAILED: %d" % len(bad) if bad else "all checks hold")
