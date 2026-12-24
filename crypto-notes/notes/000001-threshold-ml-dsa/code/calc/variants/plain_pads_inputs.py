#!/usr/bin/env python3
# Resharing by enrolled pads in the forms with no code, as messages between places, with the tests of Tables A to E of proofs/enrolled-pads.md.
# Run: python3 plain_pads_inputs.py   (needs numpy and cryptography; about four minutes)
# Real: trees, proofs and Verify on hashed columns, the reader of the board, and at full size an ML-DSA-65 key with a stock verifier.
# Ideal: the KEM, signatures, the engine of a key generation, the coin, the sessions of Table C and the application that judges the count of Table E.
# The key shows if the linear forms in the view of the adversary fix all its values. It is lost if no set of honest holders gives it, or if the shares are gone.
from functools import partial as P

import enrol_toy as enrol
from _inputs_kit import controls
from _plain_pads_terms import *

FULL = (((enrol.q, 11, 7),), 256, 165, 3072, 586)


def honest(net, start=True, spec=SMALL, **form):
    """Two moves, with a dropped naming, false offsets and a false complaint. Two places are corrupt in each of the first two committees, and none in the third."""
    g = G(net, N=3 if form.get("zero") else 4, bad=(2, 3), spec=spec, start=start, **form)
    ok = start or g.generate()
    ps = g.cands(bad=(1, 2))
    g.drop(ps, 1, [1, 2])
    ok = ok and g.move(ps, 2) and g.fixed() == 0
    g.old[1].lie, g.old[2].lie = dict(prove=cheat("plain")), dict(open={4})
    return ok and g.move(g.cands(5, orders=(3,)), 3, T=4) and g.whole() and g.fixed() == 0


def no_post(net):
    """An entry with no post, whose place then has no keys, and a reader that starts late."""
    g = G(net, bad=(4,))
    g.move(g.cands(3, bad=(1,)) + [None])
    late = g.make("r", False).start(K=g.K, name=g.past["name"], items=[x for x in g.board if x["kind"] == "approve"])
    return late and g.move(g.cands(orders=(2,)), 2) and g.whole() and g.fixed() == 0


def at_degree(net):
    g = keyed(net, 1, N=6, T=5, D=3, bad=(1, 2))
    g.move(g.cands(bad=(1,)), T=3, D=2)
    [g.post(p.greet()) for p in g.old.values()]
    tags = {k: p.tag(view=g.board, members=[2, 3, 4], sid=b"s") for k, p in g.old.items() if k > 1}
    return g.whole() and not loaded(g) and g.fixed() == 0 and g.old[2].echo(view=g.board, members=[2, 3, 4], sid=b"s", tags={k: tags[k][2] for k in (3, 4)})


def sleeper(net):
    """One post serves three terms, and a deal of the second term is lost once."""
    g, ps = first_term(net, (3, 4), (2, 3))
    first, qs = g.past, g.cands(3, bad=(1,), orders=(3, 4)) + [ps[3]]
    g.approve(g.desc(3, qs))
    g.deals([1], final=False)
    closed = all(not d["head"]["O"] for d in g.deals())
    g.turn(qs, asleep=(4,))
    second, rs = g.past, g.cands(3, bad=(2,), orders=(4,)) + [ps[3]]
    g.approve(g.desc(4, rs))
    closed = closed and all(not d["head"]["O"] for d in g.deals())
    g.turn(rs, asleep=(4,))
    [g.wake(ps[3], src=src) for src in (first, second)]
    g.old[4] = g.wake(ps[3], src=g.past)
    return closed and g.whole() and g.fixed() == 0


def full(check, start):
    """A true ML-DSA-65 key at the parameters of section 9."""
    net = World(5)
    net.forms_on, rho = False, net.rng.bytes(32)
    A, s = enrol.F.expand_a(rho), net.rng.integers(-4, 5, (11, 256))
    t1, t0 = enrol.F.power2round((enrol.F.intt(enrol.F.mat(A, enrol.F.ntt(s[:5]))) + s[5:]) % enrol.q)
    pk, g = enrol.F.pk_encode(rho, t1), G(net, bad=(1,), spec=FULL, key=[val(s, enrol.q)], start=start)
    ok = start or g.generate()
    ps = g.cands()
    g.drop(ps, 1, [1, 2])
    g.old[1].lie = dict(prove=cheat("plain"))
    ok = ok and bool(g.move(ps, 2)) and g.whole()
    g.move(g.cands(5, orders=(3,)), 3, T=4)
    sets = list(combinations(g.points(), 4))
    good = sum(enrol.stock_verify(pk, enrol.sign(A, pk, rebuild(g.points(), S)[0].x, t0, b"moved twice"), b"moved twice") for S in sets)
    check("full size, first record %s, 3 of 4 to 3 of 4 to 4 of 5: a stock verifier accepts %d of %d signatures" % ("from a dealer" if start else "after a key generation", good, len(sets)), ok and good == len(sets) == 5)


TABLE = [
    # Table A
    ("fresh keys for a place", "fresh keys: the key, from a read of the new place", [fresh_keys]),
    ("sizes of a committee", "T at most N: the key was lost", [too_few]),
    ("lengths of keys", "lengths of keys: the key", [P(told, how="lengths")]),
    ("hash of K is formed", "the hash of K is formed: the key", [P(told, how="hash")]),
    ("sizes at the first record, sizes at enrolment, sizes of the code", "sizes of the code, at each of three steps: the key", [thin]),
    ("code from the store, sizes at enrolment, sizes of the code", "code from the store, with its sizes: the key", [other_code]),
    ("part of the stream", "each field reads its own part of a stream: the key", [one_stream]),
    ("fresh bytes for each first tree", "fresh bytes for each first tree: the key", [one_secret]),
    ("link of its dealer", "the link of its dealer: the true record was barred", [P(second_record, how="first")]),
    ("one sharing for a place", "one sharing for a place: the key", [P(second_record, how="again")]),
    ("one sharing for a place, link of its dealer", "the same with the link, from a second dealer: the key", [P(second_record, how="stranger")]),
    ("record hashes at take, record hashes at the reader", "a record hashes to its name, at take and at the reader: the key was lost", [false_record]),
    ("record hashes at take", "the same at take alone: no output ended", [P(false_record, stuck=True)]),
    ("record hashes at the reader", "the same at the reader alone: the key was lost", [false_source]),
    ("both own keys", "both own keys: the key", [other_key]),
    ("word of the dealer", "a first holder waits for the word that ends the hand-over: the key", [other_key]),
    ("link of its dealer, own entry fits", "the link and the own entry: a false share was stored", [damaged]),
    ("coin or chains", "the coin or chains, and not both: no output ended", [both_forms]),
    ("a place commits once", "a place commits once: the key", [P(again, how="nu"), overlap, P(again, how="ident")]),
    ("one list", "one list: a sum on the key", [P(lists, how="twice")]),
    ("signatures of all places", "signatures of all places: a sum on the key", [P(lists, how="split")]),
    ("y(0) under the noted list", "y(0) under the noted list: a sum on the key", [P(lists, how="zero")]),
    ("point zero", "y(0) at N = T: the key was lost", [P(false_first, how="zero")]),
    ("y(0) from its engine", "y(0) from its engine: the key was lost", [P(false_first, how="told")]),
    ("posts of y are signed", "posts of y are signed: a junk post ended the run", [junk_y]),
    ("posts of all places", "posts of all places: the key was lost", [P(false_first, how="missing")]),
    ("proofs of y", "proofs of y: the key was lost", [P(false_first, how="proof")]),
    ("degree of y", "degree of y: the key was lost", [P(false_first, how="degree")]),
    ("wait for the end", "wait for the end: the key was lost", [P(unended, how="acted")]),
    ("the board keeps the words", "the board keeps the words: the key was lost", [P(left_out, how="dropped"), P(left_out, how="stored")]),
    ("a stored place erases at the output, the board keeps the words", "a stored place erases at the output, and the board keeps the words: the key, from one late read", [never_ended]),
    ("posts of y from a view, wait for the end", "posts of y from a view, and the end: the key was lost", [split]),
    ("the first verdict stands", "the first verdict stands: the key was lost", [P(unended, how="after")]),
    ("erase on the word dropped", "erase on the word dropped: the key of the dropped run, from one late read", [P(unended, how="before")]),
    # Table B
    ("coins name j", "coins name j: the key", [coins]),
    ("label holds the number", "the label holds the order number: the key", [P(dropped, new=(1, 3))]),
    ("label holds the signing key, label holds the KEM key", "the label holds both keys: the key", [P(copied, how="both"), P(copied, how="both", N=7, T=5, a=2, b=3, bad=(1, 4, 5))]),
    ("label holds the signing key, no key twice", "the signing key in the label, and distinct keys: the key", [P(copied, how="vk")]),
    ("candidate stores first", "a candidate stores first: a named place has no share", [unstored]),
    ("one post on a new place", "one post, on a new place: named places have no share, or the key", [posts_twice, two_roles]),
    ("lengths in a post", "lengths in a post: the key cannot move again", [short_key]),
    ("sizes of a description", "T' at most N': the key was lost", [too_high]),
    ("few entries with no post, refusal at a full open set", "few entries with no post, and the refusal at T': the key", [no_posts]),
    ("refusal at a full open set", "the refusal at T', in the form with chains: no output ended", [all_listed]),
    ("named posts are kept", "kept posts: the key", [P(late_post, how="number"), P(late_post, how="code")]),
    ("named posts are kept, no timeout on a post", "kept posts, and no timeout: the key", [withheld]),
    ("no key twice", "no key twice: the key", [P(copied, how="same"), P(copied, how="same", bad=(3, 4))]),
    ("post is signed", "a post is signed: the key", [P(copied, how="unsigned")]),
    ("post states K", "a post states K: the key", [P(told, how="K")]),
    ("few empty entries, post states K", "few empty entries in a post, and a post states K: the key", [empty_K]),
    ("post states form and code", "a post states the code: the key", [P(told, how="code")]),
    ("post lists the number", "a post lists the number: the key", [P(told, how="number")]),
    ("above its last approval", "above its last approval: two descriptions were approved under one number", [two_namings]),
    ("an approval is repeated", "an approval is repeated: no description was approved", [lost_approval]),
    ("approvals of T places", "approvals of T places: the key", [P(unfit, how="few")]),
    ("distinct approvals", "distinct approvals: the key", [P(unfit, how="twice")]),
    ("approval is signed", "signed approvals: the key", [P(unfit, how="forged")]),
    ("above the note", "above the note, at an equal number: the key, or no output ended", [P(asked_twice, how="key"), P(asked_twice, how="stall")]),
    ("above the note, last deal stands", "above the note, at a lower number, and the last deal stands: the key", [P(fork, how="lower")]),
    ("last deal stands", "the last deal stands: no output ended", [lost_deal]),
    ("note before the deal", "the note comes first: the key", [P(fork, how="crash")]),
    ("repeat from the note", "a repeat from the note: no output ended", [lost_deal]),
    ("repeat from the note, noted hash of the header", "a repeat from the note, and its hash: the key", [P(fork, how="again")]),
    ("later deals point back", "later deals point back: the key", [dropped]),
    ("successor label holds the number", "the label of a successor holds the number: the key", [P(dropped, times=3)]),
    ("mask label holds the statement", "the label of a mask holds the statement: the key", [P(dropped, times=3, new=(1, 4))]),
    ("header is signed", "a header is signed: no output ended", [P(junk, how="head")]),
    ("rest has its hash", "the rest has its hash: no output ended", [P(junk, how="rest")]),
    ("one slot", "one slot: the key was lost", [two_deals]),
    ("earlier deal stands", "the earlier deal stands: the key was lost", [P(later, how="invalid")]),
    ("earlier deal is its own", "the earlier deal is its own: the key was lost", [P(later, how="other")]),
    ("own roots are formed", "own roots are formed: the key was lost", [P(false_deal, how="entry")]),
    ("offset zero in later deals", "offset zero in later deals: no output ended", [stalled]),
    ("rows of the share are formed", "the rows of the share are formed: the key was lost", [nu_rows]),
    ("empty entries are open", "empty entries are open: the key was lost", [P(false_deal, how="empty")]),
    ("one offset for each place", "one offset for each place: the key was lost", [P(false_deal, how="count")]),
    ("weights read the mask", "the weights read the root of M: the key was lost", [P(false_deal, how="mask")]),
    ("weights read offsets, mask label holds the statement", "weights and mask label read the offsets: the key was lost", [P(false_deal, how="offsets")]),
    ("weights read the description, mask label holds the statement", "the same for the description: the key was lost", [built_ahead]),
    ("weights read the successor, mask label holds the statement", "the same for the successor: the key was lost", [P(later, how="successor")]),
    ("columns read U", "J reads U: the key was lost", [P(false_deal, how="U")]),
    ("columns are formed", "J is formed: the key was lost", [P(false_deal, how="J")]),
    ("degree of U", "the degree of U: the key was lost", [P(false_deal, how="degree")]),
    ("columns under roots", "columns under their roots: the key was lost", [P(false_deal, how="columns")]),
    ("mask under its root", "M under its root: the key was lost", [P(false_deal, how="plain")]),
    ("mask formed in each field", "M is formed in each field: the key was lost", [P(false_deal, how="field")]),
    ("only the live one ends", "only the live description ends: the key was lost", [revived]),
    ("record of the output is formed", "the record of the output is formed: a false share was stored", [given]),
    ("claim skips open pairs", "a claim skips open pairs: a false share was stored", [complaint]),
    ("claim consumes the candidate", "a claim consumes the candidate: the key", [second_claim, P(late_read, who="new")]),
    ("coin seed goes", "the coin seed goes: the key, from one late read", [P(late_read, who="coins"), P(late_read, who="new")]),
    ("a candidate that is left out erases", "a candidate that is left out erases: the key, from one late read", [P(late_read, who="left"), P(after_term, how="left")]),
    ("erase the KEM key", "the KEM key goes: the key, from one late read", [P(late_read, who="old")]),
    ("erase the seed", "the seed goes: the key, from one late read of a place that dealt twice, or once after a key generation", [P(late_read, who="old", times=2), P(late_read, who="old", start=False)]),
    ("erase the secrets", "secrets go: the key, from one late read", [P(late_read, who="old")]),
    ("erase nu", "nu goes: a sum on the key, from one late read", [late_nu]),
    ("erasure waits for the output", "erasure waits for the output: the key was lost", [P(early, how="dropped")]),
    ("holder reads on its K", "a holder reads on its own K: the key was lost", [P(early, how="made")]),
    ("candidate reads on its K", "a candidate reads on its own K: a named place has no share", [made_up]),
    ("name from T places", "a name from T places: a false name was taken", [late_start]),
    # Tables C, D and E
    ("public data at a claim", "public data at a claim: a session loaded another key", [P(false_data, both=False)]),
    ("public data at an approval", "public data at an approval: no output ended", [false_hash]),
    ("public data at an approval, public data at a deal", "public data at approval and deal: a session loaded another key", [P(false_data, both=True)]),
    ("degree from the description", "the degree comes from the description: the key, or its loss", [P(degree, how="to"), P(degree, how="from")]),
    ("degree below the threshold", "f' + 1 at most T': the key, or its loss", [P(counts, how="low"), P(counts, how="high")]),
    ("approvals stay at T", "approvals stay at T: the key moved on f + 1 approvals", [P(degree, how="approvals")]),
    ("a key for each member", "a key for each member: a forged tag of an honest place passed", [late_peer]),
    ("a session reads the stored point", "a session reads the stored point: it loaded another key", [dealt_again]),
    ("degree of the session", "the degree of the session: the key", [high_degree]),
    ("the disk of the signer goes", "the disk of the signer goes: the key, from one late read", [storage]),
    ("coin after the slot", "the coin comes after the slot: the key was lost", [grind]),
    ("coin names the post", "the coin names the post: the key was lost", [coin_first]),
    ("second post holds openings", "a second post holds columns, salts and paths only: the key was lost", [late_U]),
    ("one answer to the coin", "one answer to the coin: the key", [two_coins]),
    ("a root for each number", "a root for each number: the key", [one_root]),
    ("word of the chain step", "the word of the chain step: the key", [heir]),
    ("rising numbers", "rising numbers: the key", [unsorted]),
    ("what stays with the record is tested", "older posts and the committee before K have their hashes and lengths: named places have no share", [P(blind, how=h) for h in ("older", "before", "bytes")]),
    ("older posts were named", "no other post counts as older: named places have no share", [P(blind, how="extra"), unposted, P(told_older, chain=False), P(told_older, chain=True)]),
    ("above the number of K", "above the number of K, in the form with chains: a named place has no share", [spent]),
    ("lists of all descriptions count", "the lists of all descriptions count: the key", [two_lists, pending]),
    ("slots that slept count", "slots that slept count: the key", [two_terms, own_slot]),
    ("slots held before count", "slots that a corrupt place held before count: the key", [held_before]),
    ("store each handed key", "an heir stores each handed key: the key", [unnamed]),
    ("erase without a key", "a leaver that lacks a key erases: the key, from one late read", [P(after_term, how="leaver")]),
    ("older posts were named, hand-overs hold each key", "older posts were named, and hand-overs hold each key: the key", [older]),
    ("hand-overs are kept", "hand-overs are kept: the key", [P(opened, how="held")]),
    ("hand-over is signed", "a hand-over is signed: the key", [P(opened, how="forged")]),
    ("hand-overs hold each key", "hand-overs hold each key: no output ended", [far_key]),
    ("hand-overs hold each key, slots that slept count", "the same with the slots that slept: the key", [P(third_term, how="silent"), above]),
    ("above the number of K, hand-overs hold each key, no deal on a passed root", "numbers above that of K, keys at or below them, and no deal on a passed root: the key", [P(opened, how="passed")]),
    ("hand on unread chains", "a leaver hands on unread chains: an honest slot fell silent", [P(third_term, how="unread")]),
    ("note holds the deal", "the note holds the deal: no output ended", [lost_repeat]),
    ("hand over at the output only", "hand over at the output only: the key", [early_hand]),
    ("hand over from past the last deal", "hand over from past the last deal: the key", [heir]),
    ("cover holds the post", "the cover of a handed key reads the hash of the post: the key", [one_cover]),
    ("word of the hand-over", "the word of the hand-over: the key, from one read of a living heir", [P(living, how="holder")]),
    ("leaver keeps the post only", "a leaver keeps the post only: the key, from one late read", [leaver]),
    ("a chained holder has enrolled", "a holder that a claim made does not enrol: the key", [holder_enrols]),
    ("claim moves the chains", "a claim moves the chains: the key, from one read of a living candidate", [P(living, how="candidate")]),
    ("claim moves the chains, claim takes the new K", "a claim moves the chains, and takes the new K: the key", [woken]),
    ("claim takes the new K", "a claim takes the new K: the key, from one late read", [P(after_term, how="left")]),
]

IDLE = [
    ("code from the store", "the code from the store alone", [other_code]),
    ("one sharing for a place", "one sharing for a place alone, from a second dealer", [P(second_record, how="stranger")]),
    ("link of its dealer", "the link alone, for a second record", [P(second_record, how="stranger")]),
    ("own entry fits", "the test of the own entry alone", [damaged]),
    ("own root in the list", "the own root in the list", [stolen_y]),
    ("posts of y from a view", "posts of y from a view alone", [split]),
    ("a stored place erases at the output", "erasure of a stored place at the output alone", [never_ended]),
    ("few empty entries", "few empty entries in a post alone", [empty_K]),
    ("label holds the KEM key", "the KEM key in the label alone", [P(copied, how="both")]),
    ("label holds the signing key", "the signing key in the label alone", [P(copied, how="both"), P(copied, how="vk")]),
    ("label holds the signing key, label holds the KEM key", "both keys in the label, at other places (a sum counts)", [P(copied, how="both", bad=(4,), count=True), P(copied, how="both", a=3, b=4, bad=(1,), count=True), P(copied, how="both", N=7, T=5, a=2, b=3, bad=(1, 4, 6), count=True)]),
    ("few entries with no post", "few entries with no post alone", [no_posts]),
    ("no timeout on a post", "no timeout alone", [withheld]),
    ("noted hash of the header", "the noted hash alone", [P(fork, how="again")]),
    ("own trees give the roots", "own trees give the roots", [other_code, wrong_tree]),
    ("earlier deal is lower", "a lower number of the earlier deal", [higher]),
    ("small open set at Verify", "the size of the open set at Verify", [all_open]),
    ("weights read offsets", "offsets in the weights alone", [P(false_deal, how="offsets")]),
    ("weights read the description", "the description in the weights alone", [built_ahead]),
    ("weights read the successor", "the successor in the weights alone", [P(later, how="successor")]),
    ("public data at a deal", "public data at a deal alone", [P(false_data, both=True)]),
    ("no deal on a passed root", "no deal on a passed root alone", [P(opened, how="passed")]),
    ("cover holds the name", "the name in the cover", [heir_pad, one_cover, P(living, how="holder")]),
]

# Rows whose gain comes from further openings of a tree, or from a mask that serves again. Each play gives the number of sums on the key that the view fixes.
COUNTS = [
    ("a place commits once", "a place commits once, under one identifier, after a deal of one or two honest places", [P(again, how="ident", by=b) for b in ((1,), (1, 2))]),
    ("above the note", "above the note, at an equal number, after a deal of one or two honest new places", [P(asked_twice, how="key", by=b) for b in ((3,), (3, 4))]),
    ("later deals point back", "later deals point back, after two deals of one or two places", [P(dropped, by=b) for b in ((1,), (1, 2))]),
    ("successor label holds the number", "the label of a successor, after two, three or four deals of one place, or four of two places", [P(dropped, times=t, by=(1,)) for t in (1, 2, 3)] + [P(dropped, times=3)]),
    ("mask label holds the statement", "the label of a mask, after two, three or four deals of two places, beside two corrupt candidates", [P(dropped, times=t, new=(1, 4)) for t in (1, 2, 3)]),
    ("claim consumes the candidate", "one claim, after one to four deals", [P(second_claim, times=t) for t in (1, 2, 3, 4)]),
    ("erase the seed", "the seed, after one or two deals from the record of a dealer", [P(late_read, who="old", times=t) for t in (1, 2)]),
    ("one answer to the coin", "one answer, after one to three answers", [P(two_coins, times=t) for t in (1, 2, 3)]),
    ("claim moves the chains, claim takes the new K", "a claim moves the chains and takes the new K, after one to four deals", [P(woken, times=t) for t in (1, 2, 3, 4)]),
]


def main():
    bad = []

    def check(text, ok):
        print("pass" if ok else "FAIL", text, flush=True)
        bad.extend([text] * (not ok))
    runs = [honest, P(honest, coin=True), P(honest, spec=TWO), P(honest, start=False), P(honest, start=False, zero=True), P(honest, chain=True), no_post, at_degree, sleeper]
    controls(check, TABLE, IDLE, runs, World)
    print("rows with a play: %d, plays: %d, rows with no play found: %d" % (len(TABLE), sum(len(r[2]) for r in TABLE), len(IDLE)))
    size = SMALL[0][0][1] * SMALL[1]
    for rules, text, plays in COUNTS:
        got, kept = [p(World(0, rules.split(", ")), count=True) for p in plays], plays[-1](World(0), count=True)
        check("sums on a key of %d values without %s: %s, and %d under the rule" % (size, text, ", ".join(map(str, got)), kept), got[-1] == size and kept == 0)
    check("outside the premises, a false output was taken: candidates that are told a weak code, and two cheaters at 3 of 4 with no y(0), but not with it", weak_code(World(1)) and two_shift(World(1)) and not two_shift(World(1), True))
    full(check, True)
    full(check, False)
    assert not bad, bad


if __name__ == "__main__":
    main()
