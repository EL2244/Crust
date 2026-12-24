"""The engine over modules and Glaze on it (proofs/moulin-engine-modules.md, proofs/glaze-modules.md): parties that take messages, and plays for most tested rows of the tables of inputs.

Run:  python3 modules_inputs.py   (about four minutes)

True size: degree 256, primes, moduli, gaps, cuts, widths, bounds, chains and challenges. Scaled: see the first lines of the output, _modules_engine.py and _modules_glaze.py.
Ideal: pair keys and signatures. SHAKE-256 on Python values stands for each hash, tag and stream. No signing key enters, and no play attacks the lattice problems, which are easy at these ranks.
A row begins with its reach. key: the adversary knows the values E that the program of a passing run leaves on shares, or those that a pool takes. false: a false opened value passes. unread: a run passes that the reader of
Definition 1M does not read as good. leak: a value that the proof hides shows in a run that passes. premise: honest parties run outside the premise of the theorem, and no gain is tested.
"""
import os
import sys

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
from collections import Counter

from _inputs_kit import controls
from _modules_plays import *

E1, E0 = ("e1", (0, 0)), ("e0", (0, K - 1))
TABLE = [
    ("string formed", "key: vectors A from the coordinator", [told_string]),
    ("names of matrices", "leak: ca, cb and cm on one name show a mask ym", [one_name]),
    ("sample numbers", "key: both pieces of a ciphertext on one vector", [pieces]),
    ("stride", "premise: rows of an honest V among those with trapdoors", [lambda net: shared_rows(session(net, Adv()))]),
    ("index", "unread: matrices V by rank", [lambda net: unread(session(net, Adv(), (1, 3), (3,)))]),
    ("seed", "unread: a seed from the coordinator", [told_seed]),
    ("names of draws", "leak: masks of tk and uk on one name show tk - uk", [one_mask]),
    ("places of hw", "key: both pieces of a pair under one mask hw", [product_masks]),
    ("E2 phases", "unread: a phase of 2^66, inside the width", [spike("nz", (0, 0), 2**66, unread)]),
    ("E2 rows", "unread: an entry of e1 inside the width", [spike("e1", (0, 0, 0), 3 * 2**21, unread)]),
    ("E2 columns", "unread: an entry of e0 inside the width", [spike("e0", (0, 0, 0), 3 * 2**21, unread)]),
    ("E2 sk", "unread: a wave at one root in sk, in runs that start until a challenge leaves it short", [tone]),
    ("E2 sk, E5 Uc digits", "unread: an entry of 2^20 in sk", [spike("sk", (0, 0), 2**20, unread)]),
    ("E2 rows, width rows", "key: an entry of 2^44 in e1, with its true projection", [long_error(*E1, key)]),
    ("E2 columns, width columns", "leak: an entry of 2^44 in e0 shows a column of uk", [long_error(*E0, column)]),
    ("E2 sk, width sk", "unread: halves in sk", [half_sk]),
    ("E2 wk, width wk", "unread: halves in wk", [half("wk", (0, 0))]),
    ("E2 e6, width e6", "unread: halves in e6", [half("e6", (0, 0))]),
    ("E2 slices, width slices", "unread: halves in e3", [half("e3", 0)]),
    ("columns cover", "leak: an entry of 2^44 in a column that no block holds", [long_error(*E0, column)]),
    ("rows cover", "key: an entry of 2^44 in a row that no block holds", [long_error(*E1, key)]),
    ("weights by list", "unread: the projection of a long entry moves to another list", [moved]),
    ("claims read the last list", "unread: halves in e3, with claims 8 to 11 on list 3", [half("e3", 0, (8,))]),
    ("E5 claims", "false: claims fitted to a false opening", [lie(claims=fit_claims)]),
    ("E6 Q1", "unread: a phase of 2^72 under a short projection", [spike("nz", (0, 0), 2**72, unread, (0,))]),
    ("E6 Q2", "key: an entry of 2^44 in e1 under a short projection", [long_error(*E1, key, (5,))]),
    ("E6 Q3", "unread: halves in e3 under a short projection", [half("e3", 0, (8,))]),
    ("E7 sum", "false: a false opening", [lie()]),
    ("toss 1 waits", "key: the mask ym fitted to the projection of a long entry", [long_error(*E1, key, early=5)]),
    ("toss 2 waits", "false: masks of lanes fitted to a false opening, or four sums moved inside the kernel of the lanes", [lie(draws=fit_masks), last_sum]),
    ("toss 3 waits", "false: first moves fitted to the challenge", [lie(claims=fit_claims)]),
    ("own commitments, own opening", "false: the honest commitment to toss 3 and its opening are replaced", [swapped("commitment", "opening")]),
    ("own commitments", "unread: the second part of the honest commitment is changed, so the run is not whole", [bent_commitment]),
    ("own Ua", "unread: the honest Ua is raised by 1, so the run is not whole", [bent_ua]),
    ("own Ua, own first move, own response", "key: a ghost takes the place of the honest party in all sums", [ghost()]),
    ("echo, last echo", "premise: one honest party passes beside one that failed on another view", [split_view]),
    ("last echo", "premise: one honest party passes beside one that failed Check", [last_echo]),
    ("C7", "premise: a value outside its range, on a source that the judge sets to zero", [zero_piece]),
    ("closes", "key: JointKey on two replies", [twice]),
    ("form in committee", "premise: the task names another form", [asked(lambda net, ps: ps[1].ran == [(2, 3)] and batch(net, ps).ok, high=3)]),
    ("form at resharing", "premise: a move to a committee on another form", [asked(lambda net, ps: True, 3, kind=3, count=0)]),
    ("byte listed", "premise: a byte that joins blocks to the short constants", [asked(tight, byte=(5, 4), kind=5, count=512)]),
    ("kind", "premise: a batch of another kind, or a block under the short constants", [asked(lambda net, ps: True, kind=4), asked(tight, kind=5, count=512)]),
    ("size of the set", "premise: more signers than the key set serves", [asked(lambda net, ps: True, byte=(3, 5), kind=5, count=512, S=[1, 2, 3])]),
    ("count of attempts", "key: a batch whose samples wrap, for the 256 of 768 attempts whose source meets their mask", [asked(lambda net, ps: wrapped_once(batch(net, ps)), count=768)]),
    ("form in deal stream", "premise: one seed under two forms gives one key", [one_seed]),
    ("one form in all entries", "premise: a deal with two forms", [dealer(lambda net: len(forms(dealt(net, {1: "short", 2: "long"}, corrupt=())[0])) == 2)]),
    ("form in tag", "premise: a relay changes the form of one entry", [flipped(ROW)]),
    ("form in tag, form in digest of entry", "premise: the same on a centred row", [flipped(dict(ROW, centred=True))]),
    ("form in description", "premise: two forms in key generation, or at a recovery", [two_told("short", "long", "long"), recovered]),
    ("description has a form", "premise: hosts fall back on two defaults", [two_told(None, None, None)]),
    ("pid and gid", "premise: a recovery of another run's key", [other_run]),
    ("one record, taking ends coins", "key: beside a chosen source, known coins of a corrupt listed dealer serve the generated key whose name it copies", [false_deal]),
    ("one record", "premise: the deal of such a dealer takes the place of a generated key", [late_deal]),
    ("list of rows", "premise: a list of rows in the eight steps", [listed]),
    ("form stays", "premise: a host changes the form of a key", [both_forms(True)]),
    ("form from the key", "premise: the coordinator names the form", [both_forms(False)]),
    ("constants by form", "premise: a long pool under the short constants", [narrow]),
    ("N bound", "premise: two parties on one matrix V", [dealer(ninth)]),
    ("caps", "key: a pool whose samples wrap", [over(24)]),
    ("count formed, caps", "key: the same, on a count of attempts from the coordinator", [over(4, 1536)]),
    ("count kept", "key: a chosen source repeats a start after a restart", [again]),
    ("count kept, pad count", "leak: beside a second honest party, a repeated start shows entries of sk", [pad_replay]),
    ("coins used up", "premise: the first step of a pool takes one set of coins twice", [coins_twice]),
    ("coins formed", "key: a pool takes coins from the coordinator", [handed_coins]),
    ("coins name", "premise: coins of a short key serve a long one", [other_key]),
]
IDLE = [
    ("places of noise", "places of noise (differences of two pieces)", [pieces]),
    ("places of pm", "places of pm (the play on hw, which reads values modulo P only)", [product_masks]),
    ("pad count", "the pad on all of Ko (a shifted Kb for one of two honest parties; replayed nonces)", [split_key, pad_replay]),
    (", ".join("width " + k for k in sorted(set(KINDS)) + ["others"]), "widths alone (long and half entries with true projections)", [long_error(*E1, either), half("wk", (0, 0))]),
    ("E1 ms", "E1 on ms (a long lk)", [in_key("lk", point(2**50))]),
    ("E1 mr", "E1 on mr (a long fk; halves in lk)", [in_key("fk", point(2**53)), in_key("lk", HALF)]),
    ("E2 wk", "E2 on wk alone (a long entry inside the width)", [spike("wk", (0, 0, 0), 2**20)]),
    ("E2 e6", "E2 on e6 alone (the same)", [spike("e6", (0, 0, 0), 2**25)]),
    ("E2 slices", "E2 on the slices alone (the same)", [spike("e3", (0, 0), 2**21)]),
    ("own nonce", "the own nonce (the nonces of an earlier session)", [old_nonces]),
    ("own opening", "the own opening alone (replaced with or without the commitment)", [swapped("commitment", "opening"), swapped("opening")]),
    ("own first move", "the own first move alone (the ghost, with the other two entries true; a shift by 1)", [ghost("Ua", "ark"), bent_move]),
    ("own response", "the own response alone (the ghost, with the other two entries true)", [ghost("Ua", "fUa")]),
    ("own E2, E3, E4, own E5", "the tests on own values (long values that E2 admits)", [edge]),
    ("E5 Ua", "E5 on Ua (any Ua)", [other_ua]),
    ("E5 Ub", "E5 on Ub (a long e3)", [spike("e3", (0, 0), 2**18)]),
    ("E5 Uc digits", "E5 on the digits of Uc (a long tk)", [spike("tk", (0, 0, 0), 2**17)]),
    ("E5 Uc error", "E5 on the error of Uc (a long e6)", [spike("e6", (0, 0, 0), 2**22)]),
    ("E5 Ca", "E5 on Ca (a long e4)", [spike("e4", (0, 0), 2**30)]),
    ("E5 Cb", "E5 on Cb (a long e5)", [spike("e5", (0, 0), 2**30)]),
    ("E5 Ko lk", "E5 on lk (a long lk)", [in_key("lk", point(2**50))]),
    ("E5 Ko error", "E5 on the error of Ko (a long fk)", [in_key("fk", point(2**53))]),
    ("E1 ms, E5 Ko lk", "both bounds on lk", [in_key("lk", point(2**50))]),
    ("E1 mr, E5 Ko error", "both bounds on fk", [in_key("fk", point(2**53)), in_key("lk", HALF)]),
    ("E7 bound", "the bound of E7 (masks of lanes near half the modulus)", [lie(draws=far_mask)]),
    ("form in digest of entry", "the form in the digest alone", [flipped(dict(ROW, centred=True))]),
    ("form in task", "the form in the name of the task", [other_task]),
    ("blocks under the width", "the bound on blocks", [many_blocks]),
    ("count formed", "the formed count alone (a count past the caps, or inside them)", [over(4, 1536), longer]),
]
HONEST = [honest("short", 256), honest("long", 512), honest_pool("short", 4), honest_pool("long", 8, dict(BIG, centred=True)), honest_keys,
          asked(lambda net, ps: batch(net, ps).ok, corrupt=()), asked(lambda net, ps: True, 5, kind=3, count=0),
          asked(lambda net, ps: batch(net, ps).ok, corrupt=(), byte=(3, 4), kind=5, count=512)]

if __name__ == "__main__":
    bad = []

    def check(text, ok):
        print("ok   " if ok else "FAIL ", text, flush=True)
        bad.extend([] if ok else [text])
    print("scaled: ranks 4 and 2, 512 slots, nine lists, 16 numbers of samples, 64 rows of V, caps of 5 and 7 ciphertexts, 8 parties, 63 blocks; lengths are read at the size of the set")
    only = sys.argv[1:]
    pick = lambda rows: [r for r in rows if not only or r[0] in only]
    controls(check, pick(TABLE), pick(IDLE), HONEST if not only else (), World)
    run = lambda play, drop, seed=0: bool(play(World(seed, drop)))
    joined = [(p, set(r.split(", ")) - {kept}) for r, _, ps in pick(TABLE) if ", " in r for p in ps for kept in r.split(", ")]
    check("rows that join rules: the play works in %d of %d runs that keep one of the rules" % (n := sum(run(*x) for x in joined), len(joined)), n == 0)
    if not only:
        own = dict(Ua="own Ua", fUa="own first move", ark="own response")
        ghosts = [(ghost(k), set(own.values()) - {r}) for k, r in own.items()] + [(ghost(*own), ())]
        check("the ghost beside true entries in the fields whose test is kept: %d of %d" % (n := sum(run(*x) for x in ghosts), len(ghosts)), n == 0)
        good = lambda s: s.ok and bool(s.reader()) and all_true(s)
        for rule, text, play in (("own first move", "a shift of the first move of Ua by 1 passes, and the run is good with true values", lambda net: bent_move(net, good)),
                                 ("own nonce", "two runs pass on one sid", lambda net: old_nonces(net, True)),
                                 ("count formed", "512 attempts pass where 256 were approved", lambda net: longer(net, lambda s: good(s) and s.honest[0].lay.count == 512)),
                                 ("count formed", "256 attempts pass where 512 were approved", lambda net: longer(net, lambda s: good(s) and s.honest[0].lay.count == 256, 8, 256))):
            check("with %s dropped, and not under the rule: %s" % (rule, text), run(play, [rule]) and not run(play, ()))
        print("challenges under which the wave passes E5 on the digits, for lengths at the size of the set: one in %.0f at two signers; at rank 64 one in %.0f at two signers and one in %.0f at 128"
              % (round(tone_share(4, 2, 17200, 400000), -1), tone_share(64, 2, 4300, 40000), tone_share(64, 128, 275200, 40000)))
    reach = Counter(t.split(":")[0] for _, t, _ in TABLE)
    print("%d rows that work (%s), on %d rules, and %d idle rows" % (len(TABLE), ", ".join("%s %d" % x for x in sorted(reach.items())), len({x for r in TABLE + IDLE for x in r[0].split(", ")}), len(IDLE)))
    sys.exit(1 if bad else 0)
