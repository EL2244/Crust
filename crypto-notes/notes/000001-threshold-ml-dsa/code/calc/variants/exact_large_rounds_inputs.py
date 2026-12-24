"""Yedoma for large groups in fewer rounds, on messages (proofs/exact-large-rounds.md, Tables A to C): honest runs for OpenSSL's verifier, and one play for each test.

Run: python3 exact_large_rounds_inputs.py        (about three minutes)
Five holders, one corrupt beside the coordinator, on wires with two slots and four lanes. Each play fails under all rules and works with the rule of its row dropped.
"""
import os
import sys

os.environ["OPENBLAS_NUM_THREADS"] = "1"
from _exact_large_rounds_inputs_plays import *

done = []
def say(text, good): done.append(bool(good)); print("ok  " if good else "FAIL", text, flush=True)


HONEST = (honest(4, 4, 5, (2, 2), E=2, **FULL, **RIDE), honest(5, 4, 5, (2, 2), E=3, joint=True, **LANES, **RIDE), honest(3, 5, 5, (3, 3), joint=True, **FULL), honest(3, 7, 7, (2, 2), ride=True, **HALF),
          honest(3, 7, 7, (3, 3), turn="wKF", hot="w"), honest(3, 8, 8, (4, 4), hot="w"), honest(2, 7, 7, (4, 4), hot="w", level="ride", cap=2), honest(2, 10, 10, (4, 6), **STAGED),
          honest(2, 9, 9, (3, 5), turn="w", **STAGED), honest(2, 9, 9, (3, 5), turn="wKF", **STAGED), honest(3, 7, 7, (3, 5), **STAGED, **FULL), honest(3, 4, 5, (2, 2), form="bare", E=1, **LANES, **RIDE),
          honest(4, 4, 5, (3, 3), E=4, T=5, **FULL), resumed, dropped, counted)
ONE, TWICE = dict(rot=((1,),), pan=((1, 4, 5),)), dict(rot=((1, 1),), pan=((1, 4, 5),))
TABLE = (
    ("ride chain", "ride asks for chain: w1 opens, and the attempt signs another message", [ride_chain]),
    ("staged chain", "no chain in the staged form: with ride, the same", [plain_ride]),
    ("carried", "K is carried in two forms only: its marks show, and it serves again", [lambda n: state_K(n, form="bare", carry=True)]),
    ("staged lazy", "E = 0 in the staged form: two low parts open under one gate", [lambda n: two_lows(n, E=2, **STAGED, **FULL)]),
    ("staged level", "the staged level follows the pick: a shift in the kernel of the weights releases a refused z", [in_kernel(level="ride", cap=2, **STAGED)]),
    ("eager", "no eager position with no full turn, also among 3f + 1: a true pass is not signed", [stalls(E=1, **HALF)]),
    ("tables", "(B2) under wrap and reverse locks: the same", [stalls(turn="wKF")]), ("Fetch first", "Fetch before Shift: the same", [stalls(hot="w", early=True)]),
    ("size of a set", "f + 1 keepers in a set: V opens on a refused attempt", [low_opens(keep=(1,), **ONE, **FULL)]), ("distinct keepers", "distinct keepers: the same", [low_opens(keep=(1, 1), **TWICE, **FULL)]),
    ("panel holds keepers", "the panel holds the keepers: the same", [low_opens(rot=((1, 2),), pan=((1, 4, 5),), **FULL)]),
    ("size of a panel", "f' + 1 members in a panel: a true pass is not signed", [stalls(rot=((1, 2),), pan=((1, 2),), **FULL)]), ("distinct panel", "distinct members: the same", [stalls(rot=((1, 2),), pan=((1, 2, 2),), **FULL)]),
    ("lanes full", "blinds in lanes need a full turn: the same", [stalls(lanes=True, turn="wKF", hot="w")]), ("joint full", "a joint lock needs a full turn: the same", [stalls(joint=True, **HALF)]),
    ("joint staged", "no joint lock in the staged form, where it can read w only: a shift of 500 releases a refused z", [moved(joint=True, **STAGED, **FULL)]),
    ("lock key, fresh bytes", "a secret lock key, and fresh bytes in the label: V opens on a refused attempt", [low_opens(1, no_secret)]),
    ("restart", "a restart drops all items: if they come back as stored at their pass, two releases on one nonce give s1", [restarted]),
    ("K goes", "a K that the profile does not carry goes with its attempt: its marks show, and it serves again", [lambda n: state_K(n, form="bare")]),
    ("F goes, F free", "F goes with its attempt, and a carried F is free: two releases on one F give two polynomials of s1", [lambda n: one_F(n, "closed")]),
    ("Verify", "the coordinator verifies: it outputs a triple that has no encoding", [noise]),
    ("form", "the form comes from the profile: two values of Shift on K differ by coefficients of (c - c')s1", [lambda n: mixed(n, STAGED | FULL, form=dict(form="bare"))]),
    ("rotation", "the keepers are a set of the rotation: if the request names the cheater alone, the marks of K show, and it serves again", [lambda n: state_K(n, keep=(1,))]),
    ("F free", "a carried F is free: two values of Shift on F differ by coefficients of (c - c')s1", [lambda n: one_F(n, "open")]), ("part once", "an F is named once: the same", [lambda n: one_F(n, "twice")]),
    ("K state", "a carried K does not wait: its marks show, and it serves again", [state_K]),
    ("part once, K bound", "a K is named once, and Shift needs K bound: its marks show in one attempt, and another signs on it", [lambda n: one_K(n, "twice")]),
    ("join closes, K bound", "Join closes the attempt, and Shift needs K bound: the same", [lambda n: one_K(n, "open")]),
    ("part kid", "K keeps its key: a refused z is released", [carried_wrong("kid")]),
    ("values of a part", "the values of a part from the record: on a right guess of a slot a refused z is released; a spoil shows a polynomial of s1", [carried_wrong("pay"), shown_S]),
    ("N with attempt", "the tables of K go with the attempt: a refused z is released", [carried_wrong("N")]),
    ("new mask", "a new mask for each attempt: two values of Shift on K differ by coefficients of (c - c')s1", [lambda n: mixed(n, FULL)]),
    ("F anew", "in lanes, the masks of F lie at the lane of the attempt: a reverse lock shows a key of chain in another lane", [lane]),
    ("masks of Fetch", "masks for Fetch on K go with the attempt: two replies differ by values of (c - c')s1", [fetched(STAGED), fetched(dict(hot="w")), fetched(dict(turn="w", **STAGED))]),
    ("a blind for each keeper", "a blind for each keeper: V opens on a refused attempt", [low_opens(1, product)]),
    ("a blind for each attempt", "a blind for each attempt: marks show that wrap keeps shut, and K serves again", [shared("attempt")]), ("a blind for each use", "a blind for each use: the same", [shared("use")]),
    ("a key for each use", "a key for each use: the key of chain frees K", [one_key]), ("a set for each attempt", "two sets of wires at one slot and lane: two low parts open under one gate", [one_set]),
    ("a blind for each gate", "a blind with equal slots serves one gate: too many hints are released", [gate_blind]), ("equal slots", "equal slots in the blind of lock 2: a true pass is not signed", [stalls(**FULL)]),
    ("rows of domains", "the rows of a domain: the cheater reads 26 bits of the tables in another lane", [domain]),
    ("x0 for each attempt", "a slot of x0 serves one attempt: two opened vectors give low digits of places of released attempts on a half turn, and whole places with no turn", [places("twice"), both_digits("twice")]),
    ("fail drops", "fail drops a carried K: a spoil and a release give three polynomials of s1", [spoiled]),
    ("record goes, not turned, second output, still passed", "the end of the record, one turn for a batch, no second output, and items still passed: w1 opens, and the attempt signs another message", [turns("later")]),
    ("turn marks, still passed", "the mark at Join, and items still passed: the same", [turns("both")]), ("not turned, still passed", "the test of this mark, and items still passed: the same", [turns("both")]),
    ("still passed", "a pass acts on items still passed, staged on a half turn for w: two releases on one K give three polynomials of s1", [late_pass]),
    ("layer of a turn", "a turn reads the layer of its output: a refused z is released", [turn_wrong("layer")]), ("name reads keepers", "the name of a batch reads the keepers: the same", [split_keepers]),
    ("a mask for each part", "masks for Fetch name their part: two replies differ by values of c s2 and c s1", [one_mask(dict(hot="w")), one_mask(STAGED)]),
    ("wires stay", "wires stay until the turn: a true pass is not signed", [last_in_lane]), ("constant in its lane", "in lanes, a constant lies in the lane of the attempt: the same", [stalls(**LANES)]),
    ("domains of tested wires", "in lanes, tested wires lie in the image of in: the same", [stalls(**LANES)]),
    ("turn kid", "a turn reads the key of its batches: a refused z is released", [turn_wrong("kid")]), ("turn wires", "a turn reads the wires of the record: the same, on a right guess of a slot", [turn_wrong("wires")]),
    ("named batches", "a pass acts on the named batches only: a true pass is not signed", [other_batch]),
    ("approved", "a member of S needs an approval: a message that nobody approved is signed", [lambda n: forged(n, "none")]), ("mu", "it forms mu itself: the same", [lambda n: forged(n, "mu")]),
    ("named once", "an attempt is named once: two values of Shift differ by coefficients of (c - c')s2 on w and of (c - c')s1 on K", [named_twice]),
    ("run kid", "all named attempts are of this key: V opens on an attempt of another key in a later block", [run_kid]),
    ("gate free", "the gate is free: two low parts open under one gate", [lambda n: same_gate(n, "spent")]), ("gate locks", "the request locks the gate: the same", [lambda n: same_gate(n, "lock")]),
    ("gate spent", "the first Shift spends the gate: the same", [lambda n: same_gate(n, "stop")]), ("close once, own gate", "a close acts once, and on its own lock: the same", [lambda n: same_gate(n, "close")]),
    ("same keepers", "one set of keepers in a run, if each position is shut by its own: the same", [two_sets]),
    ("keepers from the record", "keepers from the record: if the request names the cheater alone, the marks of K show, and it serves again", [lambda n: state_K(n, ask=dict(keep=(1,)))]),
    ("panel from the profile", "the panel from the profile: V opens on a refused attempt", [low_opens(ask=dict(panel=(1, 4, 5)))]),
    ("run wires", "wires, slots and lanes from the record: on a right guess of a slot a refused z is released; w1 of a neighbour in another lane or slot opens, and it signs another message", [run_wires("order"), run_wires("lane"), run_wires("slot")]),
    ("ready", "Top takes ready attempts: one whose Top has opened signs another message", [taken_again]),
    ("Top from S", "Top comes from S: helpers open w1 on a message that nobody approved", [helpers]),
    ("all send a ride, keepers send", "all M send a Top that rides, and keepers are among its senders: w1 opens, and the attempt signs another message", [ride("sign", S=(1, 4, 5))]),
    ("links of a ride", "its links: the same", [ride("sign")]),
    ("attempt waits", "an attempt that rides waits at keepers: the same", [ride("low")]), ("K waits", "K waits at keepers: its marks show, and it serves again", [state_K]),
    ("staged K spent", "staged, K is spent with its Shift: two values of Shift differ by coefficients of (c - c')s1", [staged_again]),
    ("form of values, range of Low", "residues under q, and the range of V: too many hints are released", [lambda n: hints_(n, "wide")]),
    ("form of values, range of Band", "residues under q, and the range of Band: the same", [lambda n: hints_(n, "wide band")]),
    ("count, count after Band", "both counts: the same", [lambda n: hints_(n, "sure")]), ("count after Band", "the count after Band: the same", [lambda n: hints_(n, "true")]),
    ("lock 2", "lock 2: the same", [lambda n: hints_(n, "low")]), ("lock 3", "lock 3: the same", [lambda n: hints_(n, "band")]),
    ("count", "the first count: Band opens on a pass that the count refuses", [lambda n: hints_(n, "opens")]),
    ("list of lock 3", "the list of lock 3: it confirms a right guess of the gate and not a wrong one", [guess]),
    ("current block", "a pick lies in the current block: two low parts open under one gate", [earlier]), ("one pick", "one pick in a run: the same", [second_pick]),
    ("links", "links of eager positions: the same", [lambda n: two_lows(n, E=2, **FULL)]), ("refused over the link", "the key of chain goes under refused: the same", [lambda n: two_lows(n, E=2, **LANES)]),
    ("Shift on all parts, lock 1 on all parts", "a pick needs Shift on all parts, and lock 1 reads all parts: an untested z is released", [untested]),
    ("lock 1 over Low", "lock 1 in the list of Low: V opens on a refused attempt, eager or on a false pick", [low_opens(1), low_opens(0)]),
    ("row of Mark", "the marks in lock 1: the same", [low_opens(0), low_opens(0, hot="w")]), ("row of Top", "the row of Top: V opens on a challenge that the coordinator chose", [false_top]),
    ("place of a key", "the place in the label of a key: wrap shows the key of the next lock 1, and V opens on a refused attempt", [one_label]),
    ("digest of a key, fresh bytes", "digest and fresh bytes in the label: an old key opens the joint lock, and a refused z is released", [old_key]),
    ("row of Shift", "the row of Shift: a shift of 500 releases a refused z", [moved(**FULL), moved(**HALF), moved(turn="w", **STAGED)]), ("row of Fetch", "the row of Fetch: the same", [moved("fetch", hot="w"), moved("fetch", turn="w", **STAGED)]),
    ("joint in the lists", "the joint lock in the lists: the same", [moved(chain=True, joint=True, **LANES)]), ("joint on all parts", "the joint lock on all parts: the same", [moved(joint=True, **FULL)]),
    ("joint on all positions", "the joint lock on all positions: the same", [moved(joint=True, **FULL)]),
    ("newest digest", "weights follow the replies: a shift in their kernel releases a refused z", [in_kernel(E=1, **FULL)]),
    ("coin after the reply", "a coin follows the reply to its level: one false value hides a shift, with the same end", [known_coin]),
    ("chi after the reply", "weights chi follow the reply to the opening: at two blocks, one false entry hides the marks, with the same end", [known_chi]),
    ("wide weights", "weights over the wide ring: on a right guess of two hidden bits, at two blocks, a refused z is released", [wide_]),
    ("block x0", "the block x0: the opened vector gives low digits of places of a released attempt on a half turn, and whole places with no turn", [places("bare"), both_digits("bare")]), ("coin", "the coin is no node: with a planted coin, one block of 25 opens bare and shows the low digit of a filled slot", [places("node")]),
    ("all open", "all M open X: if the request names one holder as the sender, two runs on one wire give low digits of places of both attempts on a half turn, and whole places with no turn", [places("alone"), both_digits("alone")]),
    ("wrap over marks", "wrap in the list of the marks on K and F: they show, and K serves again", [wrapped]), ("one place", "marks under one list are one place: sums of the marks of K and F show, with the same end", [lambda n: wrapped(n, "xor")]),
    ("place names keeper", "the place names the keeper of a lock: the marks show, with the same end", [lambda n: wrapped(n, "diff")]),
    ("waits for this run", "a proof counts for items that wait for its run: w1 opens, and the attempt signs another message", [old_proof]),
    ("keys go, waits for this run", "keys go once no item waits for their run, and a proof counts for this run: the same", [lambda n: old_proof(n, 0)]),
    ("kind of lock", "refused or lock 1 only: a K whose marks have shown, or an attempt whose Top has opened, serves again", [proves([onlyK], 0, ("chain", 0), chain=True), proves([onlyK], 0, ("wrap", 0)), frees(("refused",))]),
    ("lock 1 in K", "lock 1 in K, and not a lock in P: the same", [proves(["low", onlyK], 1, ("lock 1", 0, "P"), E=1), frees(("lock 1", "P")), proves([onlyK], 0, ("joint", 0, "P"), joint=True), frees(("joint", "P"), joint=True)]),
    ("own refusal", "refused of the own position: the same for K", [proves(["low", onlyK], 1, ("refused", 0))]), ("a linked position", "lock 1 of a linked position: the same", [proves(["sign", onlyK], 1, ("lock 1", 0, "K"), pick(0))]),
    ("an earlier position", "lock 1 of an earlier position: the same", [proves([onlyK, "sign"], 0, ("lock 1", 1, "K"), E=2), proves(["sign"], 0, ("lock 1", 0, "K"), E=1)]),
    ("a lock that it sent", "a lock that it has sent: zeros pass for the key of a lock that never left", [proves(["low", onlyK], 1, ("lock 1", 0, "K"), key=bytes(576), chain=True), frees(("lock 1", "K"), bytes(576), E=0)]),
    ("key", "the key is compared: any key frees the item", [proves([onlyK], 0, ("refused", 0)), frees(("lock 1", "K"))]),
    ("a false proof drops, constant time", "a false proof drops, and the comparison takes constant time: the key is found bit by bit", [timed]),
    ("constant time", "constant time: 49 K of two blocks wait on one lock 1, and its key is found on those that drop", [timed_many]),
)
FOUR = ("record goes", "not turned", "second output", "still passed")
IDLE = (
    ("caps", "the caps", [lambda n: two_lows(n, E=2, cap=70, **FULL)]), ("one turn", "one turn for all parts", [stalls(turn="w", hot="w")]), ("lanes anew", "(B1) for blinds in lanes, in the profile", [stalls(**STAGED, **LANES)]),
    ("lock key", "the secret lock key alone", [low_opens(1, no_secret)]), ("fresh bytes", "the fresh bytes alone", [low_opens(1, no_secret), old_key]), ("digest of a key", "the digest in the label alone", [old_key]),
    ("not passed", "parts past their turn", [passed_part]), ("carries", "the test that the profile carries a bound K", [bound_K]),
    ("part once", "a K named once, alone", [lambda n: one_K(n, "twice")]), ("join closes", "the close at Join alone", [lambda n: one_K(n, "open")]), ("K bound", "K bound, alone", [lambda n: one_K(n, "twice"), lambda n: one_K(n, "open")]),
    ("F goes", "the erasure of F alone", [lambda n: one_F(n, "closed")]), ("F free", "a free F alone, after a release", [lambda n: one_F(n, "closed")]),
    ("record goes", "the end of the record, alone", [turns("later")]), ("not turned", "one turn for a batch, alone", [turns("later"), turns("both")]), ("second output", "no second output, alone", [turns("later")]), ("turn marks", "the mark at Join alone", [turns("both")]),
    *((", ".join(x for x in FOUR if x != y), "three of the four rules on a later turn, with '%s' kept" % y, [turns("later")]) for y in FOUR),
    ("still passed", "items still passed, alone, on a full turn", [turns("later"), turns("both")]), ("batch once", "batches named once in a turn", [turn_wrong("twice")]), ("turn fail", "the drop at a failed turn", [turn_wrong("fail")]),
    ("past the turn", "attempts past their turn at the request", [unturned]), ("last digests", "the digests of turns in the name", [late_turn]),
    ("close once", "one close, alone", [lambda n: same_gate(n, "close")]), ("own gate", "the own lock on the gate, alone", [lambda n: same_gate(n, "close")]),
    ("after the close, first message, still taken", "a proof after the close, the test at the first message and an attempt still taken, all three", [early]), ("own run", "a close that frees for its own run only", [other_close]),
    ("all open", "all M at the opening of X, against a panel of f' + 1", [panel_open]), ("a pick spends K", "a pick spends K", [picked_K]),
    ("Shift on all parts", "Shift on all parts at a pick, alone", [untested]), ("lock 1 on all parts", "lock 1 on all parts, alone", [untested]),
    ("all send a ride", "all M at a Top that rides, alone", [ride("sign", S=(1, 4, 5)), ride("sign")]), ("keepers send", "the keepers among its senders, alone", [ride("sign", S=(1, 4, 5))]),
    ("keys go", "the erasure of keys, alone", [lambda n: old_proof(n, 0)]), ("waits for this run", "the run of a proof alone, where no other item waits", [lambda n: old_proof(n, 0)]),
    ("block of the ride", "the block that a proof names for an attempt", [far_block]), ("list of lock 2", "the list of lock 2, short of a guess of all of V", [guess_low, guess]),
    ("form of values", "residues under their modulus, alone", [lambda n: hints_(n, "wide"), lambda n: hints_(n, "wide band")]), ("range of Low", "the range of V alone", [lambda n: hints_(n, "wide")]),
    ("range of Band", "the range of Band alone", [lambda n: hints_(n, "wide band")]), ("count", "the first count alone, for a release", [lambda n: hints_(n, "sure")]),
    ("count after Band", "the count after Band alone, on too many sure hints", [lambda n: hints_(n, "sure")]),
    ("a false proof drops", "the drop at a false proof alone", [timed]), ("constant time", "constant time alone, on one item", [timed]))


def safe(play):
    def run(n):
        try: return play(n)
        except Over: return False
    return run


only = sys.argv[1:]
cut = lambda rows: [(r, x, list(map(safe, ps))) for r, x, ps in rows if not only or any(o in r for o in only)]
kit.controls(say, cut(TABLE), cut(IDLE), HONEST if not only or "honest" in only else (), Rig)
say("honest runs in %d forms: %s" % (len(HONEST) - 3, ", ".join("%d %s" % (v, k) for k, v in sorted(tally.items()))), only or tally["signed"] > 25 and tally["Band"] > 2 and tally["carried"] > 40)
if "bare" in noted: print("whole places of filled slots that showed with no turn:", ", ".join("%d of %d %s" % (*noted[k], x) for k, x in (("bare", "with no x0"), ("twice", "under one x0"), ("alone", "from one holder")) if k in noted))
if "bits" in noted: say("without constant time, %(proofs)d false proofs found a key with %(bits)d set bits of 72" % noted, noted["proofs"] == noted["bits"])
WALKS = [walk(120, E=1, **FULL, **RIDE), walk(120, E=1, joint=True, **LANES, **RIDE), walk(120, E=2, **FULL), walk(120, ride=True, **HALF), walk(120, **STAGED, **FULL), walk(120, turn="w", **STAGED), walk(120, form="bare", E=1, **FULL, **RIDE)]
if not only or "walks" in only:
    bad = [w(Rig(i)) for i, w in enumerate(WALKS)]
    say("%d random walks of a lying coordinator break no claim: %s" % (len(bad), ", ".join("%d %s" % (v, k[2:]) for k, v in sorted(tally.items()) if k[:2] == "w ")), not any(bad))
    for rule, i in (("attempt waits", 0), ("K waits", 2), ("gate spent", 2), ("staged K spent", 4), ("K goes", 6)):
        found = next((x for x in (WALKS[i](Rig(s, [rule])) for s in range(8)) if x), set()); say("  control, without the rule '%s' a walk meets: %s" % (rule, ", ".join(sorted(found))), found)
print("rows %d, plays %d; idle rows %d, plays %d" % (len(TABLE), sum(len(r[2]) for r in TABLE), len(IDLE), sum(len(r[2]) for r in IDLE)))
print(f"{sum(done)} of {len(done)} checks hold"); sys.exit(not all(done))
