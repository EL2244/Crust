"""The own-key timelock around its crate: the network, leaders and f cheaters play the moves of Table D in proofs/own-key-timelock.md against tests of its Tables A to C.

Run: python3 own_key_inputs.py   (numpy; under two minutes)
Parties read messages, their own stores and the ideal parts only (_own_key_parties.py). Party 0 cheats, and at seven parties party 1 too, unless a play says otherwise.
Real: the steps of boards, tables, fields, sealing and opening, with shares modulo 3,329, and the votes of a small Simplex with no test of ancestry. Epochs have eight heights.
Ideal: hashes, signatures, the KEM, the source of seeds, the rules for plans and membership, the list of senders, the finality of blocks and the sender's bound on progress.
Most plays add the blocks themselves. Where the order of blocks and votes bears on a move, a block is fixed when its leader proposes it and is added on a finalization.
One key in 1,024 is weak and fails on each ciphertext. The plays on two verdicts and on a named sender search for such a key.
A launch takes new vote keys, by the row on the first key in Table B of proofs/simplex-lists.md. Three moves need the keys to stay, and drop this rule too.
Not each test of the tables has a play.
"""
from _inputs_kit import controls
from _own_key_plays import *

TABLE = [
    ("new identifier", "A: a new identifier at a roll-back (the journal of the launch before): read early", [again("same name")]),
    ("new identifier, first keys new", "A: a new identifier, and new vote keys at a roll-back (the releases of the launch before): read early", [roll_back]),
    ("new domain, first keys new", "A: a new domain, and new vote keys at a roll-back (an old certificate): read early", [again("other chain")]),
    ("lasting apart", "A: the lasting secret is apart from vote keys (an old key is read, known source): read early", [root("old key")]),
    ("lasting not zero", "A: the lasting secret is not zero (known source): read early", [root("zero")]),
    ("lasting check", "A: the check of the lasting secret (torn store, known source): read early, or found among guesses", [root("torn lasting"), guess("torn")]),
    ("sound draw", "A: a lasting secret is drawn on a word only (known source): read early", [root("renewed")]),
    ("key in the root", "A: the vote key in the root (an old root is read, the source repeats): read early", [root("repeats")]),
    ("root check", "A: the check of the root (torn store): read early", [root("torn root")]),
    ("root of the key", "A: the root of this key (an old root is read): read early", [root("stale")]),
    ("fresh not zero", "A: the fresh bytes are not zero (late read): a view with no opener was read", [root("late zero")]),
    ("root erased", "A: the root is erased (late read): a view with no opener was read", [root("late")]),
    ("fresh bytes erased", "A: the fresh bytes are erased (late read): a view with no opener was read", [root("late hashed")]),
    ("root apart", "A: the root is apart from the vote key (late read, with the old key of the message's epoch and no vote after it): a view with no opener was read", [root("late key")]),
    ("stored first", "A: the root is stored first (a crash after the keys are signed): the chain stopped", [crash]),
    ("plan ruled", "A: the plan comes from the rule: no table for the planned view", [false_plan]),
    ("plan final", "A: the plan is final at the first height: two verdicts", [many_plans]),
    ("first plan", "A: the first plan stands: an honest message was refused", [two_plans]),
    ("committee formed", "A: the committee is formed: read early", [false_committee]),
    ("committee fixed", "A: the committee is fixed by the first height: the chain stopped", [new_member]),
    ("heights ahead", "A: the fourth height lies before the epoch (blocks follow from votes): the chain stopped", [late_heights]),
    ("views reached", "A: views within the epoch: no honest node opened the message", [far_view, last_view, past_end]),
    ("rule allowed", "A: rule B fits the engine: read early", [early_engine]),
    ("name needed", "A: a plan names a seed: two verdicts", [salt("no name")]),
    ("source listed", "A: the source is listed: two verdicts", [salt("own source")]),
    ("seed later", "A: the seed opens later (it opens between the plan and the digests): two verdicts", [salt("open seed")]),
    ("source anew", "A: the rule of the source is taken anew at a roll-back: two verdicts", [seen_seed]),
    ("seed named", "A: the view of the seed is formed: two verdicts", [salt("other view")]),
    ("source keys", "A: keys of the source: two verdicts", [salt("other keys")]),
    ("seed proof", "A: the proof of the seed: two verdicts", [salt("no proof")]),
    ("final", "A: blocks are final: an honest message was refused", [missed("final")]),
    ("parent, no height skipped", "A: parent digests, and all blocks of a stage are read (seven parties, no cheater): an honest message was refused", [missed("parent")]),
    ("body hashed", "A: the body is hashed: an honest message was refused", [missed("body")]),
    ("close late", "A: no close at a timeout (seven parties, no cheater): an honest message was refused", [missed("deadline")]),
    ("place of a post", "A: the place of a post is formed: an honest message was refused", [order]),
    ("board first", "B: the board comes first (no cheater): an honest peer was blocked", [lagging]),
    ("journal of the epoch", "B: the journal of this epoch: read early", [again("journal")]),
    ("journal of the chain", "B: the journal of this chain: read early", [again("launch")]),
    ("floor tested", "B: the floor is tested: read early", [again("floor")]),
    ("epoch signed", "B: the epoch is signed: read early", [again("certificate")]),
    ("domain signed, first keys new", "B: the domain is signed, and new vote keys at a roll-back: read early", [again("other chain")]),
    ("epoch of the vote", "B: the board of the vote's epoch (blocks follow from votes): read early", [newer_board]),
    ("view signed", "B: the view is signed: read early", [ahead("view")]),
    ("distinct", "B: distinct places: read early", [ahead("distinct")]),
    ("entry", "B: entry on a certificate only: read early", [ahead("hint")]),
    ("own view only", "B: a nullification covers its own view: read early", [ahead("span")]),
    ("leader waits", "B: no early vote at a leader: read early", [ahead("leader")]),
    ("voter waits", "B: no early vote at a voter (seven parties): read early", [early_voter]),
    ("kind of the vote", "B: the kind of the vote: read early", [ahead("kind")]),
    ("kept fields only", "B: kept fields only are served: read early", [ahead("serve")]),
    ("own check", "B: the own check (a lost root, no cheater): an honest peer was blocked", [lost_root]),
    ("place from the vote", "B: the place comes from the vote (two copied keys among seven): the chain stopped", [copied_key]),
    ("any channel at the end", "B: the last finalization comes on any channel (it comes, and the last block does not): the chain stopped", [left_behind("finalization")]),
    ("last block ends", "B: a final last block ends the engine (it comes, and the finalization does not): the chain stopped", [left_behind("block")]),
    ("no vote after nullify", "B: no notarize vote after the own nullify vote: a block of an earlier view was notarized after the opening", [old_view]),
    ("field of a vote", "B: the field of a vote: a kept opener did not open", [junk("vote")]),
    ("fields of a certificate", "B: the fields of a certificate: a kept opener did not open", [junk("certificate"), junk("bare")]),
    ("own channel", "B: a channel for each epoch (a delayed vote): an honest peer was blocked", [delayed]),
    ("sender is signer", "B: a vote comes from its signer (a false signature): an honest peer was blocked", [relayed("vote")]),
    ("own votes only", "B: no vote of another is forwarded: an honest peer was blocked", [calm_blocks(1, (3,))]),
    ("the peer is blocked", "B: the peer is blocked, not the signer: an honest peer was blocked", [relayed("certificate")]),
    ("forward after the check", "B: forward after the check: an honest peer was blocked", [relayed("certificate")]),
    ("meets first", "B: a kept field meets the digest: an honest peer was blocked", [relayed("certificate")]),
    ("kept by identifier", "B: kept by identifier: an honest peer was blocked", [second_launch]),
    ("kept by epoch", "B: kept by epoch: an honest peer was blocked", [calm_blocks(2, (3,))]),
    ("kept by carried view", "B: kept by carried view: an honest peer was blocked", [calm_blocks(1, (2, 3))]),
    ("openers kept", "B: openers are kept: no honest node opened on its kept openers after the epoch", [forgotten]),
    ("opener first", "B: the opener is written first (a crash between two writes): no honest node opened on its kept openers", [torn]),
    ("opener before the vote", "B: the opener is written before the next vote (a crash): no honest node opened on its kept openers", [vote_first]),
    ("fields at the end", "B: fields at the end (rule A, with a restart): a node that took an opener did not open", [junk_alone]),
    ("fields at the end, never replaced", "B: fields at the end, and kept fields stay (rule A): no honest node opened on its kept openers", [junk_at_the_end]),
    ("floor kept", "B: a floor is kept as an opener (no cheater): a node that took an opener did not open", [floor_only]),
    ("board of the judge", "B: the board of a judge: an honest key was named", [accused("salt")]),
    ("meets at the judge", "B: the digest at a judge: an honest key was named", [accused("junk")]),
    ("closed view", "C: the view is closed (no cheater): read as it was sealed", [stale]),
    ("threshold", "C: the threshold under rule A: read early", [low]),
    ("hedge", "C: the hedge (known source): the message was found among guesses", [guess("known")]),
    ("hedge not zero", "C: the hedge's secret is not zero (known source): the message was found among guesses", [guess("zero")]),
    ("sender erases", "C: the sender erases (its machine is read): read early", [read_sender]),
    ("width of a label", "C: widths in a label: a copy opened for another sender", [copy("width")]),
    ("label from the signer", "C: the label is formed from the signer: a copy opened for another sender", [copy("label")]),
    ("filed whole", "C: filed under the whole string: an honest message was lost", [copy("first")]),
    ("all bytes signed", "C: all bytes are signed: a refused message stood under an honest name", [twin("bytes")]),
    ("target signed", "C: epoch and view are signed: an honest message was lost", [twin("view"), twin("epoch")]),
    ("cut off", "C: the cut-off (blocks follow from votes): a bid that was made after the opening counted", [late_bid, lambda n: late_bid(n, later=True)]),
    ("view in the block", "B: the view in a block is tested (blocks follow from votes): a bid that was made after the opening counted", [lambda n: late_bid(n, True)]),
    ("own release waits", "C: the own release waits for its vote: read early", [oracle]),
    ("a refusal names nobody", "C: a refusal names nobody (zero salt, a weak key): an honest sender was named", [named]),
]
IDLE = [
    ("new identifier", "a new identifier alone, on the releases of the launch before", [roll_back]),
    ("new domain", "a new domain alone", [again("other chain")]),
    ("domain signed", "the domain in the signed string alone", [again("other chain")]),
    ("first keys new", "new vote keys at a roll-back alone", [roll_back, again("other chain"), again("launch")]),
    ("root apart", "the root apart from the vote key, where the key that is read is one of an earlier term", [root("late old key")]),
    ("parent", "parent digests alone", [missed("parent")]),
    ("no height skipped", "the reading of all blocks of a stage alone", [missed("parent")]),
    ("never replaced", "the rule that kept fields stay alone", [junk_at_the_end]),
    ("fields at the end", "the test of fields at the end alone, at nodes that hold the true fields", [junk_at_the_end]),
]
HONEST = [honest(N, rule, seeded, hashed, silent) for N in (4, 7) for rule in "AB" for seeded, hashed, silent in ((False, False, False), (True, True, True), (True, False, True))]
HONEST += [grown(N, rule, seeded) for N in (4, 7) for rule in "AB" for seeded in (False, True)]
passed = []


def check(text, ok):
    passed.append(ok)
    print("ok  " if ok else "FAIL", text, flush=True)


controls(check, TABLE, IDLE, HONEST, World)
check("beyond the count f, under all rules: a vote key of the epoch is read and one honest node still votes: read early, and not without this key", one_more_key(World(), True) and not one_more_key(World(), False))
check("under all rules: two bare finalizations leave one honest node with no opener, the other two hold one, and it opens on what a peer serves", no_opener(World()))
check("under all rules, on a source that repeats: one vote key gives the same root again, and the next key another root", same_root(World()))
check("under all rules, on a source that repeats: a message sealed twice under one label gives equal bytes, and not on a sound source", same_bytes(World(), "repeats") and not same_bytes(World(), "sound"))
check("under all rules: a signed batch of a lost root, placed first, costs the slot, and the slot stays without it", old_batch(World(), True) and not old_batch(World(), False))
runs = lambda drop, count: [wander(World(i, drop), N, rule) for N in (4, 7) for rule in "AB" for i in range(count)]
kept = runs((), 40)
check("random runs under all rules: %d, of which %d passed the view of the message; none was read early, blocked an honest peer or left fewer than T - f honest nodes with an opener" % (len(kept), sum("passed" in x for x in kept)), not any(x - {"passed"} for x in kept))
for rule, harm in (("own view only", "early"), ("meets first", "blocked"), ("fields of a certificate", "few")):
    gone = runs([rule], 15)
    check("the same search without the rule '%s' finds '%s' in %d of %d runs" % (rule, harm, sum(harm in x for x in gone), len(gone)), any(harm in x for x in gone))
print("%d rows with %d plays, and %d idle rows with %d plays" % (len(TABLE), sum(len(p) for _, _, p in TABLE), len(IDLE), sum(len(p) for _, _, p in IDLE)))
raise SystemExit(0 if all(passed) else 1)
