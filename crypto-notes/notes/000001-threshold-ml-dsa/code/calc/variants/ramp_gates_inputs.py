"""Rime on a ramp with keys that the good party erases: parties take messages and make the tests of Tables A and B of proofs/resets-lift-ramp.md.

Run: python3 ramp_gates_inputs.py   (about three minutes)
Any 5 of 7 sign, with all 35 holder sets, SHAKE256 for each label, the ring of ML-DSA-65 and Winternitz chains at full size. Pieces and nonces are rounded normals on hashed seeds,
and nonces are narrow, so that no steering is needed. An accept bit is a coin on token and label, there is no key check, and identity keys, run keys and ML-KEM are ideal tables.
A fall shows each byte string in the memory and on the disk of the good party, and in an older image where a play keeps one. Each play must fail under all rules and work with the rule of its row dropped.
"""
import sys

from _inputs_kit import Net, controls
from _ramp_gates_keyplays import *

bad = []


def check(text, ok):
    print("ok  " if ok else "FAIL", text, flush=True)
    bad.extend([] if ok else [text])


def on(play, *hows): return [lambda net, how=how, play=play: play(net, how) for how in hows]
def steps(*rs): return ", ".join("run keys on step %d" % r for r in rs)


KEY, PLANT = "the key and a forgery", "a planted key is certified and signs"
table = [
    ("form of the key", "Offer takes the form from the request: " + KEY, [form_in_request]),
    ("own bytes", "Offer takes its bytes from the request: " + KEY, [bytes_in_request]),
    ("erase bytes", "the bytes of Offer stay: " + KEY, [after_reveal]),
    ("source of a signer", "an image from before Offer holds the state of the source: " + KEY, [older_image]),
    ("starts apart from the tweak", "the starts of the chains follow from the tweak: " + KEY, [from_tweak]),
    ("tweak in the digest", "the signed digest, cut to 3 bytes, holds no tweak: " + KEY, [collision]),
    ("tweak in the chains", "chain steps, cut to 20 bits, hold no tweak: a value one step below a signature", [step_back]),
    ("memory only", "offers go to the disk: " + KEY, [after_reveal]),
    ("tags", "Commit tests no tag: " + KEY, on(false_handle, "made up")),
    ("handle in a tag", "a tag names no handle: " + KEY, on(false_handle, "old tags")),
    ("tags of all", "the request names who tags: " + KEY, on(false_handle, "left out")),
    ("one Commit", "an offer enters 40 Commits: " + KEY, [many_lists]),
    ("wipe at Reveal", "no wipe at Reveal: " + KEY, [after_reveal]),
    ("wipe v", "a wipe leaves v: " + KEY, [after_reveal]),
    ("wipe chains", "a wipe leaves the starts of the chains: " + KEY, [after_reveal]),
    ("wipe at a refusal", "no wipe at a refused Commit: " + KEY, on(ended, "bad tags")),
    ("wipe at a refusal", "no wipe at a refused Reveal: " + KEY, on(ended, "bad sum")),
    ("wipe at the timer", "no wipe of a dropped offer: " + KEY, on(ended, "offer")),
    ("wipe at the timer", "no wipe of a dropped state: " + KEY, on(ended, "state")),
    ("signatures", "Flag tests no signature: " + KEY, [after_reveal]),
    ("signatures of all", "the request names who signs: " + KEY, [fewer_signers]),
    ("own ssid", "the request names ssid: " + KEY, [old_ssid]),
    ("kept handles", "the request names the handles: " + KEY, [other_handles]),
    ("form of the run", "step 1 takes the form from the request: " + PLANT, [run_form_in_request]),
    ("own bytes of a run", "step 1 takes its bytes from the request: " + PLANT, [run_bytes_in_request]),
    ("erase bytes of a run", "the bytes of a run stay: " + PLANT, [after_step_8]),
    ("source of a run", "an image from before step 1 holds the state of the source: " + PLANT, [older_run_image]),
    ("run in memory only", "the run string goes to the disk: " + PLANT, [after_step_8]),
    ("one draw", "the run key has a draw of its own: the salt is known before step 2, on a body that one process holds", [repeated_run]),
    ("signed run key", "the identity key does not sign the run key: " + PLANT, [swapped_key]),
    ("kept run keys", "the reply names the run keys: " + PLANT, [keys_in_request]),
    (steps(6, 7), "identity keys serve on steps 6 and 7: " + PLANT, [after_step_8]),
    (steps(3, 4, 5, 6, 7), "identity keys serve on steps 3 to 7: a copy loads other seeds under the known salt", [new_seeds]),
    ("identity at step 8", "the run key signs step 8: an honest certificate is refused", [refused_certificate]),
    ("wipe at step 8", "no wipe at step 8: " + PLANT, [after_step_8]),
    ("wipe run string", "a wipe leaves the run string: " + PLANT, [after_step_8]),
    ("wipe run key", "a wipe leaves the run key: " + PLANT, [after_step_8]),
    ("wipe at an abort", "no wipe at an abort: " + PLANT, on(after_step_7, "abort")),
    ("wipe at the timer of a run", "no wipe of a dropped run: " + PLANT, on(after_step_7, "timer")),
    ("keys of the description", "CheckRecord takes keys from the certificate: a key of the adversary passes with no party", [own_certificate]),
]
idle = [
    ("gates", "the test of gates", [after_reveal] + on(false_handle, "made up")),
    ("ends in a tag", "the order of the ends in a tag", on(false_handle, "mirrored")),
    ("gid in a tag", "gid in a tag", on(false_handle, "other key")),
    ("length of a signature", "the length of a signature", [short_signature]),
    ("length of a run key", "the length of a run key", [short_key]),
    (steps(2, 3, 4, 5, 7), "run keys on all steps but 6", [after_step_8, new_seeds]),
    (steps(2, 3, 4, 5, 6), "run keys on all steps but 7", [after_step_8, new_seeds]),
]
controls(check, table, idle, [honest] * 3 + [honest_key] * 3)

print("Outside the claim, under all rules:")
for text, play, wanted in (("the good signer falls with its offer in hand", on(ended, "held offer")[0], True), ("it falls with its state after Commit", on(ended, "held state")[0], True),
                           ("the bytes of its offer are known", known_bytes, True), ("copies from before Commit commit after the fall, on bytes that repeat", on(early_copies, True)[0], True),
                           ("the same on new bytes, each copy run once", on(early_copies, False)[0], False),
                           ("the same on new bytes, copied again after Commit", lambda net: early_copies(net, False, True), True),
                           ("an older image offers on bytes that repeat unseen", on(older_image, "repeat")[0], True), ("the same on new bytes", on(older_image, "new")[0], False),
                           ("the source serves the bytes of Offer again after the fall", served_again, True), ("an image from after Offer is stored and never runs", stored_offer, True),
                           ("an older image starts a run on bytes that repeat unseen", on(run_again, "repeat")[0], True), ("the same on new bytes", on(run_again, "new")[0], False),
                           ("the source serves the bytes of a run again after the fall", on(run_again, "after")[0], True),
                           ("the good party falls after step 7 with its run in hand", on(after_step_7, "held")[0], True),
                           ("the bytes of its run are known", known_run_bytes, True), ("copies from before step 2 take a new entry after the fall", new_entry, True)):
    got = sum(play(Net(seed)) for seed in (1, 2, 3))
    check("%s: the move works in %d of 3" % (text, got), got == 3 * wanted)
for rule, play in (("tweak in the digest", collision), ("tweak in the chains", step_back)):
    print("the search against the %s, on six more seeds: %d without the rule, %d under it" % (rule, sum(play(Net(x, [rule])) for x in range(101, 107)), sum(play(Net(x)) for x in range(101, 107))), flush=True)
print("rows with a play: %d; their plays: %d; idle rows: %d; bytes of chains and tweak: %d, %d; of tags sent among 10 and 25: %d, %d" % (len(table), len({(p.__name__, p.__defaults__) for r in table for p in r[2]}), len(idle), 32 * 99, 32, 32 * 9, 32 * 24))
sys.exit(bool(bad))
