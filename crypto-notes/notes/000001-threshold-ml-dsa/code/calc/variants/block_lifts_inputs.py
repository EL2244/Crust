"""Blocks under copies, falls and second committees, on the toy of block_joined_inputs.py (proofs/block-sessions-lifts.md).

Run:  python3 block_lifts_inputs.py   (about seven minutes)

A copy duplicates the memory and the store of a place, a fall shows both to the adversary, and a release installs a new place on the machine. Scales and ideal parts are those of that toy, and one record in a store stands for all matrices of a session (block_engine_key.py plays one matrix on the messages of the engine).
The second play of each row takes products by carries, but for the row on two other sums. Rules whose rows stand only in block_joined_inputs.py are left to that script.
"""
import os
import sys

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")

import block_joined_inputs as joined
from _block_lifts_falls import *

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


TABLE = (("tags of toss 1", "copies, C4 on toss 1: a copy reads six signs that were set after all honest pieces showed", [late_list]),
         ("tags of toss 1", "the same rule: a hit signer's shares of sources, from squares on two other sums", [other_sum]),
         ("read at the request", "the second reading comes before round 1: the signer on an image with no file or other bytes spends attempt and consent for no response", [wasted(None), wasted(POOL[0])]),
         ("hash again", "the test of the second reading, on bytes that changed before round 1: a signature on another file", [early]),
         ("read at the request, hash again", "both, on bytes that change after W opens: a chosen challenge", [swapped]),
         ("pad online", "the pad online: a signature on a message that the hit signer never approved", [unasked]),
         ("pad share", "the pad on kept shares: the key, from versions of a hit signer's share", [versions("key")]),
         ("pad online, pad share", "both: the key, from one plain copy", [ready_copy()]),
         ("pad prep", "the pad of the program: a hit signer's shares of sources, from another reply to round 3", [side_squares]),
         ("pad prep, pad load", "with the pad of the loading: the key, from eleven other replies to round 6", [side_key]),
         ("part in the name", "falls, the hash of the file enters sid: a signature on the better of two challenges", [better_pick]),
         ("no matrix is read from the store", "no matrix is read from the store: the key, from a record of zeros that outlasts a release", [released("stays")]),
         ("no matrix is read from the store", "the same rule: the key, from this record after a clean install and a restore", [released("back")]),
         ("false bytes give way", "false bytes under the name of a file give way: three honest blocks give no response, on tasks with no file beside them", [stalled(False)]),
         ("the copy leaves after the test", "the test before the copy leaves: the same, on tasks with the file beside them, at a party that keeps no file or false bytes", [stalled(True, (2,), None), stalled(True, (2,))]),
         ("false bytes give way, the copy leaves after the test", "both: the same, though the true file is also brought to this party", [stalled(True)]),
         ("the consent names block and sharing", "second committees, the consent names block and sharing: a forgery", [crossed]),
         ("the key file of the block's share", "the key file is that of the block's share: a valid file on a false name", [false_file]),
         ("the share that C1 read", "the loading reads the share that C1 read: a block of the true name is ready on a false share", [swung]),
         ("at least T in S", "T old parties or more: one consent to a corrupt list shows the share", [one_word("few")]),
         ("consent to move", "the consent of each dealer: the key", [one_word("word")]),
         ("tags of toss 1, tags of toss 2, tags of the last echo, pad prep, pad load", "C4 on the three echoes, with the pads of program and loading: one dealer loads alone, and its share shows", [one_word("alone")]),
         ("pad prep, pad load", "these two pads: the key, from the messages of one honest dealer in two moves", [dealer_key]),
         ("the share is of this list", "the share is of the list of the task: a block under the hash of another list is ready on the true key", [other_hash]),
         ("a key file ends blocks", "a key file ends blocks: the key, from late falls of a retired committee", [retired]))
IDLE = (("read at the request", "the place of the second reading alone, for a chosen challenge", [swapped]), ("hash again", "its test alone, for the same", [swapped]),
        ("pad online", "the pad online alone, for the key from one plain copy", [ready_copy()]), ("pad share", "the pad on kept shares alone, for the same", [ready_copy()]),
        ("pad prep", "the pad of the program alone, for the key in a block or in two moves", [side_key] * 2 + [dealer_key] * 2), ("pad load", "the pad of the loading alone, for the same", [side_key] * 2 + [dealer_key] * 2),
        ("false bytes give way", "the rule on false bytes alone, on tasks with the file beside them", [stalled(True)]),
        ("tags of toss 1, tags of toss 2, tags of the last echo", "C4 on the three echoes, while the pads stand, for the share of a lone dealer", [one_word("alone")]))
PLACES = (0, 0, 10, 10, 14, 14, 16, 16)

if __name__ == "__main__":
    named = lambda *tables: {x for rows in tables for row in rows for x in row[0].split(", ")}
    left, World.ASIDE = set(World.ASIDE), named(joined.TABLE, joined.IDLE) - named(TABLE, IDLE)
    world = lambda seed, drop=(): World(seed, drop, "uc"[seed % 2])
    TABLE, IDLE = ([(a, b, c * 2 if len(c) == 1 else c) for a, b, c in rows] for rows in (TABLE, IDLE))
    controls(check, TABLE, IDLE, [lacking, shift("u"), shift("c"), closing, on_false, repeats], world)
    check("the %d rules that block_joined_inputs.py leaves to this script stand in its rows" % len(left), left <= named(TABLE, IDLE))
    joint = [(r.split(", "), plays) for r, _, plays in TABLE if ", " in r]
    check("the moves of the %d rows that join rules fail with any one of these rules kept" % len(joint), not any(p(world(i, set(r) - {k})) for r, plays in joint for k in r for i, p in enumerate(plays)))
    for m, k, falls in ((3, 2, False), (4, 3, False), (3, 2, True)):
        runs, alone = [menu(World(s, (), "uc"[s % 2]), m, k, falls) for s in range(48)], [menu(World(s, (), "uc"[s % 2]), m, k, falls, False)[0] for s in range(4)]
        n = [sum(x[i] for x in runs) for i in range(3)]
        check("%d lists under one name, by %s: %d of 48 blocks passed, %d with %d named signs (%.1f expected), %d on the first list (%.1f); with no %s %d of 4 passed"
              % (m, "falls" if falls else "copies", n[0], n[1], k, 48 * (1 - (1 - 2**-k) ** m), n[2], 48 / 2**k, "fall" if falls else "copy", sum(alone)), n[0] == 48 and n[1] > 1.5 * n[2] and not any(alone))
    check("versions under one name: 48 restarts give all 1,280 coefficients of a hit signer's part of s1 in its block, under all rules", all(versions("part")(world(s)) for s in (0, 1)))
    runs = [(fallen(at)(W), W.signed) for s, at in enumerate(PLACES) for W in [world(s)]]
    check("two falls of three, with lies only in later requests: the first request signs in %d of 8 runs, and no key, forgery or rejected response shows" % sum(x[1] for x in runs), not any(x[0] for x in runs) and any(x[1] for x in runs))
    gone = [sum(win in fallen(at)(world(s, drop)) for s, at in enumerate(PLACES)) for win, drop in (("twice", ["unspent", "round 4 erases the attempt"]), ("forged", ["consent to sign"]), ("leak", ["the test row in the check"]))]
    check("control: the key from a second use in %d of 8 runs without spent attempts and their erasure, a forgery in %d without consent, a rejected response in %d without the test row" % tuple(gone), all(gone))
    check("control: three falls give the key, from the shares and from the parts of s1", all({"shares", "parts"} <= fallen(at, (1, 2, 3))(world(at)) for at in (4, 13)))
    out = np.array(releases(world(0)) + releases(world(1)))
    check("assemblies at 16 offsets on three files: %d responses open and give %d valid signatures, at most one each; control: %d with the key" % tuple(out.sum(0)), (out[:, 1] <= out[:, 0]).all() and out[:, 1].any() and out[:, 2].sum() > out[:, 0].sum())
    check("a string that repeats beside a good signer gives no key; control: the key if all repeat, or if all honest signers are copied",
          not any(repeated((2, 3))(World(s)) for s in (0, 1)) and any(repeated((1, 2, 3))(World(s)) for s in (0, 1)) and any(ready_copy((1, 3))(World(s)) for s in (0, 1)))
    print("     rows %d, plays %d, idle rows %d" % (len(TABLE), sum(len(x[2]) for x in TABLE), len(IDLE)))
    sys.exit(bool(bad))
