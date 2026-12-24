"""Key generation on oblivious transfer with parties that take messages (Tables G and G1 of proofs/nunatak-ot-keys.md).

Run:  python3 ot_keygen_toy.py          (under four minutes)

Real: steps 3 to 10 with their tests, coins, hashes and records, at the sizes of the text, the key test of Table K in one play, and the verifier of the package cryptography.
Ideal: channels, the batch (a function that opens its outputs and tests its relation) and the trees of tags (true keys, and tests on sets of digits). A seeded generator expands coins and draws.
The parties test few lengths and ranges, read no row of a profile and send no report.
Each play is a move of a lying coordinator with up to T - 1 cheaters. It must fail under all rules and work with the rules of its row dropped. The lines on limits are moves that work under all rules.
A false key is a stored t that is not the image of the key which the batch drew. A forgery is a signature that the verifier accepts, under a vector whose image is the stored t.
"""
import sys
from functools import partial

from _ot_keygen_plays import *

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        bad.append(name)


def on(f, *hows, n=2): return [partial(f, how=h) for h in hows for _ in range(n)]


ROWS = (
    ("T dealers", "T dealers: a forgery", on(start, "few")), ("distinct dealers", "they are distinct: the same", on(start, "twice")),
    ("points formed", "points from the list: the key shows", on(start, "point")), ("sizes formed", "degree T - 1 and width 20 are formed: a forgery", on(start, "degree", "width")),
    ("fresh keys", "keys drawn for this run: the stored key of MACs, by tests on halves in at most 216 runs", [kept_key] * 2),
    ("dealers heard", "the key of MACs is entered with a frame from each dealer: a digit of the stored key, on one start of the honest dealer", [picked] * 2),
    ("copies", "a bit that enters again equals its first copy: a false key", on(batch, "flip")), ("bits of S", "S is the sum of its bits: the same", on(batch, "off")),
    ("own pass", "a dealer deals after its own pass: a forgery, if a batch that nobody passes shows its values", on(batch, "spoil")), ("g from memory", "g from its own pass: a false key", on(batch, "g")),
    ("mask", "the mask under F: seven sums on the key", on(shown, "mask")), ("pad mask", "the mask of the pad: seven sums on the pad", on(shown, "pad")),
    ("all dealers", "step 4 has points from each dealer: a false key", on(dealt, "held")), ("own F", "its own F from memory: the same", on(dealt, "own")),
    ("all commitments", "all commitments before the first piece: two bytes of the coin", [late_chi] * 2),
    ("points before coin", "all points before it: a false key", on(late, "points")), ("keys before coin", "all keys before it: the same", on(late, "keys")),
    ("commitments once", "commitments are kept as they first came: two bytes of rho", on(grind, "again")), ("piece opens", "a piece opens its commitment: the same", on(grind, "other")),
    ("owner named", "a commitment names its owner: the same", on(grind, "copy")), ("own piece", "its own piece from memory: rho from a sum that was fixed ahead", on(grind, "own")),
    ("coin formed", "it forms the weights: a false key", on(late, "named")), ("show once, coin formed", "it shows once, and forms the weights: seven sums on the key", on(shown, "again")),
    ("degree", "F has T coefficients: a false key", on(dealt, "degree")), ("F at own point", "F at its own point: the same", on(dealt, "point")),
    ("tags of share", "tags of the share: the same", on(column, "all")), ("value formed", "it forms the sum of F at the partner's point: the same", on(column, "value")),
    ("tags of pad", "tags of the pad: a digit of the stored key, from at most 256 sessions of the key test", on(digit, "pad")), ("tag on constant", "the hash on F(0): a false key", on(batch, "constant")),
    ("failure ends, one try", "a failed test ends the run, with one try of step 7: a digit of the stored key", on(digit, "try")),
    ("failure ends, trees passed", "the same end, with no key on trees that failed: the stored key of MACs, by tests on halves at the start of trees, at 9 of 9", [halves] * 2), ("one try", "one try of step 7, alone: two names for one key", [crossed] * 2),
    ("echoes equal", "echoes are equal: a false key at one party", on(split, "plain")), ("all echoes", "echoes from all partners: the same", on(split, "omit")),
    ("F in the echo", "the echo holds all F: the same", on(split, "plain")), ("form of images", "form and count of images: two names for one key", on(forms, "q", "more")),
    ("rho formed", "it forms rho: a string that was fixed ahead", on(grind, "named")), ("one image, rho formed", "one image, and it forms rho: a forgery", [matrices] * 2),
    ("tags of image", "the hash on an image: a forgery", on(rogue, "plain")), ("all hashes", "a hash from each partner: the same", on(rogue, "omit")), ("own image", "its own image from memory: the same", on(rogue, "own")),
    ("one record", "one record for a public key: a second one is stored", on(other_record, "after", "before")),
    ("memory only", "a run lives in memory: a forgery", [copied] * 2))
IDLE = (
    ("show once", "showing once, alone", on(shown, "again")), ("failure ends", "the end at a failed test, alone", on(digit, "try") + [halves] * 2), ("trees passed", "the wait of keys for trees that have passed, alone", [halves] * 2),
    ("each tree", "the test of each tree, if three trees of a coordinate are tested together", on(column, "half", "third")), ("echoes before piece", "echoes before the second piece, if they are tested before the image", [early] * 2),
    ("one image", "one image, alone", [matrices] * 2), ("hash names rho, rho formed", "rho in the hash, on two matrices", [renamed] * 2))
HONEST = [honest(2, 2, (1, 2), [1, 2]), honest(3, 2, (1, 3), [2, 3]), honest(3, 2, (2, 3), [1, 2]), honest(5, 3, (2, 4, 5), [1, 3, 5]), honest(5, 3, (1, 2, 3), [3, 4, 5]), honest(9, 5, (1, 3, 5, 7, 9), [2, 4, 6, 8, 9])]
print("Honest runs at 2 of 2, 2 of 3, 3 of 5 and 5 of 9: one kid, a key on [-4, 4] with even counts, true packed MACs for all pairs, and three signatures each under T shares, accepted by the verifier")
controls(check, ROWS, IDLE, HONEST, World)
check("control: the checks of an honest run fail if the batch keeps v < 10", not honest(3, 2, (1, 3), [2, 3], below=10)(World(0)))
LIMITS = (("a false record that the caller allows comes first and shuts a party out", partial(other_record, how="first")),
          ("one changed image ends the run at a party, which then takes such a record", partial(other_record, how="ended")),
          ("one cheater leaves both honest parties with no record", partial(withheld, to=())), ("it leaves one of them with a record and the other with none", partial(withheld, to=(1,))),
          ("a copy of a process shows its image under a second matrix: a forgery", partial(copied, how="copy")), ("a copy of a dealer opens the batch twice: a forgery", opened_twice))
for text, play in LIMITS:
    check("a limit, under all rules: %s, in 2 of 2" % text, all(play(World(i)) for i in (0, 1)))
check("control: the second batch gives nothing if the second process draws apart, in 2 of 2", not any(opened_twice(World(i), copy=False) for i in (0, 1)))
sys.exit(1 if bad else 0)
