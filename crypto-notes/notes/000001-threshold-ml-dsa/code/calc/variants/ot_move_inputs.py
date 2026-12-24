"""Key generation in the order of section 4 of proofs/nunatak-ot.md and resharing, with parties that take messages and make their tests.

Run:  python3 ot_move_inputs.py          (under three minutes)

Slots, places, digits, weights, MACs and hashes have the sizes of the text, and the verifier is that of the package cryptography. Channels, the adder, matrices with their proofs, the product of step 7 and the trees of tags are ideal, and coins are real. For the plays on names the network also sees each frame of points, as the XOR of its residues with a pad.
The ideal parts grant some moves. The relay names the outputs of the adder, and a batch that the cheaters spoil shows v. A response that comes after the columns fits any claim, and the mask of a response counts only by its sum. The trees answer tests on sets of digits. Two rows on the masks of responses run on a model of the linear test, apart from the parties.
Each play is a move of a lying coordinator with up to T - 1 cheaters on the lists that callers name for the key under attack. Cheaters may hold other keys and lists wholly. It must fail under all rules and work with the rules of its row dropped.
A false key is a stored t that is not the image of the key, or T stored shares that give another vector.
"""
import sys
from functools import partial

from _ot_move_moves import *

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        bad.append(name)


def on(f, *hows, n=2, **more): return [partial(f, how=h, **more) for h in hows for _ in range(n)]
def both(how, *kinds): return [p for k in kinds or ("made", "gone") for p in on(constant, how, kind=k)]


ROWS = (
    ("T dealers", "gen, T dealers: a forgery", on(start, "few")), ("distinct dealers", "gen, they are distinct: the same", on(start, "twice")), ("dealers listed", "gen, they stand in the list: the same", on(start, "outside")),
    ("points formed", "gen, points from the list: the same", on(start, "point")), ("sizes formed", "gen, degree and width are formed: the same", on(start, "degree", "width")),
    ("fresh keys", "both, a key of MACs for each run: the stored key, by tests on halves in at most 216 runs", [partial(kept_key, kind=k) for k in ("made", "kept")]),
    ("dealers heard", "gen, a frame from each dealer: a digit of the stored key, on one start of the honest dealer", [picked] * 2),
    ("last check", "gen, the last check: a forgery, if a spoiled batch shows v", on(outputs, "spoil")), ("last check", "gen, the same: a false key", on(outputs, "g")), ("last check", "gen, the same: a key out of range", on(outputs, "kept")),
    ("echo after check", "gen, a dealer's echo follows its last check: a forgery, if a spoiled batch shows v", on(outputs, "early")),
    ("mask", "gen, the mask under F: seven sums on the key", on(shown, "mask")), ("pad mask", "gen, the mask of the pad: seven sums on the pad", on(shown, "pad")),
    ("all commitments", "gen, all commitments before the first piece: two bytes of the coin", on(grind, "late")),
    ("points before coin", "gen, all points before it: a false key", on(late, "points")), ("keys before coin", "gen, all keys before it: the same", on(late, "keys")), ("coin formed", "gen, it forms the weights: the same", on(late, "named")),
    ("roots before coin", "both, all roots before it: the same", both("root")), ("mask before coin", "both, the mask rows stand under the first root: the same", both("mask")),
    ("responses before columns", "both, responses before the last piece: the same", both("columns")), ("response", "both, the response on F(0): the same", both("plain")),
    ("degree", "both, F has T coefficients: the same", both("degree", "made", "kept", "gone")), ("F at own point", "gen, F at its own point: the same", on(dealt, "point")),
    ("all dealers", "gen, step 4 has points from each dealer: the same", on(dealt, "held")), ("all F", "gen, an F from each dealer: the same", on(dealt, "unshown")), ("own F", "gen, its own F from memory: the same", on(dealt, "own")),
    ("tags of share", "gen, tags of the share: the same", [column] * 2), ("value formed", "gen, it forms the sum of F at the partner's point: the same", [column] * 2),
    ("tags of pad", "gen, tags of the pad: a digit of the stored key, from the first hash of step 7 in a later move", on(digit, "pad")), ("all residues", "gen, all 63 residues: the same", on(digit, "last")),
    ("failure ends, one try", "gen, a failed test ends the run, with one try of the test of tags: a digit of the stored key", on(digit, "try")),
    ("failure ends, trees passed", "gen, the same end, with no key on trees that failed: the stored key of MACs, by tests on halves at the start of trees", [halves] * 2),
    ("one try", "gen, one try of step 5, alone: two names for one key", [crossed] * 2),
    ("commitments once", "gen, commitments are kept as they came: two bytes of rho", on(grind, "again")), ("piece opens", "gen, a piece opens its commitment: the same", on(grind, "other")),
    ("owner named", "gen, a commitment names its owner: the same", on(grind, "copy")), ("own piece", "gen, its own piece from memory: the same, with no corrupt party", on(grind, "own")),
    ("rho formed", "gen, it forms rho: a string that was fixed ahead", on(grind, "named")), ("one image, rho formed", "gen, one image, and it forms rho: a forgery", [matrices] * 2),
    ("image weights formed", "gen, it forms the weights on images: a forgery", on(rogue, "named")), ("weights read images", "gen, they read the images: the same", on(rogue, "early")),
    ("tags of image", "gen, tags of an image: the same", on(rogue, "plain")), ("all sums", "gen, from each partner: the same", on(rogue, "omit")), ("own image", "gen, its own image from memory: the same", on(rogue, "own")),
    ("tags of image, degree of images", "gen, tags of an image and the degree, at 2 of 3: the same", on(rogue, "three")),
    ("one record", "gen, one record for a public key: a second one is stored", on(other_record, "after", "before")),
    ("new list", "move, the new list from the caller: a forgery by strangers", on(request, "new")), ("old list", "move, the old list from the caller: a false key", on(request, "old")),
    ("dealers listed", "move, dealers of the old list: the same", on(request, "outside")), ("T dealers", "move, T dealers: the same", on(request, "few")), ("distinct dealers", "move, they are distinct: the same", on(request, "twice")),
    ("points formed", "move, points from the list: a forgery", on(request, "point")), ("points from 1", "move, points count from 1: the same", on(request, "first")),
    ("sizes formed", "move, T from the record, for the degree alone or for all steps: the same", on(request, "degree", "T")), ("one record", "move, no deal beside a record: a second one is stored", on(request, "deal")),
    ("profile formed", "move, the profile from the record: a record in another form", on(request, "profile")), ("L formed, old t", "move, it forms each L, and the images give t: a false key", on(request, "L")),
    ("L formed", "move, it forms each L, after a move that leaves the cheater a share with the image 0: the same", [zero_image] * 2),
    ("key named", "move, a newcomer tests the public key: a second record under the public key of another list", on(planted, "sent")),
    ("old t", "move, the images give t: the same, from a key of the cheaters under the rho of that one", on(planted, "made")),
    ("kid in the name, key named", "move, the name holds the old kid, and the same test: another key than the caller named", on(names, "other")),
    ("kid in the name, value of a dealer, tag in the pad", "move, the name holds the old kid and a value of each dealer, and the pad of a frame reads its tag: two points under one pad, on two keys of one list, and a forgery", on(names, "keys")),
    ("value of a dealer, tag in the pad", "move, the last two of these, on two moves of one key: the same", on(names, "same")),
    ("fresh mu", "move, a mask for each run: seven sums on a share", on(on_share, "mu")), ("fresh nu", "move, nu for each run: nine sums on a share", on(on_share, "nu")),
    ("fresh polynomials", "move, polynomials for each run: a forgery", on(on_share, "points")), ("mask", "move, the mask under F: seven sums on a share", on(on_share, "mask")),
    ("degree of the mask", "move, the mask has degree T - 1: the same", on(on_share, "low")), ("show once, coin formed", "move, it shows once, and forms the weights: the same", on(on_share, "again")),
    ("memory only", "move, a run lives in memory: the same", on(on_share, "restart")), ("tags after the test, hash of F", "move, tags leave after the test of F, with the hash of coin and F: the same", on(on_share, "tags")),
    ("hash of F", "move, the hash of coin and F: a verdict that tells the key from a neighbour, both named by the judge", [verdict] * 2), ("a mask for each response", "move, a mask for each response, on a model of the proof: the share", on(responses, "one")),
    ("law of the mask", "move, the degree of this mask, on this model: the same", on(responses, "low")),
    ("points before coin", "move, all points before the first piece: a false key", on(inside, "points")), ("keys before coin", "move, all keys before it: the same", on(inside, "keys")),
    ("F at own point", "move, F at its own point: the same", on(inside, "point")), ("tags of share", "move, tags of the share: the same", on(inside, "column")),
    ("no g", "move, no g comes in: a false key, with no corrupt party", [offset] * 2),
    ("piece of a dealer", "move, a piece from each dealer: a false key", both("piece", "gone")),
    ("product before coin", "move, the piece waits for the product: the same", on(key_step, "late")), ("claim", "move, y by the matrix: the same", on(key_step, "claim")),
    ("second hash", "move, the second hash: the same", on(key_step, "plain")), ("two labels", "move, two labels for the hashes: the same", on(key_step, "copy")),
    ("echo after check", "move, a dealer's echo follows its tests: the same", both("early", "gone")), ("all echoes", "move, echoes from all dealers: the same", on(unheard, "omit")),
    ("F in the echo", "move, the echo holds all F: the same", on(unheard, "split")), ("echoes equal", "move, echoes are equal: the same", on(unheard, "split")),
    ("echoes before image, echoes before last echo", "move, echoes before the image and before the last echo: the same", on(unheard, "omit")),
    ("rho in the echo, key named", "move, the echo holds rho, with the test of the public key: a forgery", on(matrix, "plain")), ("echoes before image, key named", "move, echoes before the image, with this test: the same", on(matrix, "early")),
    ("all echoes, key named", "move, echoes from all dealers, with this test: the same", on(matrix, "omit")),
    ("old record stays", "move, the store erases nothing: the key is lost", on(erased, "store")), ("all reports", "move, reports from all new parties: the same", on(erased, "few")),
    ("report names old", "move, they name this kid: the same", on(erased, "other")), ("agreed list", "move, and an agreed list: the same", on(erased, "strangers")),
    ("agreed for this kid", "move, agreed for this kid: the same", on(erased, "handed")))
IDLE = (
    ("g in the echo", "g in the echo", on(outputs, "one")), ("failure ends", "the end at a failed test, alone", on(digit, "try") + [halves, goes_on] * 2),
    ("trees passed", "the wait of keys for trees that have passed, alone", [halves] * 2),
    ("show once", "showing once, alone", on(on_share, "again")), ("one image", "one image, alone", [matrices] * 2), ("form of images", "form and count of images", on(forms, "q", "more")),
    ("degree of images", "the degree of images, alone", on(rogue, "three")), ("all last echoes", "a last echo from each partner", on(ends, "omit")), ("last echoes equal", "equal last echoes", on(ends, "other")),
    ("value of a dealer", "the value of a dealer, alone", on(names, "keys", "same")),
    ("kid in the name", "the old kid in the name, alone", on(names, "keys", "other")), ("kid in the name, value of a dealer", "these two, while the pad reads the tag", on(names, "keys", "same")),
    ("tag in the pad", "the tag in the pad, alone", on(names, "keys", "same")), ("tags after the test", "tags after the test of F, alone", on(on_share, "tags")),
    ("rho in the echo", "rho and t in the echo, alone", on(matrix, "plain")), ("echoes before image", "echoes before the image, alone", on(matrix, "early") + on(unheard, "omit")),
    ("echoes before last echo", "echoes before the last echo, alone", on(unheard, "omit")))
HONEST = [honest(2, 2, (1, 2), [((2, 3), (1, 2))]), honest(3, 2, (1, 3), [((1, 2, 3), (2, 3)), ((4, 2, 5), (1, 3))]), honest(5, 3, (2, 4, 5), [((6, 7, 1, 2), (1, 3, 5)), ((1, 2, 3, 4, 5), (6, 7, 1))]),
          honest(9, 5, (1, 3, 5, 7, 9), [(tuple(range(6, 13)), (2, 4, 6, 8, 9))])]
print("Honest runs at 2 of 2, 2 of 3, 3 of 5 and 5 of 9, with six moves to lists of two to seven: one kid in each run, a key on [-4, 4] with even counts, the same key after each move, true packed MACs, and two signatures under T shares of each run, accepted by the verifier")
controls(check, ROWS, IDLE, HONEST, Field)
check("control: the checks of an honest run fail if the adder keeps v < 10", not honest(3, 2, (1, 3), [], below=10)(Field(0)))
check("control: under all rules a cheater that holds back its hash of coin and F gets no false share stored, in 2 of 2", not any(no_hash(Field(i)) for i in (0, 1)))
sys.exit(1 if bad else 0)
