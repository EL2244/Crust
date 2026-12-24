"""The forms of enrolled pads as messages between parties. It covers the tests of Table A and the moves of Table B in proofs/enrolled-pads-commitments.md, and the tests of Tables A to C and the moves of Table D in proofs/enrolled-pads-board.md. It also covers two further forms. In the first, a dealer posts copies of the pads with their pins, and candidates sign an acknowledgement of this first post. In the second, candidates post tags of short rows in place of trees.

Run: python3 enrol_forms_inputs.py   (numpy; about four minutes)
Real: the steps and tests of parties, reader and board, and shares, pads, offsets, pins and the polynomials of proofs, over a field of 32,003 elements with 12 columns, of which a proof opens 2.
Ideal: the KEM, signatures, trees and the range test. A verifier tests all columns, and the view holds the opened ones only.
Plays on secrecy run on linear forms, where the sample behind a tag is uniform and the rank of the view decides. The others run on values.
Each play runs at two sizes, under all rules, where it must fail, and with the rules of its row dropped. T of N is the size of both committees, unless the play says otherwise.
"""
import sys
from _enrol_forms_marks import *


def check(text, ok): print(("ok   " if ok else "FAILED ") + text, flush=True)
def both(f, *a, sizes=((2, 3), (3, 4))): return [lambda n, s=s: f(n, *s, *a) for s in sizes]
def low(how): return both(degrees, how, sizes=((3, 4, 1), (5, 7, 2)))


FORMS = (form(), 0, None), (ACK, 0, None), (TAGS, 0, None), (MARKS, 2, None), (form(approve="block", marks=True), 0, None), (ONE, 0, None), (LOW, 0, 1)
HONEST = [lambda n, a=a: calm(n, a[0], 3, 4, {4}, a[1], a[2], {2}) for a in FORMS] + [lambda n, a=a: hidden(n, a[0], 3, 4, *a[1:]) for a in FORMS] + both(mended)
KEY, LOST, STOP = "a sum on the key shows", "an honest party has no true share", "no output ends"
FALSE, GONE, OTHER, TOOK = "a false share moves on", "the key is lost", "another committee is formed", "an honest party takes a false share"
TABLE = (
    ("form stated", "posts state form and code: " + KEY, both(coded, "code", sizes=((3, 4), (4, 5))) + both(coded, "form", sizes=((3, 4), (4, 5)))),
    ("first post noted", "the first post is noted (one row, an older view): " + KEY, both(pins, "older")), ("first post noted, salts of copies from the seed", "the note and the salts (two rows, one view): " + KEY, both(pins, "same")),
    ("salts of copies from the seed", "salts of copies from the seed: " + STOP, both(waits, "salts")), ("whole deal noted", "the whole deal is noted: " + STOP, both(waits, "whole") + both(forgets)),
    ("flags in the first post", "the flags in the first post: honest parties leave with no share", both(places, "shift", sizes=((3, 4), (4, 5)))), ("first post in the weights", "the first post in the weights: " + TOOK, both(places, "absorb")),
    ("stops waiting", "a dealer stops waiting: " + STOP, both(waits, "late")), ("dealer tests acks", "a dealer tests signatures: " + STOP, both(waits, "junk")),
    ("point at a candidate", "a candidate forms the point: " + LOST, both(copies, "candidate")), ("pin tested", "a candidate tests the pin: " + LOST, both(copies, "pin")),
    ("ack names the post", "the signature names the first post: " + LOST, both(copies, "swap")), ("key of an ack", "the key from the named post: " + LOST, both(copies, "key")),
    ("acks hold", "signatures hold: " + LOST, both(copies, "junk")), ("signed or opened", "each entry is signed or opened: " + LOST, both(copies, "skip")),
    ("columns equal copies", "columns equal the copies: " + LOST, both(copies, "columns")), ("open rows are zero", "rows of the open set are zero: " + LOST, both(copies, "open")),
    ("quotient if signed", "the quotient of a signed block: " + LOST, both(copies, "signed")), ("quotient if opened", "the quotient of an opened block: " + LOST, both(copies, "opened")),
    ("point at a verifier", "a verifier forms the point: " + LOST, both(copies, "verifier")), ("claim tests pins", "the claim tests pins: a place that was read stores a false share", both(copies, "read")),
    ("matrices formed", "matrices from the code: the key is computed from the board", both(gadget)), ("label part", "the part in the label: " + KEY, both(shown, "one")),
    ("first record lists tags", "the first record lists tags: " + KEY, both(shown, "six")), ("tree reads the statement", "the statement in the streams of the tree: " + KEY, both(shown, "six")),
    ("tree from the seed", "the tree from the seed: " + STOP, both(waits, "tree")), ("tags compared", "a dealer compares tags: " + STOP, both(waits, "tag")),
    ("range on new pairs", "the range on new pairs: " + TOOK, both(tagged, "new")), ("range on old pairs", "the range on old pairs: " + TOOK, both(tagged, "old")),
    ("new tags formed", "new tags from the named posts: " + TOOK, both(tagged, "new tags")), ("own tags formed", "own tags from the record: " + TOOK, both(tagged, "own tags")),
    ("target", "the target of the linear test: " + TOOK, both(tagged, "target")), ("weights hash the root", "weights hash the root: " + TOOK, both(tagged, "fit")),
    ("degrees of the tests", "degrees of the tests: " + TOOK, both(tagged, "high")),
    ("form allows", "the form allows lasting keys: " + STOP, both(named, "form")), ("key check", "the check of a lasting key: a live naming on which nobody can deal", both(named, "key")),
    ("lasting signature", "the signature on both keys: " + KEY, both(named, "mixed")), ("seals a lasting entry", "a dealer seals: " + KEY, both(leaks, "one")),
    ("key from the naming", "the key from the naming: " + KEY, both(leaks, "later")), ("seeds from the seed", "the seed tree from the seed: " + KEY, both(leaks, "one")), ("mask grows", "the degree of the mask grows: " + KEY, both(lambda *a: any(leaks(*a) for _ in range(4)), "mask")),
    ("label use", "the use in labels: " + KEY, both(leaks, "one")), ("label receiver", "the receiver in labels: " + KEY, both(leaks, "receiver")), ("label description", "the description in labels: " + KEY, both(leaks, "twice")),
    ("label dealer, piece at the claim", "the dealer in labels, and good keys only: " + KEY, both(copied, "same")),
    ("label source, label description, piece at the claim", "source and description in labels, and good keys only: " + KEY, both(copied, "made up")),
    ("point follows corrections", "the point follows the corrections: " + LOST, both(sealed, "point")), ("closed formed", "closed positions from the last hash: " + LOST, both(sealed, "closed")),
    ("encapsulates again", "a verifier encapsulates again: " + LOST, both(sealed, "kem")), ("degree of u", "the degree of u: " + LOST, both(sealed, "degree")), ("u meets y", "u meets the y: " + LOST, both(sealed, "y")),
    ("hash of u", "the hash of u: " + LOST, both(sealed, "late")), ("quotient of a sealed tree", "the quotient of a sealed tree: " + LOST, both(sealed, "quotient")),
    ("no lasting key open", "the bar on lasting entries in an open set at a verifier: " + LOST, both(sealed, "open")),
    ("piece at the claim", "pieces meet u at the claim: " + LOST, both(sealed, "piece")), ("hash at the claim", "keys meet their hashes at the claim: " + STOP, both(barred, "hash")),
    ("complains", "a party complains: " + STOP, both(barred, "none")), ("complaint signed", "the signature on a complaint: " + STOP, both(barred, "junk")),
    ("signature covers the deal", "the signature covers the whole carried deal: " + STOP, both(barred, "copy")),
    ("complaint keeps its signature", "a complaint is stored with its signature: " + STOP, both(barred, "restart")),
    ("distinct closed positions", "distinct closed positions: " + FALSE, both(shifted, "open") + both(shifted, "same")), ("piece in a complaint", "shown pieces meet u: " + FALSE, both(shifted, "piece")),
    ("deal made the source", "the carried deal made the source: " + FALSE, both(shifted, "deal")), ("rest of the carried deal", "the rest of the carried deal: " + FALSE, both(shifted, "rest")),
    ("complaint once", "each complaint once: " + FALSE, both(shifted, "twice")), ("complaint of dealer", "complaints of the dealer only: " + FALSE, both(shifted, "other")),
    ("no complaint with pointer", "no complaint beside a pointer: " + FALSE, both(shifted, "pointer")),
    ("record lists sealed roots, count of sealed parts", "the entry in the record lists sealed roots, and the count of sealed parts: " + FALSE, both(unlisted)), ("complaint states K", "a complaint states the own committee: " + GONE, both(stated)),
    ("list of claims", "the list of claims: " + KEY, both(claims)), ("first record listed", "a first record enters the list: " + KEY, both(second)),
    ("description has the hash", "the description has the named hash: " + LOST, both(changes, "word")), ("no claim due", "no change of key before a claim: " + LOST, both(changes, "due")),
    ("places erased first", "no change of key before places are erased: " + STOP, both(changes, "places")),
    ("no word open", "no change of key while a word is open: " + GONE, both(hasty, "way") + both(hasty, "record")), ("description at a change", "no change of key on a false description: " + GONE, both(hasty, "description")),
    ("path ends in the field", "the path ends in the field for namings: " + KEY, both(blocks, "post")),
    ("word on the dealer", "the word on the dealer of a first record: the true record is refused", both(comes_first)),
    ("vote names K", "a vote names its committee: " + KEY, both(foreign)), ("item of one committee", "the item belongs to one committee: " + GONE, both(pruned)), ("deals on the live naming", "a place may deal on the live naming: " + STOP, both(overtaken)),
    ("drops acks of the open set", "a dealer drops signatures from its open set: " + STOP, both(waits, "open")), ("voter forms the hash", "a voter forms the hash of the block: " + KEY, both(blocks, "root")),
    ("board tests the name", "the board tests the name of its record: " + GONE, both(marked, "record")), ("a false deal counts", "each reader counts a false deal as an approval, dropped at one reader: claims from two outputs", both(apart)),
    ("a used slot stays", "the board keeps an item that used its slot: claims from two outputs", both(apart, True)),
    ("board wrote", "the board wrote the mark: " + GONE, both(marked, "post")), ("mark states K", "the mark states the own committee: " + GONE, both(marked, "other")),
    ("committee holds naming", "the hash of a committee covers its naming: " + GONE, both(marked, "hash")), ("mark after the next output", "the mark follows the next output: " + GONE, both(marked, "soon")),
    ("belongs by what it states", "an item belongs to what it states: " + GONE, both(marked, "signer")),
    ("nothing after the mark, no mark at a claim", "nothing after the mark, and no mark at a claim: a claim from a dropped naming", both(revived, 0) + both(revived, 1)),
    ("record has the name", "record and headers hash to the name: " + OTHER, both(joins, "all")), ("headers name the naming, committee fits the record", "headers name the naming, and the committee fits the record: " + OTHER, both(joins, "naming")),
    ("enrolments have their hashes, committee fits the record", "enrolments have their hashes, and the committee fits the record: " + OTHER, both(joins, "posts")),
    ("vote by the row approve", "a vote follows the row approve: " + KEY, both(blocks, "vote")), ("one naming in a block", "one naming in a block, where a voter then tests the first only: " + KEY, both(blocks, "two")), ("T votes", "T votes: " + KEY, both(blocks, "few")),
    ("distinct voters", "distinct voters: " + KEY, both(blocks, "twice")), ("keys of voters", "keys of voters from the description: " + KEY, both(blocks, "keys")),
    ("vote names the block", "a vote names its block: " + KEY, both(blocks, "replay")), ("votes in the item", "votes stand in the list: " + GONE, both(aside)),
    ("order above the live one", "a block meets the row on order numbers: " + KEY, both(shared, BLOCK)),
    ("order above the live one", "the same row, beside one cheater fewer, at N = T + 2: " + KEY, both(shared, BLOCK, "restart", sizes=((3, 5), (4, 6)))),
    ("order above the live one, store before the vote", "the same row, and the store before a vote, beside one cheater fewer, at N = T + 1: " + KEY, both(shared, BLOCK, "restart", sizes=((3, 4), (4, 5)))),
    ("base by degree", "the base from the degree: " + FALSE, low("base")), ("open bound at a dealer, empty bound in a naming", "the bounds on the open set and on empty entries, where the application approves too many such entries: " + KEY, low("empty")), ("naming holds degree", "the degree in the hash of a naming: " + KEY, low("naming")),
    ("degree below T", "the degree lies below the threshold: " + KEY, both(degrees, "below", sizes=((3, 5, 2), (5, 7, 2)))), ("committee holds degree, record fits the degree", "the degree in the hash of a committee, and the record fits it: a claim from one deal", low("committee")),
    ("word at this place", "the word at this place: " + KEY, both(carried, "word")), ("carried naming", "the carried naming has the hash in the header: " + TOOK, both(carried, "hash")),
    ("one naming for each number", "one naming for each order number: " + KEY, both(shared, ONE)),
)
IDLE = (("first post signed", "the signature on a first post", both(guessed, "name")), ("naming approved", "the approval of its naming", both(guessed, "naming")),
    ("mask of the linear test", "the mask of the linear test", both(shown, "six")),
    ("label source, label position", "source and position in labels", both(leaks, "twice") + both(copied, "same")), ("label dealer", "the dealer in labels alone", both(copied, "same")),
    ("work", "the work", both(sealed, "lazy")), ("hash in a complaint", "the hashes of shown keys", both(shifted, "guess")),
    ("nothing after the mark", "the stop after the mark alone", both(revived, 0) + both(revived, 1)), ("no mark at a claim", "the wait for no mark at a claim alone", both(revived, 0) + both(revived, 1)),
    ("open bound at a dealer", "the bound on the open set at a dealer alone", low("empty")), ("empty bound in a naming", "the bound on empty entries alone", low("empty")),
    ("record lists sealed roots", "sealed roots in the record alone", both(unlisted)), ("count of sealed parts", "the count of sealed parts alone", both(unlisted)),
    ("waits for complaints", "the wait for complaints", both(barred, "early")), ("both keys", "both keys in the entry", both(changes, "copy")), ("fresh seed", "a fresh seed at the claim", both(seeded)),
    ("headers name the naming, enrolments have their hashes", "the tests on headers and enrolments, beside the record", both(joins, "naming") + both(joins, "posts")),
    ("committee fits the record", "the test of the committee on the record alone", both(joins, "naming") + both(joins, "posts")),
    ("order above the live one", "the row on order numbers alone, beside one cheater fewer, at N = T + 1", both(shared, BLOCK, "restart", sizes=((3, 4), (4, 5)))),
    ("store before the vote", "the store before a vote alone", both(shared, BLOCK, "restart", sizes=((3, 4), (4, 5), (3, 5), (4, 6)))), ("open bound at a verifier", "the bound on the open set at a verifier", low("open")),
    ("name test on a carried naming", "the test of Name at a reader of one post", both(carried, "name")),
    ("committee holds degree", "the degree in the hash of a committee alone", low("committee") + low("record")), ("record fits the degree", "the test of the record on the degree alone", low("committee") + low("record")))

if __name__ == "__main__":
    pick_ = lambda rows: [x for x in rows if not sys.argv[1:] or any(a in x[0] for a in sys.argv[1:])]
    controls(check, pick_(TABLE), pick_(IDLE), HONEST if not sys.argv[1:] else (), World)
