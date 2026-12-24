"""The tables of inputs of the lasting key that signs in the finalize vote (proofs/freshet-lasting.md, Tables A to D), played on messages.

Run:  python3 code/calc/run.py variants/lasting_votes_inputs.py   (about six minutes)

Key, nonce, test, challenge and signature have their full size, and the stock verifier of the package cryptography judges each signature.
The dealer, links and identity signatures are ideal, and the online steps of another form are a stand-in that gives the share of z on a pass.
Labels have ten residues for each of nine primes, and locks, token and seeds lie in one field of 61 bits.
Each play must fail under all rules and work with the rules of its row dropped.
"""
import sys

from _lasting_votes_more import *

failed, R = [], lambda rules, text, fn, *a, n=2, **kw: (rules, text, [play(fn, *a, **kw)] * n)


def report(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    failed.extend([] if holds else [name])


A = [R("size", "five validators at f = 1, two blocks: the key", split, N=5, C=(5,)),
     R("points", "a prime that is a party's number: the key", plain, primes=(7,) + PRIMES[:-1], **SEVEN),
     R("slots", "a slot at a party's point: three polynomials of s1", slot, n=1),
     R("kappa", "three slots at f = 1: no signature beside a silent party", wide),
     R("options apart", "marks with section 5, the cheater leads in turn: no signature in views 4 to 24", pair, n=1),
     R("degree of Xi", "Xi of degree f: the key", plain),
     R("fresh Xi", "one Xi for a batch: the key", plain),
     R("fresh locks", "one set of polynomials for all views: the challenge is known ahead", six_views, n=1),
     R("dealer of batches", "a batch from a cheater: the key", false_batch, n=1),
     R("dealer of locks", "locks from a cheater: the challenge is known ahead", false_locks, n=1),
     R("no other form", "steps of a base on a batch of this form: the key", other, FORM, n=3),
     R("batch of this form", "bodies from a batch of a base: the key", other, "base", n=3),
     R("context of another form", "a base signs a proposal: a block with no vote is final", other_final),
     R("handed once", "forged identity keys, marks, a restart and the batch again: the key", marked, "again"),
     R("locks handed once", "forged identity keys, six polynomials, the locks again: the key", six_locks, "late", True),
     R("mark stored", "a restart after a mark: two salts on one attempt", clean, "restart")]
B = [R("link of hashes", "hashes planted by the network: the key", shown, "link", n=4),
     R("signed post", "a post changed by the network: an honest speaker is named", posts, "table", n=1),
     R("post names the attempt", "a post of another attempt: the same", posts, "replay", n=1),
     R("paths at the adder", "values off the root: the honest adder is named", posts, "off the root", n=1),
     R("signed sum", "sums changed by the network: the same", posts, "sum", n=1),
     R("sum names the roots", "two roots of one speaker: the same", posts, "two roots", n=1),
     R("sum names the attempt, sum names the roots", "sums of another attempt: the same", posts, "old sum", n=1)]
C = [R("leader tests records", "a false accept for the honest leader: its view fails", handed, n=1),
     R("T hashes at the leader", "a row that passes at the leader only: each honest leader loses its view", for_one, n=1),
     R("view of the block", "a new block that names an earlier view: the key", earlier),
     R("view of the block", "a new block that names a later view: the key", later, n=4),
     R("view in a repeat, name at each step", "forged identity keys, marks, a repeat that names its view: the key", false_repeat),
     R("cut never falls", "an old finalization after a clean skip: the key", old_final),
     R("start", "a start of the leader's choice: the key", relist, "start"),
     R("start is defined", "a list before the record: the key", relist, "undefined"),
     R("lane", "the lane of the view before: the key", relist, "lane"),
     R("places", "old places after a true start: the key", relist, "places"),
     R("place of the attempt", "old attempts at true places: the key", relist, "attempts"),
     R("epoch of the batch", "the batch of the epoch before: the key", relist, "epoch"),
     R("no start in an empty block", "the start of a block with no list: the key", relist, "empty"),
     R("first record", "a late record of an accept: the key", second_record, n=3),
     R("whole chain", "a final block that comes late: the key", gap, n=4),
     R("first block above", "late marks of a clean skip: the key", late_clean),
     R("final chain", "a start from blocks that are not final: two salts on one attempt", branch, n=4),
     R("no list again", "a last block that is proposed again: the key", again),
     R("batches in the block", "two batches under one digest: a refused response opens", sidecar, "response", n=4),
     R("batches in the block", "the same: the key", sidecar, "key", n=4),
     R("block in d1", "split votes: the challenge is known before the lock is full", picks, "split", n=1),
     R("one block, first share once", "two notarized blocks: the leader takes the second challenge", picks, "twice", n=1),
     R("position of a record", "an accept at position 0, read as the last: the key", record, "zero", n=4),
     R("attempt of a record", "the accept of position 2 as position 1: the key", record, "attempt", n=3),
     R("hashes of a record", "any polynomial: the key", record, "any"),
     R("f + 1 hashes", "a polynomial on the cheater's hash: the key", record, "planted"),
     R("kept hashes in a record", "hashes from the block: the key", record, "handed", n=1),
     R("no vote without hashes", "voters that hold no hash after a restart and a late batch: the key", lacks, n=3),
     R("bit", "the reject row as an accept: the key", record, "bit"),
     R("T marks", "2f marks: two salts on one attempt", clean, "few"),
     R("distinct marks", "one mark three times: the same", clean, "repeat"),
     R("mark signed", "plain nullify votes as marks: the same", clean, "plain"),
     R("mark names the view", "marks of an earlier view: the same", clean, "other"),
     R("mark names the epoch", "marks of the epoch before: the same", clean, "epoch"),
     R("no mark after a vote", "marks of parties that voted: the same", clean, "before"),
     R("no vote after a mark", "votes of parties that marked: the same", clean, "after"),
     R("degree of phi", "a polynomial of degree f + 1: a chosen challenge", chosen, "degree", n=1),
     R("form of phi", "coefficients above the field: the same", chosen, "form", n=1),
     R("T signatures, own key", "any polynomial: the same", chosen, "any", n=1),
     R("own key", "forged identity keys, any polynomial: the same", chosen, "own", n=1),
     R("no bodies without the key", "forged identity keys, a restart and a late batch: the same", chosen, "no key", n=1),
     R("phi in d2", "forged identity keys, two polynomials: the key", two_polys),
     R("second share once", "forged identity keys, six polynomials: the key", six_locks, "late"),
     R("salt", "no salt in mu: the challenge is known ahead", no_salt, n=1),
     R("mu", "mu from a message: the key", copy, "mu"),
     R("w", "w from a message: the key", copy, "w"),
     R("first pick", "the pick from a message: the key", copy, "skip"),
     R("all attempts or none", "a vote with no bodies in the lock: a refused response opens", filler, "response", n=4),
     R("all attempts or none", "the same: the key", filler, "key", n=4),
     R("all earlier seeds", "the last seed only: the key", old_body, n=4),
     R("cover of z", "no cover: a refused response opens", refused),
     R("v under the key", "collectors, bare test values: two of one attempt show", bare),
     R("second lock", "forged identity keys, two polynomials, bodies outside the lock: the key", two_polys),
     R("no finalize after nullify", "a skipped block is signed", skipped, "finalize", n=3),
     R("no nullify after finalize", "the same", skipped, "then nullify", n=3),
     R("late only if final", "the same", skipped, "late", n=3),
     R("floor", "the same, once the record of votes is cut", skipped, "floor", n=3),
     R("distinct in a nullification", "the same, on a cheater's marked and plain votes", skipped, "kinds", n=3),
     R("verify", "any string as a signature: a fork", fork, "signature", n=1),
     R("T signatures", "a restart, and a notarization with the cheater's signature alone: a fork", false_notarization),
     R("distinct in a notarization", "the same, with this signature three times: a fork", false_notarization, 3),
     R("distinct beside a token", "a token of the cheater with its signature three times: a fork", fork, "thrice", n=1),
     R("T signatures beside a token, checks beside a token", "the token beside another block: a fork", fork, "few", n=1),
     R("f + 1 token hashes", "a token on the cheater's hash: a fork", fork, "hashes", n=1),
     R("marks", "forged identity keys, no marks: the key", marked, "plain"),
     R("holds the batches", "the same, a voter that has restarted: the key", marked, "restart"),
     R("marks in place", "marks on later lists, the cheater leads in turn: no signature in 16 views", ahead, n=1),
     R("marked leader is silent", "two blocks in one view, then blocks with no list: no list in the lane again", shut_lane, n=1),
     R("cut keeps marks", "forged identity keys, a cut that drops marks: the key", marked, "plain"),
     R("free on a test", "forged identity keys, any polynomial frees: the key", marked, "free", n=4),
     R("position to free", "the same, position 0, read as the last: the key", marked, "zero", n=4),
     R("attempt to free", "the same, the accept of position 2 as position 1: the key", marked, "attempt", n=4),
     R("free once", "the same, a list frees twice: the key", marked, "twice", n=4)]
D = [R("link of a vote", "a vote in the name of an honest party: the key", points, "forged", n=3),
     R("whole vote at a collector", "short votes first: no outcome in four views", short_first, n=1),
     R("checks of the lock", "false rows and no checks: the key", points, "rows", n=3),
     R("T points", "2f points: the key", points, "few", n=3),
     R("attempt of a repair", "an attempt that the request names: the key", points, "named", n=4),
     R("position of a repair", "position 0, read as the last: the key", shown, "zero", n=3),
     R("count of shown", "no row for position 1: the key", shown, "short", n=3),
     R("degree of a shown row", "a row of degree 2f + 1: the key", shown, "degree", n=3),
     R("kept hashes in an answer", "hashes from the request: the key", shown, "handed", n=3),
     R("T hashes", "2f hashes: the key", shown, "planted", n=4),
     R("fit at assembly", "false points of v: more than f views are late", slow, "v", n=1),
     R("tags of the token", "a false row of the token: the search finds none", no_token, n=1),
     R("hashes at assembly", "a false post: no repair and no signature", table, n=3),
     R("answer names its position", "answers of position 1 for position 2: honest rows are named", answers, "replay", n=3),
     R("answer names d2", "answers of view 1 in later views: the same", answers, "view", n=1),
     R("own ask", "other rows than it asked with: the same", false_ask),
     R("f + 1 tags", "f tags reject: the same", answers, "tags", n=1),
     R("fit of answers", "f + 1 answers among seven: an honest speaker is named", answers, "shift", n=1),
     R("true labels", "a false row that is not yet named: the same", answers, "labels", n=1),
     R("late answers", "one honest answer is late: nobody is named", answers, "late", n=1),
     R("adder named on the posts", "false values of a speaker: the honest adder is named", posts, "values", n=1)]
IDLE = [R("one block", "one proposal for a view", picks, "twice", n=1),
        R("first share once", "one use of the first share", picks, "twice", n=1),
        R("one finalize", "the stored finalize vote", six_locks, "finalize", n=1),
        R("own seed", "the own seed in a repair", other_point),
        R("sum names the attempt", "the attempt in the adder's signature", posts, "old sum", n=1),
        R("columns", "the test on columns", slow, "row", n=1),
        R("second lock", "the second lock, beside true identity keys", skip_one, n=2),
        R("T signatures beside a token", "the count of signatures beside a token", fork, "few", n=1),
        R("checks beside a token", "the checks beside a token", fork, "few", n=1),
        R("length of a recorded row", "the length of a recorded row", long_row, n=1),
        R("view in a repeat", "the view in a repeat", false_repeat, n=1),
        R("name at each step", "the name at each step", false_repeat, n=1),
        R("no late token", "the token in late bodies", late_token)]

TEN = dict(N=10, f=3, C=(8, 9, 10))
low = lambda kw: kw | dict(C=tuple(range(1, kw.get("f", 1) + 1)))      # Open reads the lowest numbers first
HONEST = ([play(calm, silent=s, **kw) for kw in ({}, SEVEN, TEN) for s in (False, True)] + [play(calm, collectors=(2, 3)), play(with_skip), play(with_marks), play(life), play(life), play(loose), play(off_place)]
          + [play(lying, part, **(low(kw) if part in ("token", "lock") else kw)) for kw in ({}, SEVEN, TEN) for part in ("v", "row", "z", "token", "lock")] + [play(bad_post, how) for how in ("values", "silence")] + [play(short_votes)])

controls(report, A + B + C + D, IDLE, HONEST, make=World)
lists = [r for r in TALLY if r[2]]
print("     honest runs: %d views that made a new block final, %d with a list, %d signatures, %d lists that reject, %d misses of the format, %d lists that nobody answers, %d views with a repair" % (len(TALLY), len(lists), *(sum(r[0] == k for r in lists) for k in ("signature", "reject", "miss", "unheld")), sum(r[1] > 0 for r in lists)))
print("     rows with a play: %d, %d, %d and %d in Tables A to D; idle rows: %d" % (len(A), len(B), len(C), len(D), len(IDLE)))
report("with tokens in late bodies the token opens with no honest finalize vote in its view, on a block that is final already", play(late_token, True)(World(0, ["no late token"])) and not play(late_token, True)(World(0)))
report("with marks and without section 5 the move on the two options leaves signatures after view 3", not pair(World(0), skip=False))
won = [play(marked, "plain", marks=False)(World(i)) for i in range(2)]
report("the limit on forged identity keys: with no marks on attempts a false token under T identity keys gives the key under all rules, in %d of 2" % sum(won), any(won))
won, none = ([play(forged_skip, k)(World(i)) for i in range(2)] for k in (True, False))
report("the same limit: with clean skips one forged mark beside the cheater gives the key under all rules, in %d of 2, and no forged mark in %d" % (sum(won), sum(none)), any(won) and not any(none))
report("the limit of marks: a leader that shows two blocks in each of its views costs the lane its next view each time, under all rules", shut_lane(World(0), each=True))
sys.exit(bool(failed))
