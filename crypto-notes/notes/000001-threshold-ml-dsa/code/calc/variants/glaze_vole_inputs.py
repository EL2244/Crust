"""A toy of Glaze with proofs by vector OLE (proofs/glaze-vole.md): signers that take messages and make the tests of Tables A to E, and the moves of cheaters with a lying coordinator.

Run: python3 glaze_vole_inputs.py   (from code/calc/variants; needs numpy; two processes, about three minutes)

Links, runs, starts, batches, leaves, trees over sums and the check of a call run as written, at the small sizes of _glaze_vole_stores.py and _glaze_vole_pool.py.
Ideal: base transfers, the coins of a pool with its last check, nonces and shares (linear forms), steering (a hash). Some plays take ideal batches, where a cheater names all values.
Each play fails under all rules and works with the rule of its row dropped. A play that needs luck gets several groups or batches. The play on the tag of the store takes one write to the store of an honest party, which the model bars.
"""
import multiprocessing
import sys

from _glaze_vole_pool_plays import *

bad = []


def check(name, ok):
    bad.extend([] if ok else [name])
    print("ok  " if ok else "FAIL", name, flush=True)


def at(play, *a, n=4): return [tries(n, play, h, *a) for h in (1, 3)]
def few(play, *a): return at(play, *a, n=2)


OFF = "the test is off"
TABLE = sp.TABLE + [
    ("row", "A, the level from code: " + OFF, at(lists, "level")), ("one kind", "A, one kind of proof: a leaf is picked after the toss", at(better, "kind")),
    ("store tag", "A, the tag of the store, against one write: a release on a false kappa", at(written)), ("restart", "A, a restart ends each pool: the share shows", at(resumed, n=8)),
    ("unseen bytes", "A, unseen bytes in a block: the same", at(known_bytes)),
    ("ends older, kept store, name sid", "A and C, the end of the older chain, the kept store and the label in a name together: a digit is set after the toss", at(digit, "chain", n=8)),
    ("ends older, kept store, name sid", "A and C, the same on ideal batches: " + OFF, at(late_batch, "chain")),
    ("verifiers", "C, the count of verifiers from the row: " + OFF, at(ringed, "count")), ("ring order", "C, their order from the set: the same", at(ringed, "order")),
    ("positions once", "C, the next unused positions: a difference of two directions shows", at(twice, "block") + at(twice, "block", "shared")),
    ("ended at prover", "C, batches that have ended at the prover: kappa shows", at(open_batch)),
    ("pool once", "C, each step of a pool once: " + OFF, at(list_twice)), ("V equal", "B, equal values alone: Delta shows after a search", [tries(1, offline, 1)]),
    ("own pair", "C, the own pair of commitments: " + OFF, at(known_toss, "own")), ("all lists", "C, one message from each prover before the secret opens: the same", at(known_toss, "late")),
    ("ended by now", "C, batches that have ended at the verifier: a digit is set after the toss", at(digit, "ahead")),
    ("ended by now", "C, the same on ideal batches, for a leaf and for the values of the call: " + OFF, at(late_batch, "ahead") + at(late_batch, "call")),
    ("all secrets", "C, one secret for each member: the same", at(known_toss, "all")), ("secret opens", "C, a secret opens its commitment: the same", at(known_toss, "open")),
    ("ready", "D, no block before the check: " + OFF, at(false_share, "ready")), ("approved", "D, approval: a release with none", at(forged, "none")),
    ("fresh block", "D, one Commit: a difference of two directions shows", at(twice, "commit")), ("prove once", "D, one Prove: the same", at(twice, "prove")),
    ("score once", "D, one Score: under a third of the latents are left", at(scored_again)), ("admissible", "D, admissible challenges: a verdict reads kappa", few(spiked)),
    ("expand", "D, the challenge from its string: a release for another message", at(forged, "expand")), ("steer", "D, the pick equals the scored string: the same", at(forged, "steer")),
    *[(x, "D, %s: the challenge is chosen" % text, at(chosen, how)) for x, text, how in (("bind once", "one Reveal", "again"), ("own pad", "the own commitment to a pad", "own"), ("all seeds", "one seed for each member", "all"),
      ("seed opens", "a seed opens its commitment", "open"), ("sum opens", "the sum opens to the root", "sum"), ("sum place", "its place from the attempt", "place"))],
    *[(x, "D, %s: %s" % (text, OFF), at(lists, how)) for x, text, how in (("score count", "the count of scores", "more"), ("own score", "the own score", "own"), ("window", "the window", "window"))],
    ("masks", "D, masks of the check: the witness shows", few(searched, "none")), ("own weights", "D, a weight for each constraint: " + OFF, at(shifted, "weights")),
    ("chi score", "D, the weights hash score and share: the same", at(hashed)), ("chi late", "D, they hash the values of the call: the same", at(late_values)),
    ("all messages", "D, one message from each prover: the same", at(false_share, "omit")), ("differences", "D, the counts of differences: the same", at(shifted, "short")),
    ("coefficients, sums end", "D, the count of coefficients and the end of the sums together: the same", at(shifted, "top")),
    ("leaf opens", "D, the leaf opens: the same", at(shifted, "leaf") + at(shifted, "leaf", "shared")), ("kept roots", "D, roots from memory: the same", at(shifted, "roots")),
    ("kept names", "D, names from memory, on ideal batches: the same", at(late_batch, "names")), ("listed score", "D, the listed score: the same", at(shifted, "listed")),
    ("equation", "D, the equation: the same", at(shifted, "junk") + at(shifted, "junk", "shared")), ("own share", "D, the own share: the same", at(false_share, "own")), ("link sum", "D, the sum of the shares: the same", at(false_share, "sum")),
    *[(x, "D, %s: a higher score is picked after the toss" % text, at(better, how, n=6)) for x, text, how in (("places", "the place of a leaf", "place"), ("kept kappa", "differences for kappa from memory", "kappa"),
      ("own challenge", "the own challenge", "challenge"), ("numbers", "numbers from the set", "number"))],
    *[(x, "D, under V1 to V3, %s: %s" % (text, OFF), at(ringed, how)) for x, text, how in (("label list", "the list in the label", "split"), ("pair count", "one pair for each member", "extra"), ("own listed", "the own pair", "own"),
      ("second window", "the window", "true"), ("list of answer", "the score from this list", "stale"))],
    ("label content", "D, the content in the label: a mask serves twice", at(two_pools, n=6)),
    ("listed share", "D, under V1 to V3, the listed share: " + OFF, at(false_share, "listed")),
    ("private trees", "E, private positions under private trees: the values of a batch show", at(on_shared)), ("draws named", "E, draws name their batch: the noise of one among many shows", few(many_names)[:1]),
    ("closed", "E, slices from closed batches: kappa shows", few(not_closed)), ("each opened", "E, each verifier has opened: a place of the noise shows", at(not_opened)),
    ("one counter", "E, one counter: a difference of two values of kappa shows", few(two_sets)), ("name new, kept store", "E, a new name and the kept store together: a digit is set after the toss", at(digit, "name")),
    ("masks once", "E, new masks for each check: the witness shows", few(searched, "two")),
    ("count, sums end", "E, the count of masks and the end of the sums together, on ideal batches: " + OFF, at(other_masks, "more")),
]
IDLE = sp.IDLE + [
    *[(x, text + " alone", few(digit, "chain") + few(digit, "name")) for x, text in (("ends older", "the end of the older chain"), ("kept store", "the kept store"), ("name sid", "the label in a name"))],
    *[(x, text, few(odd_names, how)) for x, text, how in (("kind", "the kind of a named step", "kind"), ("inside", "names inside a batch", "inside"), ("no tree", "no name under a tree", "tree"), ("pool store", "one store for a pool", "store"))],
    ("all pairs", "one pair of commitments for each member", few(between, "pairs")), ("list tag", "the tag at List", few(between, "list")), ("prove tag", "the tag at Prove", few(between, "prove")),
    *[(x, text, few(idle_block, how)) for x, text, how in (("all pads", "the count of commitments to pads", "pads"), ("kept pick", "the test on the attempt", "pick"), ("range", "the range of scores", "range"), ("answer once", "one Answer", "twice"))],
    *[(x, text, few(shifted, "junk") + few(known_toss, "late")) for x, text in (("chi toss", "the toss in the weights"), ("chi content", "the content in the weights"), ("chi early", "the early differences in the weights"))],
    ("label attempt", "the attempt in the label", few(views, "attempt")), ("label pool", "the pool in the label", few(ringed, "links")),
    ("coefficients", "the count of coefficients alone", few(shifted, "top")), ("count", "the count in a name alone", few(other_masks, "more")), ("sums end", "the end of the sums alone", few(shifted, "top") + few(other_masks, "more")),
    ("mask store", "masks from the store of the pool", few(other_masks, "store")), ("masks ended", "masks from ended batches", few(other_masks, "open")),
]


def honest(row, cheats, form, count):
    def run(net):
        K = Group(net, row, cheats, form).fill()
        count.append([Pool(K.fill(), S).make().sign() for S in ((None, (1, 2, 4)) if row[1] > 3 else (None, None))][-1])
        return not net.refused and not net.won()
    return run


def work(job):
    rules, _, plays = (TABLE + IDLE)[job[0]]
    net = World(job[1], rules.split(", ") if job[2] else ())
    return bool(plays[job[1]](net)), net.met, net.refused


def ahead():
    """Runs all plays in two processes, on the seeds that controls() gives them, and hands it the results."""
    jobs = [(a, i, gone) for a, row in enumerate(TABLE + IDLE) for i in range(len(row[2])) for gone in (False, True)]
    with multiprocessing.get_context("fork").Pool(2) as pool:
        done = dict(zip(jobs, pool.map(work, jobs, 1)))

    def replay(a, i):
        def play(net):
            out, net.met, net.refused = done[a, i, bool(net.drop)]
            return out
        return play
    rows = [(rules, text, [replay(a, i) for i in range(len(plays))]) for a, (rules, text, plays) in enumerate(TABLE + IDLE)]
    return rows[:len(TABLE)], rows[len(TABLE):]


if __name__ == "__main__":
    signed = []
    controls(check, *ahead(), sp.HONEST + [honest(row, cheats, form, signed) for row in KEYROWS for cheats in ((), (2,), (1, 2)) for form in ("pairwise", "shared")], World)
    check("%d honest pools released %d times" % (2 * len(signed), sum(signed)), sum(signed) > 0)
    print("%d rows with a play, %d without, %d failed" % (len(TABLE), len(IDLE), len(bad)))
    sys.exit(1 if bad else 0)
