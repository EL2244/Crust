"""The caller of a coordinator in majority Moulin, and tests inside its steps (proofs/moulin-majority.md, section 11): parties that take messages, and plays for the rows of Tables C and D.

Run:  python3 moulin_lead_inputs.py   (under a minute)

The parts are in the modules _moulin_lead_*.py. Judge, Note, Choose, the rule for three rounds, the tag test, frames, tags, complaints, disclosure and replay run on a small field.
The engine of a batch, hashes, the KEM and signatures are ideal. A batch has six rounds and four attempts, and its audit bounds one sum of dithers.
A response is a nonce plus a challenge times the key in the small field, and no ML-DSA verifier runs. Where a key or a response can show, shares are linear forms and the rank of the view decides.
The rows of Table B on coordinators, channels and replies are played here too. Table E of that section lists the outcomes.
"""
import sys

from _moulin_lead_base import *
from _moulin_lead_plays import *

P = lambda f, *a: lambda net: f(net, *a)
C = lambda what, form, *runs: lambda net: keyed(net, form, *runs)[what]
NAMED, OVER, NONE, LATE = "an honest party is named or paired with another", "more failed sets than the bound", "no set is left", "an honest party counts as late"
PASS, EMPTY, MISS, KEY = "three spoiled batches pass the audit", "a failure leaves no finding", "more than five misses in three rounds for one request", "the key shows"
FORGED, OPEN, COUNTS = "a forgery", "coins between honest parties open", "a message with no honest start counts as signed"
TABLE = (
    ("a reply comes from its coordinator", "B", NAMED, [P(replies, "key")]), ("a reply names its channel, a reply names its batch", "B", NAMED, [P(replies, "run")]), ("a reply names its phase", "B", NAMED, [old_phase]),
    ("a reply names its channel", "B", LATE + ", on an old reply to round 1", [first_reply]), ("a reply names its round", "B", LATE, [P(replies, "round")]), ("the tag of a channel", "B", LATE, [P(crowd, False)]), ("the task names this line", "B", LATE, [borrowed]),
    ("End names its batch", "B", NAMED, [other_end]), ("one run for each channel", "B", LATE, [task_again]),
    ("a coordinator from the list", "B", LATE, [P(crowd, False)]), ("a cap for each coordinator", "B", LATE, [P(crowd, True)]),
    ("a cap for each description", "B", LATE, [shared]), ("the caps fit the room", "B", LATE, [liars]), ("no memory before the task", "B", LATE, [greetings]), ("a channel expires", "B", LATE + ", by tasks that were held back", [held_tasks]),
    ("the description has the hash of the operator", "C", NAMED, [P(low_list, "reports")]), ("f from the description", "C", NAMED, [lower_f]),
    ("tr from the operator", "C", LATE, [P(misnamed, "own")]), ("its key gives tr", "C", LATE, [P(misnamed, "own")]), ("the file is signed", "C", LATE, [P(misnamed, "sig")]),
    ("the file is on this description", "C", LATE, [P(misnamed, "old")]), ("a report comes under the link key", "C", LATE, [P(misnamed, "link")]), ("T reports", "C", LATE, [P(misnamed, "few")]),
    ("reports of distinct lines", "C", LATE, [P(misnamed, "again")]), ("T lines on one report", "C", LATE, [P(misnamed, "mixed")]), ("reports are on this description", "C", LATE, [P(misnamed, "other")]),
    ("no file of higher order", "C", LATE + ", on a naming that is out of date", [outdated]), ("a higher file ends the work", "C", LATE, [later]),
    *(("a file that is taken " + r, "C", "the work ends with no move", [P(false_higher, how)]) for r, how in (("is signed", "sig"), ("has its description", "desc"), ("gives tr", "own"))),
    *(("the description has the hash of the operator, " + r, "C", NAMED, [P(low_list, how)]) for r, how in (("tr from the operator", "own"), ("its key gives tr", "own"), ("the file is signed", "sig"))),
    ("a new state for each committee", "C", NAMED, [stale, P(stale, {4, 5, 6, 7, 8})]), ("findings from its own batches", "C", NAMED, [told]),
    ("sets from Choose", "C", OVER, [same_set]), ("one batch at a time", "C", OVER, [at_once]),
    ("the hedge in a salt", "C", PASS + ", on a source that is known", [P(salts, known(b"known"), "dodge", b"known")]), ("the hedge in a salt", "C", EMPTY + ", the same", [P(salts, known(b"known"), "grind", b"known")] * 3),
    ("rid in a salt", "C", PASS + ", on a source that repeats", [P(salts, again, "dodge")]), ("rid in a salt", "C", EMPTY + ", the same", [P(salts, again, "grind")] * 3),
    ("the number in a salt", "C", PASS + ", the same", [P(salts, equal, "dodge")]), ("fresh bytes in a salt, the hedge in a salt", "C", PASS, [P(salts, known(b""), "dodge", False)]),
    ("salts stay secret until sent", "C", PASS, [P(salts, early, "dodge", False)]),
    ("the link key of the line", "C", NAMED, [P(frames, "key")]), ("the clock in a channel", "C", NAMED + ", on a source that repeats", [P(whole, "draws"), P(whole, "counter")]),
    ("bytes of the coordinator in a channel, the clock in a channel", "C", LATE, [P(old_frames, False)]), ("the line in a channel, a reply names its receiver", "C", LATE + ", on a source that repeats", [twin]),
    ("one batch on a reading", "C", NAMED + ", on a coarse clock and a source that repeats", [P(whole, "coarse")]),
    ("one batch on a reading, a reply names its batch", "C", NAMED + ", on two committees and a source that repeats", [two_desks]),
    *(("the clock in a channel, " + r, "C", NAMED + ", by the frames of one party", [P(old_frames, True)]) for r in ("the frame names the batch", "rid names the batch")),
    ("the frame names this coordinator", "C", NAMED, [between]),
    ("the frame names the phase", "C", NAMED, [P(frames, "phase")]), ("the frame names the round", "C", NAMED, [P(frames, "round")]),
    ("a notice is silence", "C", NAMED, [P(notices, x) for x in ("refusal", "restart", "lost")]), ("names are read on the set of the task", "C", NAMED, [helper]),
    ("complaints come first", "C", OVER, [last_reply]), ("Note once", "C", NONE, [misfit]), ("Note before Choose", "C", NONE, [misfit]),
    ("a retry keeps the name", "C", MISS, [P(retries, "bytes")]), ("counts from its own log", "C", MISS, [P(retries, "counts")]),
    ("the batch of its own role", "C", LATE, [both_roles]), ("one phase at a time", "C", OVER, [two_phases]),
    ("its own clock", "C", LATE, [false_time]), ("it waits less than the parties", "C", LATE, [P(slow, False)]), ("a batch lives long enough", "C", LATE, [P(slow, True)]),
    ("it retires a batch in time", "C", LATE, [old_batch]),
    ("T and f from the share", "D", KEY, [lower]), ("lines of the description, it holds the pair key", "D", KEY, [outside]), ("T lines", "D", FORGED, [P(few, [1, 2, 3, 4, 5])]), ("each line once", "D", FORGED, [P(few, [1, 2, 3, 4, 5, 5])]),
    ("2f + 1 holders", "D", "a false value opens", [short]), ("exactly T signers", "D", FORGED, [P(no_signer, 2), P(no_signer, 3)]),
    ("the role from the own batch", "D", FORGED, [P(as_helper, 2), P(as_helper, 3)]), ("the tag test", "D", "a false share is stored", [P(shifted, T) for T in (2, 3, 5)]),
    ("no coins after the task, coins are erased at the task", "D", KEY, [C("key", "plain", ("move", 3))]), ("a party that shows coins stops", "D", KEY, [C("key", "plain", ("move", 1))]),
    ("no coins in a batch, coins are erased in a batch", "D", OPEN, [C("coins", "plain", ("batch", 1))]), ("no coins in a signed run", "D", OPEN, [C("coins", "signed", ("move", 1))]),
    ("no coins in a signed run, no coins beside kept secrets", "D", KEY, [C("key", "kept", ("move", 9), ("move", 1))]),
    ("no coins in a batch, no coins beside kept secrets", "D", KEY, [C("key", "kept", ("batch", 9), ("batch", 1))]),
    ("a dispute is signed", "D", KEY, [P(disputed, "none")]), ("the link key of the receiver", "D", KEY, [P(disputed, "key")]), ("a dispute is read on the own record", "D", KEY, [P(disputed, "record")]),
    ("one coin opens", "D", KEY, [P(disputed, "all")]), ("a party that discloses stores nothing", "D", KEY, [lambda net: all(disclosed(net, "before"))]),
    ("no disclosure after the last echo, the seed is erased with the last echo", "D", KEY, [lambda net: all(disclosed(net, "after"))]),
    ("pairs are disjoint", "D", NAMED, [two_pairs]), ("no identified end", "D", NAMED, [named_end]), ("the count", "D", NAMED, [no_count]),
    ("a sharing of the key", "D", COUNTS, [P(counted, [1, 2, 3, 4, 5], True)]), ("T signers", "D", COUNTS, [P(counted, [1, 2])]), ("signers of its committee", "D", COUNTS, [P(counted, [1, 2, 9, 10, 11])]))
IDLE = [(r, r, p) for r, p in (
    ("bytes of the coordinator in a channel", [P(old_frames, False)]), *((r, [P(old_frames, True), P(whole, "draws")]) for r in ("the frame names the batch", "rid names the batch")),
    ("fresh bytes in a salt", [P(salts, known(b""), "dodge", False), P(salts, again, "dodge", False)]),
    ("no coins beside kept secrets", [C("key", "kept", ("move", 9), ("move", 1)), C("key", "kept", ("batch", 9), ("batch", 1))]), ("coins after both rounds", [C("key", "plain", ("move", 0))]),
    ("bytes of the party in a channel", [old_tasks, held_tasks, P(crowd, False), borrowed]), ("a copy is dropped", [P(frames, "copy")]),
    ("a reply names its batch", [P(replies, "run"), two_desks]), ("a reply names its receiver", [twin]), ("the line in a channel", [twin]),
    *((r, [outside, P(outside, [0, 1, 2, 3, 4])]) for r in ("lines of the description", "it holds the pair key")),
    *((r, [C("key", "plain", ("move", 3))]) for r in ("no coins after the task", "coins are erased at the task")),
    *((r, [C("coins", "plain", ("batch", 1))]) for r in ("no coins in a batch", "coins are erased in a batch")),
    *((r, [lambda net: all(disclosed(net, "after"))]) for r in ("no disclosure after the last echo", "the seed is erased with the last echo")))]
IDLE.append(("the hedge in a salt", "the hedge in a salt, on a source that repeats bytes which nobody else holds", [P(salts, g, aim) for g in (again, known(b"")) for aim in ("dodge", "grind")] + [P(salts, equal, "dodge")]))
TOTAL = dict(lives=0, failures=0, signed=0)


def lives(T, N, f, j, helpers, three, count=25):
    """Cheaters at random places move at random beside a noisy network. Each life ends in a signature, names no honest party and keeps the bound."""
    def run(net):
        ok = True
        for _ in range(count):
            w = World(net, T, N, [int(i) for i in net.rng.choice(range(1, N + 1), j, replace=False)], f, host=1)
            ok &= w.life(Noisy(), 60, 2, helpers, three) == "signed" and not (w.named() or w.late() or w.over()) and all(any(x.values()) for x in w.failures())
            TOTAL.update(lives=TOTAL["lives"] + 1, failures=TOTAL["failures"] + len(w.failures()), signed=TOTAL["signed"] + w.signed)
        return ok
    return run


def inner(net):
    same = lambda x: x and x[0] == x[1]
    full = list(range(1, 6))
    return (session(net, 5, 8, 2, (1, 2), full, full, (3, 4, 5)) == "signed" and session(net, 3, 5, 2, (1, 2), full, [1, 2, 3], (3,)) == "signed" and same(move(net, 3, 0)) and same(move(net, 2, 0))
            and all(keyed(Net(7), form, ("move", 9), ("batch", 9), ("move", 9)) == dict(key=False, coins=False, ends=3) for form in ("plain", "signed", "kept"))
            and disclosed(Net(7), "") == (True, False) and disclosed(Net(7), "before") == (False, True)
            and keyed(Net(7), "plain", ("move", 1), ("move", 9)) == dict(key=False, coins=True, ends=1) and counted(net, full, begun=(3, 4, 5)) and not counted(net, full, begun=(3, 4)))


if __name__ == "__main__":
    failed = []

    def check(name, good):
        print("%s  %s" % ("ok  " if good else "FAIL", name))
        failed.extend([] if good else [name])

    sizes = ((3, 5, None, 1, 0, False), (3, 5, None, 1, 0, True), (5, 8, None, 2, 0, False), (5, 8, None, 2, 0, True), (7, 10, None, 3, 0, False), (7, 10, None, 3, 2, True), (3, 6, 2, 1, 0, False), (3, 7, 2, 2, 0, False))
    controls(check, [(r, "%s, without %s: %s" % (t, r, what), p) for r, t, what, p in TABLE], IDLE, [lives(*x) for x in sizes] + [inner, on_reports])
    print("lives %(lives)d, failed sets %(failures)d, signatures %(signed)d" % TOTAL)
    print("rows %d, plays %d, idle rows %d" % (len(TABLE), sum(len(x[3]) for x in TABLE), len(IDLE)))
    sys.exit(bool(failed))
