"""Hosts, operators and users of majority and helped Moulin (proofs/moulin-majority.md, section 11): parties that take messages, and plays for the rows of Tables A and B.

Run:  python3 moulin_hosts_inputs.py   (one to three minutes)

The parties are in the modules _moulin_hosts_*.py. Key runs, batches, phases, hashes and signatures are ideal. Shares are linear forms, and the rank of the view
decides whether the key shows. A play runs at 3 of 5, with one cheater in majority Moulin and two in helped Moulin, unless it says otherwise.
The key is lost if no honest host holds a true share, and rests on a cheater if fewer than T do. It cannot move if fewer than T lines, corrupt ones counted,
hold a share with its ML-KEM key, or if no order is higher. Honest runs and walks ask for T honest holders.
Plays also restart hosts, and call the steps of operators in the order that they like. Crashes, faults of a store and sources that repeat are named where they occur.
"""
import sys
from collections import Counter

from _moulin_hosts_more import *

B = lambda f, *a: [lambda net, form=form: f(net, form, *a) for form in ("majority", "helped")]
KEY, LOST, FORGED, FALSE, STUCK, LATE = "the key shows", "the key is lost", "a forgery", "a user takes a key of the adversary", "the key cannot move", "a share outlives its committee"
THIN = "the key rests on a cheater"
OWN, UNDER = "the own key at the own line", "approvals under their description"
TABLE = (
    ("new keys for each naming, an empty old name", "A", FALSE, B(imported, "")),
    ("keys from the named operators", "A", KEY, B(swapped, "make")), ("the naming in the word of a key", "A", KEY, B(carried, "make")),
    *((r + ", " + also, "A", KEY, B(play, "move")) for r, play in (("keys from the named operators", swapped), ("the naming in the word of a key", carried)) for also in (OWN, "a word from each new line")),
    ("T and f from the naming", "A", KEY, B(lowered, "move") + B(lowered, "make")),
    ("the order from the naming", "A", STUCK, B(top, "move") + B(top, "make")), ("tr from the naming", "A", KEY, B(other_key)),
    ("above the ledger", "A", "the serving committee retires", B(back, "failed")), ("its own word", "A", "the serving committee retires", B(back, "failed")),
    ("a key generation writes no ledger", "A", "an honest move fails", B(pumped)), ("exactly one own key", "B", "an honest move fails", B(shown)),
    ("new keys for each naming", "A", "an honest move fails", B(reused)),
    ("no approval after a give up", "A", "a target that was given up takes the key", B(given_up, "again")),
    ("no weak hash", "A", FORGED, B(collided)), ("the link key of a line", "A", FALSE, B(user, "link")), ("T reports", "A", FALSE, B(user, "few")), ("T of the description", "A", FALSE, B(user, "T")),
    ("distinct lines", "A", FALSE, B(user, "again")), ("one report", "A", FALSE, B(user, "mixed")), ("the hash of the description", "A", FALSE, B(user, "hash")),
    ("the key comes from the reports", "A", FALSE, B(user, "key")), ("a file never stands for reports", "A", FALSE, B(user, "file")),
    ("a verifier forms the string", "A", "a key file passes as a message", B(raw)),
    ("sender", "B", "a forgery; the key shows", B(unsent, "sign") + B(unsent, "give")), ("new keys for each naming, keys serve one description", "B", STUCK, B(copied, "far")),
    ("a counter in the channel", "B", "a withdrawn message is signed; a target that was given up takes the key; on a source that repeats", B(replayed, "sign", "stuck") + B(replayed, "move", "stuck")),
    ("fresh bytes in the channel, a counter in the channel", "B", "a withdrawn message is signed; a target that was given up takes the key", B(replayed, "sign", "start") + B(replayed, "move", "start")),
    ("each word once and in order", "B", "a withdrawn message is signed; a target that was given up takes the key", B(replayed, "sign", "") + B(replayed, "move", "")),
    ("new keys for each naming, keys serve one description, no key in both", "B", STUCK, B(copied, "both")),
    ("new keys for each naming, record at an approval to make, a share of another key stays", "B", LOST, B(recorded, "make")),
    ("new keys for each naming, record at an approval to take, a share of another key stays", "B", LOST, B(recorded, "take")),
    ("signature of a file at an approval", "B", "a false share is stored", B(planted, "sig")), ("description of a file at an approval", "B", "a false share is stored", B(planted, "desc")),
    ("the key comes from the file", "B", "a false share is stored", B(planted, "key")),
    ("signature of a file at a take", "B", LOST, B(false_file, "sig")), ("description of a file at a take", "B", LOST, B(false_file, "desc")),
    ("the file gives tr", "B", "another key is stored", B(planted, "tr")), ("the name comes from the share, " + UNDER, "B", "a forgery; the key shows", B(beside, "sign", "name") + B(beside, "give", "name")),
    ("the share gives tr", "B", "a forgery; the key shows", B(beside, "sign", "tr") + B(beside, "give", "tr")),
    ("higher order at a host, a file at an approval is taken", "B", "the serving committee retires", B(back, "source")),
    ("higher order at a host", "B", "at an equal order the old committee keeps its shares and signs", B(level)), ("a file at an approval is taken", "B", LATE, B(seen)),
    ("context of 255 bytes", "B", FORGED, B(domain, "long")), ("first byte", "B", LOST, B(domain, "byte")), ("no call takes mu", "B", LOST, B(domain, "mu")),
    ("no higher file at an approval, no higher file at a task, no higher file at a write, a file at an approval is taken", "B", LATE, B(lower, "")), ("an approval of the run", "B", KEY, B(unsent, "none")), ("role, " + UNDER, "B", KEY, B(misused, "role")),
    ("new description in an approval", "B", KEY, B(misused, "new")), ("name in an approval of a run, " + UNDER, "B", KEY, B(beside, "give", "")),
    ("a start spends the approval", "B", "an approval serves twice", B(spent, "")), ("a refused task spends none", "B", "an honest move fails", B(spent, "refused")),
    ("a share is read whole", "B", KEY, B(parts)), ("an approval of the message, a phase ends with its approval", "B", FORGED, B(unapproved, "")), ("an approval is on the noted name, " + UNDER, "B", FORGED, B(beside, "sign", "")),
    ("an approval is on this message", "B", FORGED, B(unapproved, "other")), ("the set in an approval", "B", "a set signs that its honest signers did not name", B(sets)),
    ("a phase ends with its approval", "B", "a withdrawn message is signed", B(withdrawn, "live")), ("new keys for each naming, the old name comes from the approval", "B", FALSE, B(imported, "store")),
    ("no share at a write", "B", LOST, B(twice, "both")), ("retiring ends runs, the key is on disk at a write, no higher file at a write", "B", LATE, B(lower, "open")),
    ("the write comes before the echo", "B", THIN, B(torn, "crash")), ("the mark holds the name, marks under their description", "B", THIN, B(torn, "name")),
    ("a report needs the mark", "B", "a user takes a key that fewer than T honest hosts hold", B(unmarked)), ("a file on a batch of its sharing, batches under their description", "B", LOST, B(impostor)),
    ("the report comes from the store", "B", LOST, B(domain, "report")), ("a file needs the mark", "B", THIN, B(torn, "")),
    ("the whole public key", "B", LOST, B(false_file, "near")), ("the higher file stays", "B", LATE, B(lower, "swap")), ("only lower orders retire", "B", LOST, B(false_file, "own")),
    ("retiring ends approvals, retiring ends batches", "B", "a retired committee signs", B(retired)), ("retiring ends batches", "B", "a retired committee signs its old key file", B(open_phase)),
    ("a give-up ends approvals", "B", "a target that was given up takes the key", B(given_up, "kept")),
    ("a give-up ends runs, the key is on disk at a write", "B", "a share is written after its target was given up", B(dropped)), ("a give-up keeps a share", "B", LOST, B(abandoned)),
    ("a damaged share stands", "B", LOST + ", on faults of reading that pass", B(twice, "damaged")),
    ("new keys for each naming, a give up picks its target, only bound keys go", "B", STUCK, B(copied, "give up")), ("only bound keys go", "B", STUCK, B(unbound)),
    ("new keys for each naming, no report without the old name", "B", FALSE, B(imported, "again")),
    ("approvals die at a start", "B", "an approval serves twice; a withdrawn message is signed", B(spent, "start") + B(withdrawn, "start")), ("batches die at a start", "B", KEY, B(restored)),
    ("a start retires first", "B", LATE, B(cut)))
IDLE = [(r, r, p) for r, p in (
    ("keys serve one description", B(copied, "far")), ("a word from each new line", B(two_faced) + B(swapped, "move") + B(carried, "move")), ("a give up picks its target", B(copied, "give up")), ("no word after a give up", B(given_up, "word")), ("fresh bytes in the channel", B(replayed, "sign", "start") + B(replayed, "move", "start")),
    ("signature of a file at a user", B(user, "sig")), ("description of a file at a user", B(user, "desc")), ("no higher file at an approval", B(lower, "")),
    ("no higher file at a task", B(lower, "")), ("no higher file at a write", B(lower, "") + B(lower, "open")), ("an empty old name", B(imported, "")),
    ("no key in both", B(copied, "both")), ("no share at an approval", B(twice, "late")), ("no share at a task", B(twice, "early")), ("record at an approval to make", B(recorded, "make")), ("record at an approval to take", B(recorded, "take")),
    ("the file names the old description", B(planted, "old")),
    ("the old name comes from the approval", B(imported, "store")), ("the key is on disk at a write", B(lower, "open") + B(dropped)), ("a share of another key stays", B(recorded, "make") + B(recorded, "take")),
    ("retiring ends approvals", B(retired)), ("retiring ends runs", B(lower, "open")), ("a give-up ends runs", B(dropped)),
    ("an approval of the message", B(unapproved, "")), ("no report without the old name", B(imported, "again")),
    (OWN, B(swapped, "move") + B(carried, "move")), (UNDER, B(beside, "sign", "name") + B(beside, "give", "name") + B(misused, "role") + B(beside, "give", "") + B(beside, "sign", "")),
    ("the name comes from the share", B(beside, "sign", "name") + B(beside, "give", "name")), ("role", B(misused, "role")), ("name in an approval of a run", B(beside, "give", "")),
    ("an approval is on the noted name", B(beside, "sign", "")), ("the mark holds the name", B(torn, "name")), ("marks under their description", B(torn, "name")),
    ("a file on a batch of its sharing", B(impostor)), ("batches under their description", B(impostor)))]
IDLE += [(r, r + ", in a resharing", B(play, "move")) for r, play in (("keys from the named operators", swapped), ("the naming in the word of a key", carried))]
IDLE += [(r, r + ", on the plays of its joined rows", p) for r, p in (
    ("new keys for each naming", B(imported, "") + B(imported, "store") + B(imported, "again") + B(recorded, "make") + B(recorded, "take") + B(copied, "far") + B(copied, "both") + B(copied, "give up")),
    ("only bound keys go", B(copied, "give up")), ("higher order at a host", B(back, "source")), ("retiring ends batches", B(retired)),
    ("a phase ends with its approval", B(unapproved, "")))]
IDLE += [(r, r + ", on a store that follows each step", p) for r, p in (
    ("approvals die at a start", B(current, spent, "start") + B(current, withdrawn, "start")), ("batches die at a start", B(current, restored)))]
IDLE += [(r, r + ", if the new operators give up too", B(given_up, how, True)) for r, how in (("no approval after a give up", "again"), ("a give-up ends approvals", "kept"))]
HONEST = [honest("majority", [("abcdX", 3), ("aefgY", 3), ("abcefgZ", 5)]), honest("majority", [("abcdeXY", 5), ("abc", 3), ("defX", 3)]),
          honest("helped", [("abcXY", 3), ("aefZV", 3), ("abcdefX", 4)], 2), honest("helped", [("abX", 2), ("cdY", 2), ("ace", 3)], 1), behind("majority"), behind("helped")]

if __name__ == "__main__":
    bad = []

    def check(text, ok):
        print("ok  " if ok else "FAIL", text)
        ok or bad.append(text)

    controls(check, [(r, "%s, %s: %s" % (t, r, out), p) for r, t, out, p in TABLE], IDLE, HONEST)
    ends = [late_approvals(Net(s), form) for s, form in enumerate(("majority", "helped"))]
    check("a limit under all rules (specs/moulin-majority.md, section 11): approvals after a higher target has finished, the serving committee retires, and that target holds the key: %d of 2" % sum(ends), all(ends))
    check("signatures in the honest runs: %d of %d" % (sum(map(bool, SIGNED)), len(SIGNED)), all(SIGNED))
    count = Counter()
    ends = [walk(s, form, count) for s in range(40) for form in ("majority", "helped")]
    check("80 walks with %(runs)d resharings that dealt, of which %(marked)d left a mark and %(moves)d got a key file (in %(walks)d walks), %(files)d signatures on key files and %(signatures)d on messages: no claim fails" % count, not any(ends))
    for rules in ("keys from the named operators, " + OWN, "role, " + UNDER, "the name comes from the share, " + UNDER, "a file on a batch of its sharing, batches under their description",
                  "a give-up keeps a share", "batches die at a start"):
        print("     walks without", repr(rules), "in which a claim fails:", sum(bool(walk(s, form, Counter(), rules.split(", "))) for s in range(10) for form in ("majority", "helped")), "of 20")
    print("rows %d, plays %d, idle %d" % (len(TABLE), sum(len(p) for *_, p in TABLE), len(IDLE)))
    sys.exit(1 if bad else 0)
