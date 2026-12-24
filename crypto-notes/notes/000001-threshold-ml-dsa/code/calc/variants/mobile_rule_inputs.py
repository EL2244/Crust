"""The rule on old shares as messages (proofs/adaptive-mobile.md, Tables A and B, section 10).

Run:  python3 mobile_rule_inputs.py   (about two minutes)

Machines, operators, a dealer and an outsider take messages and make the tests of the tables, over an ideal design, ideal keys and a disk that keeps old copies.
Each play must fail under all rules and work with the rule of its row dropped. A play that shows or loses a key counts only while (B) holds, and one that loses it only while (A) holds, unless the play says otherwise.
No judge tests a play's claim that the life of a list should have ended: it stands in the code of the play. Four moves that work under all rules follow, as limits.
Last, random walks with two keys and a key of the adversary test Theorem 2 after each act, and secrecy at the end.
"""
import sys

from _mobile_rule_walk import *

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def p(f, *a): return [lambda w: f(w, *a)]


TABLE = (
    ("sender", "the sender of a word: the key shows", p(sender)), ("start", "the start: an approval serves twice", p(twice, "start")), ("once", "a word counts once: the same", p(twice, "once")),
    ("keys of the place", "the keys of the place: an honest move fails", p(wrong_place, "word")), ("timer of the birth", "a timer of this birth: the same", p(wrong_place, "timer")),
    ("free slot", "a free slot: the key is lost", p(slot)), ("fresh keys", "fresh keys: the key shows", p(after, "plain")), ("fresh slot key", "a fresh key in the slot: the same", p(after, "plain")),
    ("fresh string", "a fresh string for the receipt: the same", p(window, "known")), ("deadline at birth", "the deadline at birth: the same", p(deadline, "untold")),
    ("nonce", "a nonce for each write: the same", p(after, "plain")), ("no counter", "no counter in the state: the same", p(after, "counter")),
    ("one description", "one description: the key shows", p(listed_again)), ("one description", "one description, where binds on an earlier list come late: the key is lost", p(held_bind)),
    ("one description, no shared key", "one description, with the test on shared keys: the key shows", p(same_keys)), ("bounds at a take", "bounds at a take: the same", p(bounds, "take")),
    ("binding", "the binding: the key shows", p(rebound, "stranger")), ("binding, stored key", "the binding, with the key of the stored share: a second key is lost", p(rebound, "second")),
    ("one design for a key", "one design for a key on a machine: the key shows", p(two_forms)), ("key of the dealers", "the key of the dealers: the key is lost", p(two_sharings, "first")),
    ("design at a take, design at a give", "both tests of the design: the key is lost", p(designs)), ("order at a take, order at a give", "both tests of the order: the key shows", p(downward)),
    ("cold skips", "no test of orders for a cold list: the backup fails", p(cold, "stall")), ("bounds at a give", "bounds at a give: the key shows", p(bounds, "give")),
    ("step 4 at an approval", "step 4 at an approval: the key shows", p(low, "approval")), ("domain", "the domain of reports: the key is lost", p(application, "F")),
    ("an approval to give", "an approval to give: the key shows", p(borrowed, "none")), ("approval of this place, approval on this name", "one of this place and name: the same", p(borrowed, "place")),
    ("fields from the approval", "fields from the approval: the same", p(borrowed, "fields")), ("spent", "not spent: an approval serves twice", p(twice, "spent")),
    ("an approval to sign", "an approval of a message: a forgery", p(pooled, "none")), ("approval of this place, approval on this name", "one of this place and name: the same", p(pooled, "approval")),
    ("approval of this place", "one of this place, beside a second line on the machine: the same", p(twin, "approval")), ("batch of this place", "a batch of this place: the same", p(twin, "batch")),
    ("the bound dealer", "the bound dealer: the key is lost", p(imported, "stranger")), ("end of the link", "the end of the link goes with the place: the key shows", p(after, "link")),
    ("test of the share", "the test of the share: the key is lost", p(false_points)), ("one key at the store", "one key at the store: a second key is lost", p(two_keys)),
    ("test of the share, batch of this name", "the test of the share, with the session on the name of the report: the key is lost", p(false_name)),
    ("formed name", "a formed name: the key is lost", p(unwhole, "formed")), ("a new name", "a new name: no key file", p(replayed)), ("step 4 at a store", "step 4 at a store: the key shows", p(stalled)),
    ("stored at the echo", "the write before the echo: the key is lost", p(unwhole, "stored")), ("note first", "the note before the echo: the same", p(unwhole, "note")),
    ("a dealer signs in its run", "a dealer signs in its run only: the same", p(second, "request")),
    ("own echo", "the own echo before the mark: the same", p(unwhole, "own")), ("all echoes", "echoes of all others: the same", p(unwhole, "all")), ("valid echoes", "valid echoes: the same", p(unwhole, "valid")),
    ("distinct echoes", "distinct senders: the same", p(unwhole, "distinct")), ("listed key of the sender", "the listed key: the same", p(unwhole, "listed")),
    ("label", "the label, in tags and in signatures: the same", p(unwhole, "label") + p(second, "label")), ("name in an echo", "the name: the same", p(unwhole, "name")),
    ("sender in a tag, receiver in a tag", "sender and receiver in a tag: the same", p(unwhole, "reflect")), ("no word of a dealer", "no word of a dealer: the same", p(imported, "word")),
    ("the mark", "the mark: the same", p(unwhole, "mark")), ("formed report", "a formed report: the same", p(unwhole, "report")),
    ("a known key", "a known key: the key is lost", p(unknown)), ("form of the design", "the form of the design: the same", p(application, "S")), ("valid file", "a valid file: the same", p(files, "valid")), ("signed order", "the signed order: the same", p(files, "order")),
    ("form also where nothing is erased", "the form, also where nothing is erased: the same", p(second, "low")), ("lines in range", "lines in range: the key is lost, or shows", p(second, "range") + p(window, "range")),
    ("this key", "places of this key: the key is lost", p(files, "key")), ("below", "places below: the same", p(files, "below")),
    ("dealers on record", "dealers on record: the same", p(second, "record")), ("dealers stored for this key", "stored for this key: the same", p(second, "stored")),
    ("a trigger of this key", "a trigger of this key: the same", p(second, "accepted")), ("f of the dealers", "f of the dealers: the same", p(second, "f")), ("hash of the description", "the hash of K: the same", p(second, "hash")),
    ("enough dealers", "f + 1 dealers: the same", p(second, "enough")), ("distinct dealers", "distinct dealers: the same", p(second, "distinct")), ("all acknowledge", "all acknowledge: the same", p(second, "all")),
    ("distinct acknowledgements", "distinct lines of K: the same", p(second, "twice")), ("one name", "one name: the same", p(second, "names")),
    ("key in an echo", "the key in an acknowledgement: the same", p(two_sharings, "second")), ("key in the signature of a dealer", "the key in the signature of a dealer: the same", p(relayed)),
    ("key in an echo, source in an acknowledgement", "key and source in an acknowledgement: the same", p(second, "joined")), ("source in an acknowledgement", "the source, beside a false dealer: the same", p(false_source, "joined")),
    ("key in an echo, key in the signature of a dealer, dealers stored for this key", "the key in all signatures, with dealers of this key: the same", p(second, "relabel")),
    ("cold file, a cold trigger is not held", "a cold file is above nothing and is not held: the committee that serves is erased", p(cold, "file")), ("cold place", "no trigger erases a cold place: the key is lost at the deadline", p(cold, "place")),
    ("cold file", "a cold file is above nothing, where operators keep it: no later move", p(cold_kept, "serving") + p(cold_kept, "cold")),
    ("a cold trigger is not held", "a cold trigger is not held: the key shows", p(cold, "held")), ("only a higher one", "the higher trigger stays: the same", p(low, "higher")),
    ("keep trigger", "it stays with no place left: the same", p(low, "keep")),
    ("show the chain", "kept triggers are shown: the same", p(cut_off, "show")), ("keep the chain", "they stay over a restart: the same", p(cut_off, "keep")), ("the first committee on record", "the first committee on record: the same", p(far_return, "first")),
    ("end runs", "runs end: the key shows", p(abandoned)), ("end batches", "batches end: the same", p(after, "batch")), ("overwrite", "the slot is overwritten: the same", p(after, "plain")),
    ("no note", "no note at a give-up: the key is lost", p(unwhole, "give up")), ("own clock", "the own clock: the key shows", p(deadline, "clock")),
    ("receipt after the erasure", "a receipt after the erasure: the same", p(window, "cut")),
    ("last write", "the last write: the key is lost", p(restart, "old")), ("check", "the check of a share: the same, beside two faults of three", p(restart, "damage")),
    ("step 4 at a start", "step 4 at a start: the key shows", p(after, "start")), ("deadline at a start", "the deadline at a start: the same", p(deadline, "start")), ("strings at a start", "the strings of receipts at a start: the window stays open", p(strings)),
    ("ledger", "a ledger over restarts: the key shows", p(orders, "restart")), ("union of ledgers", "the union of ledgers: the same", p(clock, "ledger")),
    ("above the ledger", "an order above the ledger: the same", p(orders, "lower")), ("small step", "a small step: no later move", p(orders, "top")), ("first order", "the first order: the same", p(orders, "first")),
    ("denied entries go", "denied entries go: the same", p(poisoned, "top") + p(poisoned, "window")), ("entry after the confirmations", "an entry after the confirmations: the same", p(named, "entry")),
    ("as named", "T as named: the key shows", p(named, "T")), ("as named", "the order as given: no later move", p(named, "top")),
    ("as named, target at the top", "the order as given, with a target at the top of the ledger: the key shows", p(named, "low")),
    ("source on record", "a source on record: the key is lost", p(false_source, "moved")), ("target at the top", "a target at the top of the ledger: the key shows", p(sibling)),
    ("confirm own keys", "own keys, with two lines on one machine: the key shows", p(own_two)),
    ("confirm own keys, own line", "own keys, at operator and machine: the same", p(named, "own")), ("confirm own keys, own line", "the own hash of a receipt, at operator and machine: the same", p(window, "hashes")),
    ("twice at a confirmation, twice at a take", "no key twice, at operator and bind, in a dealing beside a read: the same", p(doubled, "dealt")),
    ("twice at a confirmation, twice at a take, twice at a give", "no key twice, at operator, bind and give, in a move beside a read: the same", p(doubled, "move")),
    ("twice at a confirmation", "no key twice, at the operator, in a dealing beside control: the same", p(doubled, "dealt", True)),
    ("twice at a confirmation, twice at a give", "no key twice, at operator and give, in a move beside control: the same", p(doubled, "move", True)),
    ("kind and key in a confirmation", "kind and key in a confirmation: the same", p(crossed, "key")), ("bind before the confirmation", "the binding before the confirmation: the same", p(crossed, "untold")),
    ("a bind accepts no committee", "a bind accepts no committee: the key is lost", p(bound_false)),
    ("entry on words of the source", "an entry on words of the source: no later move", p(entered, "top") + p(entered, "cold") + p(entered, "window")),
    ("cold operators answer", "the operators of a cold committee answer: the key shows", p(far_return, "ledger")), ("windows below a kept trigger", "windows below a kept trigger: the same", p(stale)),
    ("confirm the deadline", "the deadline of the birth: the same", p(named, "deadline")),
    ("confirm once, one description", "one confirmation for a birth, with one description: the same", p(named, "again")),
    ("all confirm", "all confirm: the same", p(named, "all")), ("operator of the line", "the operator of the line: the same", p(named, "line")), ("on its hash", "on its hash: the same", p(named, "hash")),
    ("windows", "lower windows have closed: the key shows", p(clock, "own")), ("windows at a cold source", "windows at a cold source: the same", p(clock, "cold")),
    ("receipts by the own entry", "receipts by the own entry: the same", p(clock, "entry")), ("hash of a receipt", "the hash of a receipt: the same", p(window, "valid")),
    ("description of the ledger", "the description of the ledger: the same", p(window, "desc")), ("distinct receipts", "distinct lines: the same", p(window, "distinct")), ("formed count", "a formed count: the same", p(window, "count")),
    ("all lower committees", "a trigger goes to all lower committees: the key shows", p(orders, "hand")), ("hand the chain", "with the chain: the same", p(cut_off, "hand")),
    ("a dealer asks all", "a dealer asks all: the key shows", p(named, "dealer")), ("fresh dealing", "fresh coins for each dealing: the same", p(dealt_twice)), ("one design at the dealer", "one design at the dealer: an application erases a committee", p(two_designs)),
    ("rising dealings", "rising orders at the dealer: the key shows", p(dealt_again, "both")), ("rising dealings, above the ledger", "rising orders, with an order above the ledger: the same", p(dealt_again, "order")),
    ("rising dealings, a dealer tells earlier committees, the ledger again with the dealing", "rising orders, with both tellings of the ledger: the same", p(dealt_again, "told")),
    ("the ledger again with the dealing", "the ledger again with the dealing: the same", p(dealt_again, "early")), ("a dealer tells earlier committees", "it tells earlier committees at the join: no second dealing", p(dealt_again, "stall")),
    ("no key from a trigger", "no key from a trigger: a false key is taken", p(outsider)),
    ("B over all time", "the premise (B) counts over all time: the key shows", p(premise, "B over all time")), ("triggers by key", "the premise (A) reads triggers of one key: the key is lost", p(premise, "triggers by key")))

IDLE = (("no shared key", "the test on shared keys alone", p(same_keys)),
        ("own line", "the own line at the machine", p(named, "own") + p(window, "hashes")),
        ("twice at a take", "the test at a take on a key that stands twice", p(doubled, "dealt") + p(doubled, "move")), ("twice at a give", "the same test at a give", p(doubled, "move") + p(doubled, "move", True)),
        ("stored key", "the key of the stored share alone", p(rebound, "second")), ("design at a take", "one test of the design", p(designs)), ("design at a give", "the other", p(designs)),
        ("order at a take", "one test of the order", p(downward)), ("order at a give", "the other", p(downward) + p(older_source)), ("role", "the role of an approval", p(kept, "role")),
        ("batch of this name", "a session on the name of the report", p(other_name) + p(false_name)), ("test of the share", "the test of the share alone, beside key files", p(false_name)), ("erase the run", "the erasure of a dealer's run", p(kept, "run")),
        ("drop approvals", "the end of approvals", p(kept, "approvals")), ("sender in a tag", "the sender in a tag alone", p(unwhole, "reflect")), ("receiver in a tag", "the receiver alone", p(unwhole, "reflect")),
        ("confirm once", "one confirmation alone", p(named, "again")),
        ("approval on this name", "the name of an approval alone", p(borrowed, "place") + p(pooled, "approval") + p(kept, "approvals")))

LIMITS = (("untold", "places that got points and were never told their list outlive a higher trigger, and reads of them count under (B)"),
          ("stalled", "places that stall in key generation do the same"),
          ("approved", "a run that was approved before a higher order was given ends, and the abandoned list of that order does the same"),
          ("next", "the next move ends that list"))

controls(check, TABLE, IDLE, HONEST, World)
for how, text in LIMITS:
    check("limit, under all rules: " + text, limit(World(), how))
walks(check)
print("rows with a play: %d, plays: %d, idle rows: %d, limits: %d" % (len(TABLE), sum(len(r[2]) for r in TABLE), len(IDLE), len(LIMITS)))
sys.exit(bool(bad))
