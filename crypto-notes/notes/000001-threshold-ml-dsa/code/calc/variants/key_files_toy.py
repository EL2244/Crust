"""Key files as messages.

Run:  python3 key_files_toy.py   (about three minutes)

Hosts, operators, a dealer and outsiders take messages and make their tests, over an ideal design, ideal keys and a disk with faults.
Each play must fail under all rules and work with the rule of its row dropped. Plays keep the bounds of the claims unless their text says otherwise.
Last, random walks pick acts, subsets and faults within the bounds and test three claims after each act, and secrecy at the end.
"""
import sys

from _key_files_requests import *
from _key_files_walk import walk

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def chain(w, design, T, N, cheats, again):
    """A first key, three moves on shared and new hosts with the tests of operators, and erasure. Hosts and operators restart after each part if again is set."""
    hs = hosts(w, N, size=3)
    both = lambda *x: (restart(*x, power=True), [h.op.reboot() for h in x]) if again else None
    pick = lambda x: x[:N - cheats] + [None] * cheats
    if design == "G":
        D, A, words = dealt(w, pick(hs), T, "G")
        receive(A, D.deal(desc=A.desc, words=words)), A.store(b"d")
        A.each(None, lambda h, i: h.mark(at=i, echoes=[], word=D.word()))
        A.file = A.filed()
    else:
        A = first(w, pick(hs), T, design=design)
    ok = hs[0].op.announce(key=A.key, file=A.file, desc=A.desc, answers=A.answers(hs[0].op.ask(), True)) and Outsider(w, "user").accept(key=A.key, hash=A.hash, file=A.file)
    for n in range(3):
        w.now += 10
        B = Com(w, pick(hs if n != 1 else hosts(w, N, "n")), T, w.now, A.key, A.file, design, duty=True)
        both(*B.hosts())
        reshare(A, B, words=B.confirms()), B.store(b"r")
        both(*B.hosts())
        B.mark(B.echoes(B.name))
        B.file = must(B.filed())
        for h in A.hosts() + B.hosts():
            h.op.hand(file=B.file, desc=B.desc, answers=B.answers(h.op.ask())), h.finish()
        both(*A.hosts())
        ok = ok and signs(B) and not signs(A) and all(h.tell()[i]["word"] == "wiped" for h, i in A.p.values()) and h.show(key=A.key) == B.file
        A = B
    return ok and not lost(w, A.key) and not shows(w, A.key)


def blocked(w):
    """A silent place blocks the file. The old shares sign on, a retry on new places ends, and its file erases the stalled target. A lost copy of public data is written again."""
    hs, A = three(w)
    B = target(A, hosts(w, 2, "n") + [None])
    reshare(A, B), B.store(b"r"), B.mark(B.echoes(B.name)[:2])
    ok = not B.filed() and signs(A)
    C = move(A, hosts(w, 3, "c"), step=2)
    hand(C.file, hs + B.hosts())
    for h in C.hosts():
        del h.disk.d["data", A.key, H(w.data[A.key[0]])]
    ok = ok and not signs(C) and all(h.restore(at=i, data=w.data[A.key[0]]) for h, i in C.p.values())
    return ok and signs(C) and not signs(B) and all(h.op.do("drop", key=A.key, hash=H(w.data[A.key[0]])) and h.op.do("retire") for h in hs)


def slipped(w):
    """A slip has put the source ahead of the clocks, and the key moves on to the next number. A head that fails for good is closed on the higher file, and a stalled key is ended."""
    hs, A = three(w)
    [h.op.enlist() for h in hs]
    B = move(A, hosts(w, 3, "n"), step=w.now + 5000)
    hs[0].disk.dead.add(("head", 0)), restart(hs[0])
    C = Com(w, hosts(w, 3, "c"), 2, B.desc["number"] + 1, A.key, B.file, duty=True, slip=[B.file], ask=B)
    reshare(B, C, words=C.confirms()), must(C.end(b"r"))
    for h in hs + B.hosts():
        h.op.hand(file=C.file, desc=C.desc, answers=C.answers(h.op.ask())), h.finish()
    hs[0].told(**must(hs[0].op.closing(at=0, desc=A.desc, j=1, key=A.key, answers=[]))), hs[0].finish()
    K = Com(w, hs, 2)
    generate(K), K.store(b"g", [1, 2]), K.give_up([3])
    [(h.op.ending(key=K.key, hash=K.hash), h.finish()) for h in hs]
    return signs(C) and not signs(B) and all(h.op.do("retire") for h in hs)


P = play
HONEST = [P(chain, d, T, N, c, r) for d, T, N, c in (("A", 2, 3, 0), ("A", 2, 3, 1), ("A", 3, 5, 2), ("B", 2, 4, 1), ("G", 2, 3, 1)) for r in (False, True)] + [P(blocked), P(slipped)]
LOST, KEY, STALE, STALL = "the key is lost", "the key shows", "a secret outlives the file", "an honest step stalls"
TABLE = (
    ("channel", "a word comes on the channel: " + KEY, [P(false_word)]), ("this start", "a word is for this start: " + LOST, [P(late_word)]), ("once", "a word comes once: " + STALL, [P(again)]),
    ("named place", "a word names the keys of its place: " + STALL, [P(race, "give up")]),
    ("empty disk", "an install needs an empty disk: " + LOST, [P(install)]),
    ("in service", "no birth on a retired host, also if the note cannot be read: " + LOST, [P(retired, "read"), P(retired, "unread")]),
    ("number zero", "a first committee has number 0: no later birth", [P(top, "first")]), ("birth file", "a file at birth: " + STALE, [P(no_file)]),
    ("above file", "the number above the file, with one failed read of the file: " + STALE, [P(slow, "floor")]), ("file good", "no take or birth on a failing file: " + STALE, [P(slow, "bad")]),
    ("wiped head", "a birth takes a wiped head: " + LOST, [P(over, "named")]), ("not failing", "a failing head stands: " + LOST, [P(over, "failing")]),
    ("own number", "the description has the number of the head: " + LOST, [P(number)]),
    ("own note", "and its note: " + LOST, [P(two_kinds)]), ("own keys", "and lists the keys of the place (a slip of its operator on the KEM key): " + KEY, [P(half_listed)]),
    ("keys once", "no key for two parties: " + KEY, [P(twice, "read")]), ("keys once, sender", "the same, with the sender in an echo: " + LOST, [P(twice, "echo")]),
    ("thresholds", "T from 1 (a slip of all operators): " + KEY, [P(sizes, "zero")]), ("plus", "the host forms the number of signers (the same): " + KEY, [P(sizes, "plus")]),
    ("design", "a key stays in its design (a slip of operators): old shares never go", [P(other_design)]), ("own hash", "one description for a place: " + KEY, [P(second_list)]),
    ("head key", "a move of the key in the head: " + STALE, [P(other_key)]), ("joined", "no dealing before all have begun (I3): the same", [P(other_key)]),
    ("kind, store key", "the kind of a move, with the key at the store: " + STALE, [P(reuse)]),
    ("give match", "an approval to give names key and source of the head: " + KEY, [P(meant, "word")]), ("give held", "and needs a stored share: the same", [P(given_open)]),
    ("own approval", "an approval serves its own place: " + KEY, [P(meant, "place")]),
    ("apart", "the file with an approval closes nothing (a dead target): " + LOST, [P(dead, "source")]),
    ("closed, on share", "a closed place begins nothing: " + STALE, [P(undead, "begin")]), ("on share", "an open place begins no session on a share: two names, since a report takes the name from its session", [P(cut_store)]),
    ("approved", "a move needs an approval: " + KEY, [P(unapproved)]),
    ("above", "a dealing goes to a higher number: the new committee is erased", [P(lower)]), ("window", "by less than 2^32: no later birth", [P(top, "move")]),
    ("whole begin", "a whole body at the begin: " + KEY, [P(weak, "share")]), ("part place", "the check of a part covers its position: " + KEY, [P(weak, "part")]),
    ("own data", "public data by the hash in the body: " + KEY, [P(weak, "named")]), ("data hash", "a copy has its hash: " + KEY, [P(weak, "damage")]),
    ("data named", "a copy is written again only under a hash in a body: 50 false copies are kept", [P(weak, "fill")]),
    ("copy lost", "and only if it is missing or fails: a write that anyone can force stops the host", [P(weak, "force")]),
    ("data free", "public data stay while a record names their key: " + STALL, [P(weak, "drop")]), ("data heads", "or a head fails: the same", [P(weak, "drop failing")]),
    ("message approved", "a message needs an approval: a forgery", [P(unasked, "none")]), ("message place", "of this place: the same", [P(unasked, "place")]),
    ("spent too", "a spent approval can be taken back (a slip of operators): " + KEY, [P(back)]),
    ("message match", "an approval of a message names key and list of the head: a forgery", [P(misdirected)]), ("message held", "and needs a stored share: the same", [P(unborn)]),
    ("named place, message match, message held", "all three, in a race with a timer: the same", [P(race, "message")]),
    ("move data", "a move tests its public data: " + KEY, [P(false_data, "take"), P(false_data, "generate")]), ("joined data", "(I3) covers them (a slip of operators): " + KEY, [P(false_hash, [1, 2])]),
    ("data slot", "a copy goes under its own hash: " + STALL, [P(weak, "slot")]), ("crowd", "the design's number of places in a session: " + KEY, [P(few)]),
    ("noted key", "a dealing under the noted key: " + LOST, [P(false_deal, "dealer")]), ("deal mine", "a dealing names list and party: " + LOST, [P(false_deal, "index")]),
    ("own end", "a dealing opens only with secrets of the record: " + KEY, [P(lasting)]),
    ("own session", "a store comes from a session of its place: " + STALE, [P(moved_in)]), ("store open", "a place stores once: " + LOST, [P(early, "twice")]),
    ("store key", "under the key of its head (a slip of operators): a false key", [P(false_key)]),
    ("echo stored", "the echo after the store: " + LOST, [P(early, "echo")]), ("echo name", "the echo on the name in the body: " + LOST, [P(early, "name")]),
    ("whole echo", "a whole body at the echo: " + LOST, [P(false_echo, "bytes"), P(false_echo, "place")]),
    ("mark stored", "a mark on a stored record: " + STALE, [P(undead, "mark")]), ("whole mark", "a whole body at the mark: " + LOST, [P(shrunk)]),
    ("all others", "echoes of all others: " + LOST, [P(early, "few")]), ("distinct", "each once: " + LOST, [P(early, "repeat")]), ("echo key", "under keys from the body: " + LOST, [P(early, "key")]),
    ("echo valid", "valid: " + LOST, [P(early, "bytes")]), ("on name", "on the own name: " + LOST, [P(early, "on name")]), ("label", "under a label of their own: " + LOST, [P(early, "label")]),
    ("word design", "a word for echoes only where the design has it (a slip of the dealer): " + LOST, [P(spoken)]),
    ("word note", "only from the noted dealer: " + LOST, [P(early, "word")]), ("word valid", "valid: a file with no word of the dealer", [P(false_mark)]),
    ("marked", "a report needs the mark: " + LOST, [P(early, "none")]), ("report formed", "a report is formed: " + LOST, [P(false_file, "report")]),
    ("stored fields", "also the name of its source, from the store: two reports on one committee", [P(two_reports)]),
    ("own share", "a report in a session on its share: " + LOST, [P(old_shares)]), ("domain", "no approved message in the domain of reports: " + LOST, [P(false_file, "whole"), P(false_file, "context")]),
    ("added apart", "an added part touches nothing else: " + LOST, [P(early, "apart")]), ("give open", "giving up only while open: " + LOST, [P(early, "give up")]),
    ("valid", "a file is valid: " + LOST, [P(false_file, "bytes")]), ("same key", "under the key of its report: " + LOST, [P(false_file, "under")]), ("form", "in the form of the design of its key: " + LOST, [P(false_file, "form")]),
    ("signed order", "the number from signed bytes: " + LOST, [P(false_file, "number")]), ("file list", "a carried description has the signed hash: " + LOST, [P(false_file, "list")]),
    ("higher", "only a higher file is written: " + STALE, [P(slow, "lower")]), ("this key", "a file closes records of its key: " + LOST, [P(false_file, "key")]), ("below", "and only below it: " + LOST, [P(false_file, "own")]),
    ("tie", "the hash in the order: two lines", [P(lines)]), ("zero", "number 0 closes nothing: " + STALL, [P(slow_dealt)]), ("no hash", "a record with no hash is below its number, with one failed read of the file: " + STALE, [P(slow, "no hash")]),
    ("same record", "each part of step 7 tests its record: the key is lost, or a secret lies under wiped", [P(two_wipes, "stored"), P(two_wipes, "closed")]),
    ("no record", "retiring with no record, failing heads among them: " + LOST, [P(retired, "record")]), ("head fails", "only a failing head is closed by hand: " + LOST, [P(by_hand, "good")]),
    ("file fails", "only a failing file is removed: " + STALE, [P(slow, "remove")]),
    ("end hash", "the end of a key reaches one committee (a slip of operators): " + LOST, [P(ended, "step")]),
    ("size check", "the number of positions passes its check: " + LOST, [P(retired, "size")]),
    ("listing", "a start that cannot list files serves nothing: " + STALE, [P(slow, "list")]), ("head check", "a head passes its check: " + LOST, [P(misread, "bytes")]), ("head place", "which covers its position: " + LOST, [P(misread, "place")]),
    ("secrets check", "the secrets of an open place pass their check: " + LOST, [P(garbled), P(twin)]), ("wipe again", "a start wipes under wiped heads: a secret lies under wiped", [P(cut_birth)]),
    ("start valid", "a file is valid at a start: " + LOST, [P(false_file, "start")]), ("file place", "and lies under its own key: " + STALE, [P(slow, "other")]),
    ("rewrite", "the second write at a start, of heads, number and flag: " + LOST, [P(soft), P(soft_size), P(retired, "soft")]), ("repeat", "step 6 again at a start: " + STALE, [P(slow, "cut")]),
    ("all born", "the dealer hears all operators: " + STALE, [P(dealer, "silent")]), ("born for", "on key, dealer and keys: the same", [P(dealer, "other")]), ("deals once", "it deals once: two lines", [P(dealer, "twice")]),
    ("dealt kept", "also after a restart: the same", [P(dealer, "restart")]), ("any design", "in any design: two lines, and an application erases one", [P(two_designs, "lines"), P(two_designs, "file")]),
    ("deals once, dealer zero, number zero", "the same at a later number: " + LOST, [P(dealer, "later")]),
    ("dealer design", "the dealer tests the design (a slip of operators): the one dealing is spent", [P(unfit, "design")]), ("dealer zero", "number 0: the same", [P(unfit, "number"), P(unfit, "number", "A")]),
    ("dealer note", "its note: the same", [P(unfit, "note"), P(unfit, "note", "A")]), ("dealer up to N", "signers up to N: the same", [P(unfit, "size", "B")]),
    ("dealer keys", "no key for two parties: " + KEY, [P(unfit, "keys")]), ("dealer from one", "T from 1: the same", [P(unfit, "zero")]),
    ("dealer confirms", "confirmations of all operators: the same", [P(other_threshold)]),
    ("lists mine", "an operator confirms keys that its host showed: " + KEY, [P(swapped, "fooled")]), ("all confirm", "all operators confirm: " + KEY, [P(swapped, "fooled")]),
    ("own operator", "each word from the operator of its party: the key shows, or is lost on a dead target", [P(swapped, "liar"), P(dead, "liar", True)]),
    ("named", "a notice does not change the operators: " + KEY, [P(swapped, "notice")]), ("one list", "an operator lists a key in one description: " + KEY, [P(relisted)]),
    ("ahead", "no number ahead of the clock: a stalled target stays", [P(numbers, "ahead")]), ("behind", "none more than a day behind: the same", [P(behind)]),
    ("above approved", "none below an approved one: the same", [P(numbers, "below")]), ("each approved", "each of them, beside one that is ahead (a slip of clocks): the same", [P(after_slip)]),
    ("approved kept", "also after a restart: the same", [P(numbers, "restart")]), ("slip valid", "a slip shows in a valid file: the same", [P(numbers, "unsigned")]), ("slip key", "of this key: the same", [P(numbers, "foreign")]),
    ("slip ahead", "that is ahead of the clock: the same", [P(no_slip)]),
    ("listed", "a file goes on under a key in the list: 50 false files are kept", [P(flood)]), ("list by head", "a key enters the list from a head: the file is not handed on, and old secrets stay", [P(unlisted, "damaged"), P(unlisted, "open")]),
    ("told state", "a host whose number or list fails tells no body as whole (a dead target): " + LOST, [P(dead, "size"), P(dead, "listing"), P(dead, "full")]),
    ("told file", "the held file comes from tell: the same", [P(dead, "shown"), P(dead, "birth shown"), P(by_hand, "shown")]), ("told now", "at this time: the same", [P(dead, "early")]),
    ("answer keys", "an answer speaks of the record with the keys of its party: the same", [P(dead, "twin")]), ("answer keys, answer hash", "and with the hash in the file, beside a false dealer: the same", [P(dead, "rogue")]),
    ("ask", "the question before a file is handed (a dead target): " + LOST, [P(dead, "plain")]), ("ask at birth", "also with a birth: the same", [P(dead, "birth")]), ("anew", "asked anew: the same", [P(dead, "old")]), ("each once", "each place once: the same", [P(dead, "repeat")]),
    ("signed to hand", "the operator reads the number from signed bytes, also with a birth: the same", [P(dead, "zero"), P(dead, "birth zero")]),
    ("asked list", "of the list that the file names: the same", [P(dead, "strangers"), P(dead, "empty")]), ("names share", "on its key and name: the same", [P(other_name)]),
    ("answer hash", "on its hash, beside a false dealer and a read: the same", [P(other_hash)]),
    ("others whole", "the question before a close: " + LOST, [P(by_hand, "failing")]), ("one name", "with answers on one name, beside a read place on another sharing: the same", [P(other_name, "close")]),
    ("last birth", "on the committee of the last birth: the same", [P(by_hand, "other")]), ("births kept", "which outlasts a restart: the same", [P(by_hand, "forgot")]),
    ("signed to close", "a higher file counts by its signed number: the same", [P(by_hand, "top")]),
    ("place key", "a higher file counts under the key of this place: the same", [P(led)]), ("entry keys", "which is entered under the hash of its keys: the same", [P(reused)]),
    ("end committee", "a head is closed for the committee that is to end (a slip of operators): the same", [P(ended, "head")]),
    ("own key", "an operator announces the key of its own place: a false key", [P(other_first)]),
    ("first file", "a key is announced with its first file: a key that cannot move", [P(unfiled)]), ("all whole", "on a dealer's word with answers for all: " + LOST, [P(thin, "true"), P(thin, "none")]),
    ("whole list", "of the list that the file names: the same", [P(thin, "other")]), ("however marked", "also where the own place has only stored: the same", [P(stored_only)]),
    ("outsider key", "an outsider takes no key from a file: a false key", [P(outsider, "key")]), ("outsider file", "and tests the file: a false file, or one of another list", [P(outsider, "bytes"), P(outsider, "list")]))
IDLE = (
    ("due", "the test on due records", [P(slow, "floor"), P(slow, "no hash")]),
    ("no file, due", "the refusal of a dealer's birth beside a file", [P(late_dealt)]), ("sender", "the sender in an echo alone", [P(twice, "echo")]),
    ("kind", "the kind alone", [P(reuse)]), ("closed", "the test on closed alone", [P(undead, "begin")]),
    ("open to take", "open at an approval and a begin to take", [P(retaken)]), ("runs", "the count of runs", [P(early, "runs")]), ("store hash", "the hash at the store", [P(unhashed)]),
    ("added word", "the word at an added part", [P(undead, "add")]), ("dealers", "the number of dealers at a new place", [P(false_hash, [])]),
    ("valid to hand", "a valid file at the operator, beside the test of the host", [P(renumbered)]))

controls(check, TABLE, IDLE, HONEST, World)
print("%d rows with %d plays, and %d drops with no play found" % (len(TABLE), sum(len(p) for *_, p in TABLE), len(IDLE)))
check("limit: under all rules a stalled target stays if a slip has put it ahead, or beside a cheater among the dealers", all(P(stays, how)(World(s)) for how in ("slip", "cheater") for s in range(3)))
tally = {}
found = [walk(World(s), 800, tally) for s in range(60)]
check("60 walks of 800 acts break no claim: %(files)d files, %(moves)d of them on moves, %(takes)d takes, %(read)d places read" % tally, not any(found))
for rule in ("give open", "store open", "marked", "all others", "head place", "higher"):
    check("a walk breaks a claim without the rule '%s'" % rule, any(walk(World(s, [rule]), 800, {}) for s in range(30)))
sys.exit(bool(bad))
