#!/usr/bin/env python3
"""Exhaustive search of the rules on old shares of majority, packed and helped Moulin.

Run: python3 erasure-majority.py

It needs a C compiler, four cores and 3 GB, and takes three to eight minutes. The model is _erasure-majority.c, whose first
lines explain a case. It plays sections 2, 6, 8, 11 and 12 of specs/moulin-majority.md, Tables A and B in section 11 of
proofs/moulin-majority.md and section 6 of specs/moulin-helped.md. A packed batch also needs T marked signers for a file,
so the cases with batches cover it. Exit code 0 if each outcome is the wanted one.

Model. Tags, signatures and shares are ideal. The adversary is coordinator and network, picks the words of operators and
their time, crashes hosts, reads at most f places of a committee in their lives, and acts for these. At most g = N - T+
places are faulty in a committee that has a file or whose key is in use: they lose a part, or are read before the first
mark. It runs a key Y with files of any order. A host where no share stands may leave. Names are those of
proofs/moulin-majority-erasure.md. Operators keep O1 and O2 and approve nothing after a give-up. An act whose test
cannot read a part is refused and a file is written beside the held one, by reading (a), S0 and S1. Part 2 plays
without these, and S2, S3 and M hold only under their word. Grain 2 lets other acts run inside the step, which reading (b) excludes, and reading (d)
holds only under batch-needs-hedge. A part that fails for good under S0 or S1 leaves an erasure open while the host
goes on, and its file is not shown, as under acts-during-start and hosts-show-no-file.

Left out: words and ledgers of Table A (the adversary gets each approval that these duties allow), more than one
open approval or dealing at a place, restored or copied disks, a cut binding or cut erasure of a share, what cut writes
leave, lines under keys of the adversary, reads beyond f, secrecy, forgery, the sealed layer and channels.

LOSS: a share or the keys of a sound place that echoed are gone, and no committee with a file at or above the highest
stored order has T+ sound places with true shares and keys. STALE: an idle host that has stored a file keeps a secret
of an unread lower place that stored a share of the key or was dealt to. GONE: an ended place holds a secret.
FROZEN: for a key in use or with a stored file, no T sound places, read or not, can deal with a file that a present
host or operator shows or that sound places can sign.
NAMES: two files on one committee. LINES: an idle host keeps a share below the file that it stored, or under another
file of this order.
In a schedule h3 is a host, K1 a committee and K1b its second run.
"""
import re
import subprocess
import sys
import tempfile
from multiprocessing.pool import ThreadPool

J = "majority 3 1 "  # form, T, f; then faults, runs, grain, committees, words
H = "helped 2 1 "
D = " drawn-at-start"
BASE = [  # a case and the claims that it breaks
    (J + "9 1 2 F012,M012 batches", ""), (J + "9 1 2 G012,M012" + D, ""), (J + "9 2 1 G012,M012" + D, ""),
    (J + "9 1 1 F012,M012,M012", ""), (J + "9 1 2 F012,M0,L012", ""), (J + "9 1 0 F012,M012,M012,M012 no-reads", ""),
    (J + "9 1 0 F012,E012,M012,N012", ""), (J + "9 1 0 F012,G012,M012", ""), (J + "9 1 0 F012,Y012,M012", ""),
    ("majority 5 2 9 1 0 F01234,M01234", ""), (H + "9 1 2 F012,M012", ""), ("helped 3 2 9 1 0 F01234,M01234", ""),
    (J + "9 1 1 F012,M345,M345 no-reads" + D, ""), (J + "9 1 2 F012,M345 sound-from-file" + D, ""),
    (J + "9 1 0 F012,M345" + D, "FROZEN"), (J + "9 1 2 F012,M345" + D, "FROZEN"), (J + "9 2 1 F012,M345" + D, "FROZEN"),
    (J + "9 1 0 G012 users" + D, "FROZEN"), (J + "9 1 1 G012,M345 users" + D, "FROZEN"),
    (J + "9 1 0 F012,M345,M345", "FROZEN"), (J + "9 1 0 F012,L345,M678" + D, "FROZEN"), (J + "9 1 0 F012,M012,M345", "FROZEN"),
    (J + "9 1 0 F012,M345,M012 leading-only" + D, "FROZEN"), (J + "9 1 0 F0123,M456 damage" + D, "FROZEN"),
    ("majority 4 1 9 1 0 F0123,M4567" + D, "FROZEN"), (H + "9 1 1 F012,M345 batches" + D, "FROZEN"),
    (H + "9 1 0 F012,M345,M012" + D, "FROZEN"),
    (J + "9 1 0 F012,M3456" + D, "FROZEN"), (J + "9 1 0 F012,M3456 no-reads" + D, "FROZEN"),
    (J + "9 1 0 F012,M0123 no-reads" + D, "FROZEN"), (J + "9 1 0 F0123,M4567 no-reads" + D, "FROZEN"),
    (J + "9 1 0 F0123,M0123 damage no-reads" + D, "FROZEN"), (J + "9 1 0 F0123,M0123", "FROZEN"),
    (J + "9 1 0 F0123,M0123,M0123" + D, "FROZEN"), (J + "9 1 0 F012,M34567" + D, "FROZEN"),
    (J + "9 1 0 G0123 users no-reads" + D, "FROZEN"), ("majority 5 2 9 1 0 F01234,M012345" + D, "FROZEN"),
    (H + "9 1 0 F012,M3456" + D, "FROZEN"), (H + "9 1 0 G0123 users no-reads" + D, "FROZEN"),
]
READINGS = [  # a case that keeps all claims, other readings, and the claims that these break
    (J + "0 1 1 F012,M012" + D, "file-over", "STALE LINES"),
    (J + "0 1 1 F012,M345" + D, "file-over torn-file-bars", "STALE FROZEN LINES"),
    (J + "1 1 1 F012,L012 no-reads", "file-unread", "STALE LINES"),
    (J + "1 1 0 F012,M345,L345 no-reads" + D, "file-unread", "STALE LINES"),
    (J + "1 1 1 F012,L012 no-reads", "record-unread", "STALE LINES"),
    (J + "1 1 1 F012,L012 no-reads", "binding-unread", "STALE GONE"),
    (J + "1 1 0 F012,M345,L345 no-reads" + D, "binding-unread", "STALE"),
    (J + "2 1 2 F012,M012" + D, "file-over file-unread record-unread binding-unread", "STALE GONE FROZEN LINES"),
    (J + "9 1 1 F012,M345 M" + D, "file-over file-unread", "STALE LINES"),
    (J + "1 1 1 F012,M0123 M" + D, "file-over file-unread", "STALE LINES"),
    (J + "0 1 0 F012,M345,L345" + D, "record-before-binding", "GONE"),
    (J + "9 1 1 F012,M012", "ended-at-give-up", "GONE"),
    (J + "0 1 0 F012,M345" + D, "ledger-takes-old", "FROZEN"),
    (J + "9 1 0 F012,M345,L345", "stale-after-read", "STALE"),
]
ADDED = [
    (J + "9 1 2 F012,M345 M" + D, ""), (J + "9 1 2 F012,M012 M", ""),
    (J + "9 1 1 F012,M3456 M hosts-show-no-file acts-during-start" + D, ""),
    (J + "9 1 1 F012,M0123 M batches" + D, ""), (J + "9 2 0 F012,M0123 M", ""),
    (J + "9 1 1 F0123,M0123 M damage hosts-show-no-file acts-during-start" + D, ""), (J + "9 1 0 F0123,M0123 M hosts-show-no-file", ""),
    (J + "9 1 0 F0123,M0123,M0123 M hosts-show-no-file" + D, ""), (J + "9 1 0 F012,M345,L345 M", ""),
    (J + "9 1 0 F012,M34567 M" + D, ""), (J + "9 1 1 F0123,M4567 M" + D, ""),
    (J + "9 1 1 G012,M345 M users" + D, ""), (J + "9 1 0 G0123,M0123 M users hosts-show-no-file" + D, ""),
    ("majority 5 2 9 1 0 F01234,M012345 M" + D, ""), (H + "9 1 0 F012,M3456 M hosts-show-no-file" + D, ""),
    (H + "9 1 1 G0123 M users", ""), (J + "9 1 0 F012,M3456 M words-by-link-key words-f-more" + D, ""),
    (J + "0 1 0 F012,L012,M012 M no-take-at-approval" + D, "STALE LINES"),  # the price of M
    (J + "9 1 0 F012,M345 vouch" + D, ""), (J + "9 1 0 F012,M3456 vouch" + D, "FROZEN"),
    (J + "0 1 1 F012,M012 file-over equal-file-not-written" + D, ""),
    (J + "0 1 1 F012,L012,M012 file-over equal-file-not-written" + D, "STALE LINES"),
    (J + "9 1 2 F012,M012 ended-at-give-up S2", ""), (J + "9 1 1 F012,M012 ended-at-give-up bind-at-draw", ""),
    (J + "9 1 0 F012,M345,L345 stale-after-read S2", "STALE"), (J + "9 1 0 F012,M345,L345 stale-after-read record-at-draw", ""),
    (J + "0 1 0 F012,M345,L345 record-before-binding S2" + D, "GONE"),
    (J + "1 2 1 G012 naming-serves-two-keys S3 no-reads" + D, ""),
    (J + "1 2 1 G012 naming-serves-two-keys store-replaces-record no-reads" + D, "LOSS FROZEN"),
    (J + "1 1 0 G012,M012 naming-serves-two-keys S3" + D, ""), (J + "1 2 0 G012,Y012 naming-serves-two-keys keys-reused S3" + D, ""),
]
CONTROLS = [  # a case that keeps the claim, the clauses, duties or bounds that are dropped or split, and the claim that then breaks
    (J + "1 1 0 F012,M3456", "no-mark", "LOSS"),
    (H + "1 1 0 F012,M3456", "no-mark", "LOSS"),
    (J + "1 1 1 F012,M3456", "echo-first", "LOSS"),
    (J + "1 2 0 F012,M3456", "echo-without-name", "LOSS"),
    (J + "0 2 0 F012,M345", "store-replaces-share", "LOSS"),
    (J + "0 2 0 F012,M345", "store-replaces-share", "NAMES"),
    (J + "0 1 0 F012,M345", "any-order-retires", "LOSS"),
    (J + "0 1 0 F012,Y012", "any-key-retires", "LOSS"),
    (J + "1 1 0 F012,M3456", "timer-erases-unmarked", "LOSS"),
    (J + "0 1 0 F012,M345", "give-up-erases-share", "LOSS"),
    (J + "1 1 0 F012,M345", "unread-share-is-absent", "LOSS"),
    (J + "0 1 1 F012,M345", "give-up-split", "LOSS"),
    (J + "0 1 1 F012,M345", "give-up-keeps-runs", "GONE"),
    (J + "1 1 0 F012,M3456 batch-needs-hedge", "give-up-keeps-runs store-without-key", "LOSS"),
    (J + "1 1 0 F012,M3456 batch-needs-hedge M", "give-up-keeps-runs store-without-key", "FROZEN"),
    (J + "0 1 2 F012,M345", "give-up-ends-once give-up-keeps-approvals", "GONE"),
    (J + "0 1 2 F012,M345", "give-up-ends-once approve-after-give-up", "GONE"),
    (J + "0 1 2 F012,M0,L012", "task-split", "GONE"),
    (J + "0 1 0 F012,M345,L345", "give-up-record-first", "STALE"),
    (J + "0 1 2 F012,L345", "record-first", "STALE"),
    (J + "0 1 2 F012,L345", "share-first find-by-share", "STALE"),
    (J + "1 1 0 F0123,L456 damage", "find-by-share", "STALE"),
    (J + "0 1 1 F012,L345", "no-repeat-at-start", "STALE"),
    (J + "0 1 1 F012,M345,L345", "retire-keeps-runs", "STALE"),
    (J + "0 1 1 F012,M345,L345", "retire-keeps-runs no-held-test-at-write store-without-key", "LINES"),
    (J + "0 1 1 F012,L345 batches", "retire-keeps-batches", "STALE"),
    (H + "0 1 1 F012,L345 batches", "retire-keeps-batches", "STALE"),
    (J + "0 1 2 F012,L012 batches batch-needs-hedge", "no-held-test-at-task", "STALE"),
    (J + "0 1 0 F012,M345,L345", "no-held-test-at-approval no-held-test-at-task", "STALE"),
    (J + "0 1 0 F012,M345,L345", "approval-split no-held-test-at-task", "STALE"),
    (J + "0 1 1 F012,M345", "store-split", "GONE"),
    (J + "1 1 0 F012,M3456 batch-needs-hedge", "store-split", "LOSS"),
    (J + "0 1 1 F012,L012", "take-split", "STALE"),
    (J + "0 1 1 F012,L012", "lower-file-replaces", "STALE"),
    (J + "0 1 0 F012,L012,M012", "no-take-at-approval", "STALE"),
    (J + "0 1 0 F012,M345,L678", "file-needs-share", "LINES"),
    (J + "0 1 0 F012,M345,L012,M345", "file-alone-is-dropped", "STALE"),
    (J + "0 1 0 F012,M345,L345", "record-at-store", "STALE"),
    (J + "0 1 0 G0123,M012", "source-file-untested", "STALE"),
    (J + "0 1 0 F012,L345,M345", "equal-orders", "LINES"),
    (J + "0 1 0 F012,L345,M345 equal-orders", "equal-order-retires", "LOSS"),
    (J + "0 1 0 F012,M012 equal-orders", "order-untested", "LINES"),
    (J + "1 2 1 G012", "naming-serves-two-keys", "LOSS"),
    (J + "0 2 1 G012 naming-serves-two-keys", "other-share-erased", "LOSS"),
    (J + "0 2 1 G012 naming-serves-two-keys", "retire-ends-this-key-only", "GONE"),
    (J + "1 2 0 F012,M012 naming-serves-two-keys", "record-untested", "LOSS"),
    (J + "1 2 1 G012 second-key-known", "find-by-run-too", "LOSS"),
    (J + "0 1 1 F012,Y012 keys-reused", "no-binding", "LOSS"),
    (J + "0 1 1 F012,Y012 keys-reused limits", "erase-unbound-keys", "LOSS"),
    (J + "1 1 1 F012,Y012 keys-reused S2", "binding-unread", "LOSS"),
    (J + "1 1 1 F012,Y012 keys-reused S3", "binding-unread", "LOSS"),
    (J + "0 1 0 F012,M345", "leave-with-share", "LOSS"),
    (J + "1 1 0 F012,M345", "early-read-is-sound", "LOSS"),
    (J + "1 1 0 F012,M345", "one-more-fault", "LOSS"),
    (H + "1 1 0 F012,M345", "g-from-T", "LOSS"),
    (J + "1 1 0 F012,M3456 M", "one-word-fewer", "FROZEN"),
    (J + "1 1 0 F012,M3456 M", "keep-any-file", "FROZEN"),
    (J + "2 1 0 F012,M3456 M", "words-by-link-key", "FROZEN"),
    (J + "9 1 0 F012,M0123,M012 M", "approval-takes-without-words", "FROZEN"),
    (J + "9 1 0 F012,M012,M0123 M", "leading-only", "FROZEN"),
]
ALONE = [  # a clause or duty whose loss alone breaks no claim in this case
    *(J + "0 1 2 F012,M0,L012 " + w for w in "give-up-ends-once give-up-keeps-approvals approve-after-give-up store-without-key share-first "
      "retire-keeps-approvals no-held-test-at-approval no-held-test-at-write".split()),
    J + "0 1 2 F012,M0,L012 batches acts-during-start", J + "0 1 0 F012,M345,L345 approvals-apart retire-keeps-approvals" + D,
    J + "1 1 0 F012,M345,M345 keys-reused no-reads" + D, J + "1 2 1 F012,M012 naming-serves-two-keys" + D,
]
LIMITS = [  # secrets that stay under the rules of part 1, at places that still count
    (J + "0 1 0 F012,M345 limits only:GIVEN-SIGNS", "GIVEN-SIGNS reached"),  # a target that was given up after all stored signs its file
    (J + "0 1 0 F012,M345,L678 limits only:LATE-STORE", "LATE-STORE reached"),  # a lower committee stores after a higher file was taken
    (J + "0 1 0 G012 limits only:STALLED", "STALLED reached"),  # the share of a key generation that can get no mark
    (J + "1 1 0 F012,M3456 limits damage only:DAMAGED", "DAMAGED reached"),  # a damaged share at a give-up
    (J + "0 1 0 F012,M345 limits only:UNBOUND", "UNBOUND reached"),  # drawn keys with no binding at a give-up
    (J + "0 1 0 F012,M345 limits S2 only:UNBOUND", "UNBOUND not reached"),
]
FROM_T = [  # helped Moulin with g = N - T faulty places: moving the key needs T old places and, under M, no batch
    (H + "9 1 0 F012,M345 M g-from-T hosts-show-no-file" + D, "kept"), (H + "9 1 0 F012,M345 g-from-T hosts-show-no-file" + D, "broken"),
    (H + "9 1 0 F012,M345 g-from-T no-reads" + D, "broken"), (H + "9 1 1 G012 M g-from-T users", "kept"),
    (H + "9 1 1 G012 g-from-T users no-reads", "broken"), (H + "9 1 0 F012,M345 M hosts-show-no-file" + D, "kept"),
    (H + "9 1 0 F012,M345 M g-from-T one-word-fewer" + D, "broken"), ("helped 3 2 1 1 0 F01234,M01234 M g-from-T hosts-show-no-file", "kept"),
]
CLAIMS = "LOSS STALE GONE FROZEN NAMES LINES".split()


def verdicts(broken):
    return ", ".join(f"{c} {'broken' if c in broken.split() else 'kept'}" for c in CLAIMS)


def joined(line):
    """Joins equal steps of several hosts."""
    head, steps = line.split(": ", 1)
    out = []
    for step in steps.rstrip(".").split("; "):
        m = re.fullmatch(r"(h\d) (.*)", step)
        if m and out and out[-1][1] == m[2]:
            out[-1][0].append(m[1])
        else:
            out.append([[m[1]], m[2]] if m else [[], step])
    return head + ": " + "; ".join((("each of " if len(h) > 1 else "") + ", ".join(h) + " " if h else "") + s for h, s in out) + "."


PARTS = [
    ("1. Rules 1 to 3 and Tables A and B, with reading (a), S0 and S1", [(c, verdicts(b)) for c, b in BASE]),
    ("2. Other readings of the text and of STALE, each after its case under the first reading",
     [x for c, w, b in READINGS for x in ((c, verdicts("")), (f"{c} {w}", verdicts(b)))]),
    ("3. With M, S2, S3 and other added clauses", [(c, verdicts(b)) for c, b in ADDED]),
    ("4. Controls, each after its case with the clause in place",
     [x for c, w, b in CONTROLS for x in ((f"{c}{D} only:{b}", b + " kept"), (f"{c}{D} {w} only:{b}", b + " broken"))]),
    ("5. Clauses dropped alone", [(c, verdicts("")) for c in ALONE]),
    ("6. Limits", [(c.replace(" only", D + " only"), w) for c, w in LIMITS]),
    ("7. Moving a key of helped Moulin from T places", [(c + " only:FROZEN", "FROZEN " + w) for c, w in FROM_T]),
]
with tempfile.TemporaryDirectory() as folder:
    subprocess.run(["cc", "-O2", "-w", "-o", folder + "/search", "_erasure-majority.c"], check=True)
    run = lambda c: subprocess.run([folder + "/search", *c.split()], capture_output=True, text=True).stdout
    queue = sorted(dict.fromkeys(c for _, cases in PARTS for c, _ in cases), key=lambda c: (" M " not in c, -c.count(",")))  # long cases first
    got = dict(zip(queue, ThreadPool(4).imap(run, queue)))
    bad, shown = 0, set()
    for title, cases in PARTS:
        print(f"\n{title}")
        for case, want in cases:
            first, *rest = got[case].splitlines() or ["no output"]
            ok = first.startswith(want + ", ")
            bad += not ok
            if case not in shown:
                short = first.replace(verdicts(""), "all kept")
                print(f"{case}: {short}" + ("" if ok else f" NOT AS WANTED ({want})"), *map(joined, rest), sep="\n")
            shown.add(case)
    print(f"\n{len(queue)} cases, {sum(int(re.search(r'(\d+) states', o)[1]) for o in got.values() if 'states' in o)} states, {bad} not as wanted")
    sys.exit(bad > 0)
