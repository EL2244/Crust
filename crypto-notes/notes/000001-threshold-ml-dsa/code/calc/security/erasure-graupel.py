#!/usr/bin/env python3
"""Exhaustive search of Graupel's rules on key files and erasure: as specified, with added rules, and with controls.

Run: python3 erasure-graupel.py

It needs a C compiler, about two minutes on four cores and 300 MB for each. The model is _erasure-graupel.c.
Exit code 0 if each search gives the claims that the lists below expect.

Text. K: specs/graupel-keygen.md, sections 2 and 7 to 11. G: specs/graupel.md, sections 12.1 and 13. A, B, C: the tables
of proofs/graupel-keygen.md, section 13. S: Table 4a of proofs/second-committees.md. D: Table A of proofs/graupel.md.

Model. Tags, shares and signatures are ideal. At most f = T - 1 places of a committee are exposed over their lives, and
at most g = N - T are faulty: controlled, read before the first file on their committee, or short of a stored part.
The adversary orders all acts, cuts acts by crashes, makes single reads fail, holds files back, deals a key of its own
and signs files of any order under it. The table is a part of the host, under its hash, and signing and dealing load it.
Operators of clean hosts keep these rows of B: orders at naming, T words of the leading committee, the arrival of
approvals in each ledger, the test at a telling, the source by a file or T words, fewer than T corrupt lines until
a higher file is in each ledger, and handing on a file before they leave. All other words are the adversary's.
These acts are joined: telling and start, note and round 31, a whole write and its tags, marks and the session for a
file, reports and the end of a deal. Naming comes as early as it can. A file enters all ledgers at once, but under
own-ledgers. States are told apart by 128-bit hashes, up to the names of hosts.

Claims, for a key that clean hosts generated or an honest dealer published.
LOST: a share that a sound place stored and echoed is gone or has lost its keys, and no committee with a file at or
  above the highest that a clean host stored has T sound places with true shares of one name. ENDED: and no committee has.
TABLE: T sound places hold such shares, and fewer than T of them can load the table or get it from a clean host.
STALE: a running clean host has stored a file and holds a secret of an unexposed lower place that stored a share,
  was sent a value of the key or can still be sent one. UNBOUND: the place is one of key generation or dealing and
  names no key. UNREAD: binding and share, or the file, failed at the last step 3. FLOOR: it was drawn after the file.
  STUCK: its share stands and no file finds it, so no step erases it.
GONE: the state shows no key, link, tag or share of an unexposed place, and the place holds a secret.
FROZEN: T sound places hold shares, keys and table of a key in use, and with clean hosts and honest operators alone they
  cannot move it. BAR: files stand and none loads. WORDS: T words of the leading committee are missing. FILE: no file.
  A test on the state decides this, in which hosts show files and tables, operators hand files on, sound places mark
  and sign again if they can, and operators with no file may join again.
NAMES: two files on one committee name two sharings. LINES: two files of one order, or a lower share after step 3.

Left out: values, forms and versions, counts and caps, overflow of orders, leaves, approvals of messages, a key in two
lists, false confirmations, joins in several steps, records with no committee, the store of the dealer (its two ways to
a false void are single acts, which N4 switches off), new deals, a dealer that copies the key, destroying a key,
restored disks, bytes that load and are not durable, cuts in a draw, and users who take a key late.

A case is T, runs, caps on crashes, failed reads and faults (9: none), the committees and the acts that are on: cuts
(crashes inside acts), tables, give-ups, reads, takeovers (of hosts, then of their operators), losses (parts vanish
or are damaged, with no crash), silent (hosts retire, operators leave), release, remove-row (of D), false-source,
same-table (the adversary's key names the table of the other), dead-targets (g binds from the file on), sound-from-mark
(a read after the first mark is no fault), handed (STALE counts a file that the host dropped or refused), wide (and
each place that was drawn for a move) and one-run-of-moves.
The first lines of the model explain the letters. In a schedule h3 is a host, K1 a committee and K1b its second run.
"""
import re
import subprocess
import sys
import tempfile
from multiprocessing.pool import ThreadPool

CARE = " refuse-on-failure file-names-order table-beside"
ALL = " table-beside source-file file-names-order void-key-ends operators-keep-file"
ADDED = """Rules beyond the text. N1 to N4 and M are those of proofs/graupel-erasure.md.
  N0 holds in the model, but under found-by-committee.
  N1 table-beside: a table is written beside the copy under its hash, which goes once the new one is durable
  N2 source-file: a new place is told only on a file on the old committee, and the first user tests such a file
  N3 file-names-order: file-whole, and a file that fails bars its key until a file of at least its order is taken
  N4 void-key-ends: the dealer says void only where no deal or string stands, under a key that ends with the deal
  M operators-keep-file: operators keep the file on their committee; a host takes a file, a file leads and a key is
    used only after operators of more than g = min(N - T, (N - 1)/2) lines have said so
  refuse-on-failure: a draw, start of a run, write or take is refused if a file, or the key of a place, fails
  refuse-start-too: so is a start of the host
  file-whole: a file is written whole or not at all
  key-apart: a cut in the write of the key leaves the binding as it was
  bind-before-last: the key goes into the binding before round 31 leaves
  state-with-runs: the state names live runs and batches
  finish-where-keys-gone: step 3 also ends each place whose keys are gone
  operators-stay: at most N - T lines are faulty or without operator until a higher file is in each ledger
  erase-on-word: a host takes a file only as a word of its operator"""

CASES = [  # a case; what breaks under N0 alone, under CARE (None: not run) and under ALL
    ("2 1 9 0 0 G01,M23 cuts give-ups tables", "", "", ""),
    ("2 1 2 2 0 G01,M01 cuts give-ups tables", "TABLE STALE-UNREAD", "STALE-UNREAD", "STALE-UNREAD"),
    ("2 1 1 1 0 G012,M012 cuts give-ups tables", "STALE-UNBOUND STALE-UNREAD", "STALE-UNBOUND STALE-UNREAD", "STALE-UNREAD"),
    ("2 1 0 0 0 G012,M345 handed give-ups", "STALE-UNBOUND", None, ""),
    ("2 2 1 0 0 G012,M012 cuts one-run-of-moves", "STALE-UNBOUND", None, ""),
    ("2 1 1 0 1 W012,M012 cuts takeovers", "FROZEN-BAR", "", ""),
    ("2 1 1 0 1 W01,M234 cuts takeovers silent", "FROZEN-BAR FROZEN-WORDS", "FROZEN-WORDS", ""),
    ("2 2 1 0 1 F012,M012 cuts reads", "", None, ""),
    ("2 2 0 0 1 F012,M012 losses reads", "GONE", None, "GONE"),
    ("2 2 1 0 9 F01,M23 cuts reads takeovers sound-from-mark", "", None, ""),
    ("2 1 1 0 1 F012,M345 cuts losses give-ups", "STALE-UNREAD STUCK GONE", "STALE-UNREAD STUCK GONE", "STALE-UNREAD STUCK GONE"),
    ("2 1 0 0 2 F012,M012 takeovers reads losses sound-from-mark", "STALE-UNREAD STUCK GONE", "GONE", "STALE-UNREAD STUCK GONE"),
    ("2 1 1 0 1 F012,M345 cuts takeovers silent", "FROZEN-WORDS", "FROZEN-WORDS", ""),
    ("2 1 0 0 9 F012,M123 takeovers silent reads own-ledgers", "FROZEN-WORDS", None, ""),
    ("2 1 0 0 1 F01,M234 takeovers silent own-ledgers release", "FROZEN-WORDS", None, ""),
    ("2 1 0 0 2 F012,M345 takeovers reads false-source dead-targets", "", None, ""),
    ("2 1 2 2 0 F01,M01,M01 cuts tables", "TABLE STALE-UNREAD", "STALE-UNREAD", "STALE-UNREAD"),
    ("2 1 0 0 1 F012,M012,M012 reads takeovers", "", None, ""),
    ("2 1 0 0 9 F012,M34@1,M56@1 takeovers reads", "", None, ""),
    ("2 1 0 0 0 F01,M01,M01,M01 give-ups", "", None, ""),
    ("2 1 1 0 0 G01,F01,M01,N01 cuts", "", "", ""),
    ("2 1 1 1 0 F01,F01,M01,N01 cuts", "STALE-UNREAD", "STALE-UNREAD", "STALE-UNREAD"),
    ("2 1 1 1 0 F012,A012,M012 cuts tables same-table", "STALE-UNREAD", "STALE-UNREAD", "STALE-UNREAD"),
    ("2 1 1 1 0 D012,M012 cuts tables give-ups", "STALE-UNREAD", "STALE-UNREAD", "STALE-UNREAD"),
    ("2 1 0 0 1 D01,M01,M01 reads takeovers give-ups", "", None, ""),
    ("2 1 0 0 1 D01,M234 takeovers silent", "FROZEN-WORDS", None, ""),
    ("2 1 0 0 0 D012,M012 remove-row reads give-ups", "LOST ENDED", None, ""),
    ("2 1 0 0 9 F0123,M0123 reads takeovers", "", None, ""),
    ("3 1 0 0 9 F012,M345 reads takeovers silent", "", None, ""),
    ("3 1 0 0 2 F0123,M4567 reads sound-from-mark", "", None, ""),
    ("3 1 0 0 1 F0123,M4567 takeovers silent", "FROZEN-WORDS", None, ""),
    ("3 1 1 0 9 F0123,M0123 cuts reads takeovers silent", "", None, ""),
]
BREAKS = [  # the clause, a least case, the claim, and what breaks under each added rule
    ("A, write a table again: over a copy that fails", "2 1 2 2 0 F01 cuts tables", "TABLE", [("table-beside", ""), ("refuse-start-too", "TABLE")]),
    ("the same at 2 of 3", "2 1 3 3 0 F012 cuts tables", "TABLE", [("table-beside", "")]),
    ("D, remove a record: void on a lasting key", "2 1 0 0 0 D01 remove-row reads", "ENDED", [("void-key-ends", "")]),
    ("D, void, a start, tell the state: a listed deal goes on", "2 1 1 3 0 D01 remove-row cuts", "ENDED", [("void-key-ends", "")]),
    ("K.9 step 2, K.11: a run gives no key until its store", "2 1 0 0 0 G012,M012", "STALE-UNBOUND",
     [("source-file", ""), ("bind-before-last", "")]),
    ("the same, where the host drops the file", "2 1 0 0 0 G012,M345 handed", "STALE-UNBOUND", [("source-file", ""), ("bind-before-last", "")]),
    ("A, take: binding and share fail", "2 1 0 2 0 F01,M23", "STALE-UNREAD", [("refuse-on-failure", "")]),
    ("A, a start: the file fails", "2 1 1 1 0 F01,M23 cuts", "STALE-UNREAD", [("refuse-on-failure", "STALE-UNREAD"), ("refuse-start-too", "")]),
    ("K.9 step 3: the record is cut, and the binding is lost", "2 1 1 0 1 F012,M012 cuts losses state-with-runs", "STUCK", [("finish-where-keys-gone", "STALE-UNREAD")]),
    ("K.9: binding and share are both damaged", "2 1 0 0 2 F012,M012 losses state-with-runs", "STUCK", [("finish-where-keys-gone", "STALE-UNREAD STUCK")]),
    ("A, tell the state; B, give up: runs are not named", "2 1 0 0 1 F012,M345 losses", "GONE", [("state-with-runs", "")]),
    ("A, a start: a cut file stands and bars its key", "2 1 1 0 1 G012 cuts takeovers", "FROZEN-BAR",
     [("file-whole", ""), ("file-names-order", ""), ("operators-keep-file", "")]),
    ("the same, with a lost place", "2 1 1 0 1 G012 cuts losses state-with-runs", "FROZEN-BAR", [("file-whole", ""), ("operators-keep-file", "")]),
    ("B, head: fewer than T corrupt operators", "2 1 0 0 1 F01,M234 takeovers own-ledgers", "FROZEN-WORDS",
     [("operators-keep-file", ""), ("operators-stay", ""), ("erase-on-word", "FROZEN-WORDS")]),
    ("A, retire; B names no duty to stay", "2 1 0 0 1 F01,M234 losses silent state-with-runs", "FROZEN-WORDS",
     [("operators-keep-file", ""), ("operators-stay", "")]),
]
READINGS = [  # a clause with two readings, or a limit of an added rule: the case, the word for the second reading, both outcomes
    ("A, a start: the bar covers batches", "2 1 1 0 0 G01 cuts", "bar-covers-batch", "", "FROZEN-BAR"),
    ("D, bytes of the table: each offer is written", "2 1 2 0 0 D01 cuts tables", "dealt-table-on-offer", "", "TABLE"),
    ("the same, by a dealer that names the table of another key", "2 1 2 0 0 F01,A01 cuts tables same-table", "dealt-table-on-offer", "", "TABLE"),
    ("G.12.1: records are found by the committee of the place, at a give-up", "2 1 0 2 0 F012 give-ups", "found-by-committee", "", "LOST ENDED"),
    ("the same, in step 3", "2 1 0 1 0 F01,M23", "found-by-committee", "", "STALE-UNREAD"),
    ("N2 without M, beside a cheater in the key generation", "2 1 0 0 1 G012,M012 takeovers source-file", "operators-keep-file", "FROZEN-FILE", ""),
    ("N2 without M, after a move", "2 1 0 0 1 F01,M234 takeovers operators-stay source-file", "operators-keep-file", "FROZEN-FILE", ""),
    ("M without N2, where two cheaters give the words", "3 1 0 0 2 G0123,M234 takeovers dead-targets operators-keep-file", "source-file", "STALE-UNBOUND", ""),
    ("M at 2 of 4, with g = N - T", "2 1 0 0 2 F01,M2345 losses silent operators-keep-file state-with-runs", "words-above-n-less-t", "", "FROZEN-WORDS"),
    ("STALE counts each place that was drawn for a move", "2 1 0 2 0 F01,M01@2,M01@1", "wide", "STALE-UNREAD", "STALE-UNREAD STALE-FLOOR"),
    ("the same, under file-names-order", "2 1 1 2 0 F01,M01@2,M01@1 cuts file-names-order", "wide", "STALE-UNREAD", "STALE-UNREAD"),
    ("a lower file is handed, and operators drop B's test at a telling", "2 1 0 2 0 F012,M012@2,M012@1", "no-order-at-tell", "STALE-UNREAD", "STALE-UNREAD STALE-FLOOR"),
    ("the same, under N3", "2 1 0 2 0 F012,M012@2,M012@1 file-names-order", "no-order-at-tell", "STALE-UNREAD", "STALE-UNREAD"),
    ("STALE counts hosts that were handed a file", "2 1 0 0 0 G012,M345", "handed", "", "STALE-UNBOUND"),
    ("a damaged place, under refuse-on-failure", "2 1 0 0 2 F012,M012 losses state-with-runs refuse-on-failure", "handed", "", "STALE STUCK LINES"),
    ("a cut binding of another key, under refuse-on-failure", "2 1 1 0 0 F01,G01,M01 cuts refuse-on-failure", "handed", "", "STALE LINES"),
    ("a cut binding of another key, if it stops the start", "2 1 1 0 0 F01,G01 cuts refuse-on-failure", "refuse-start-too", "", "FROZEN-BAR"),
    ("the same, if the key is written apart", "2 1 1 0 0 F01,G01 cuts refuse-start-too", "key-apart", "FROZEN-BAR", ""),
    ("a damaged binding, if it stops the start", "2 1 1 0 2 F012,M012 cuts losses state-with-runs key-apart refuse-on-failure", "refuse-start-too",
     "STALE-UNREAD STUCK", "STALE-UNREAD STUCK FROZEN-BAR"),
    ("reads that fail for a time, if they stop the start", "2 1 2 2 0 F01,M01,M01 cuts tables key-apart" + ALL, "refuse-start-too", "STALE-UNREAD", ""),
    ("the same, from a key generation", "2 1 1 1 0 G012,M012 cuts give-ups tables key-apart" + ALL, "refuse-start-too", "STALE-UNREAD", ""),
    ("a file leads before it has its words", "2 1 0 0 2 F01,M234 losses dead-targets operators-keep-file state-with-runs", "file-leads-at-once", "", "FROZEN-WORDS"),
    ("kept files are not shown", "2 1 0 0 1 F01,M234 takeovers own-ledgers operators-keep-file", "no-hand-on", "", "FROZEN-WORDS"),
    ("marks that are offered again and cut", "2 1 2 0 1 W012 cuts losses state-with-runs operators-keep-file", "marks-tear", "", ""),
]
PLAIN = [  # the bold words of A dropped, but for the two that K.9 names
    ("2 1 1 0 0 F01,M01 cuts tables plain", "TABLE"),
    ("2 1 2 0 0 F012,M012 cuts tables plain", "TABLE"),
    ("2 1 1 0 0 F01,A01 cuts tables same-table plain", "TABLE"),
    ("2 1 2 0 0 D012 cuts tables plain", "TABLE"),
    ("2 1 2 0 0 F012,M012 cuts tables plain table-beside", ""),
    ("2 1 1 0 1 G012 cuts takeovers plain", ""),
    ("2 1 2 0 0 G012,M012 cuts plain", "STALE-UNBOUND"),
    ("2 1 2 0 0 F01,M01,M01 cuts give-ups plain", ""),
    ("2 1 0 0 1 F012,M345 losses give-ups state-with-runs plain", "GONE"),
]
CONTROLS = [  # a case, the clauses that are dropped or split, and the claim that must break with them and hold without
    ("2 1 2 0 0 F01,M01 cuts tables", "table-rewritten", "TABLE"),
    ("2 1 2 0 0 F01,A01 cuts tables same-table", "table-rewritten", "TABLE"),
    ("2 1 1 1 0 F01,M01 cuts tables", "no-table-again", "TABLE"),
    ("2 1 1 0 1 F012,M345 cuts tables losses no-table-again", "table-after-share", "TABLE"),
    ("2 1 0 0 0 F01,M01,M01", "bind-at-tell", "STALE"),
    ("2 1 0 0 0 F01,M23,M01 handed", "bind-at-tell", "STALE"),
    ("2 1 0 0 0 F01,M23,M01 handed", "bind-at-store", "LINES"),
    ("2 1 0 0 0 F01,M01,M01 wide", "no-floor-at-draw", "STALE-FLOOR"),
    ("2 1 0 0 0 F012,M012,M012", "no-floor-at-draw no-order-at-tell", "STALE-FLOOR"),
    ("2 1 1 0 0 F01,M01,M01 cuts wide", "file-in-place", "STALE-FLOOR"),
    ("2 1 0 1 0 F01,M01,M01 wide", "no-bar", "STALE-FLOOR"),
    ("2 1 0 2 0 W01,M01,M01 wide", "failed-file-gives-way", ""),
    ("2 1 1 1 0 F01,M01,M01 cuts wide file-whole", "lower-file-stays", "STALE-FLOOR"),
    ("2 1 1 0 0 F01,M23 cuts", "no-repeat-at-start", "STALE"),
    ("2 1 1 0 0 F01,M23 cuts", "erase-before-file", ""),
    ("2 1 1 0 0 F01,M23 cuts", "share-first", ""),
    ("2 1 1 0 0 F01,M23 cuts", "find-by-share", "STUCK"),
    ("2 1 1 0 0 F01,M23 cuts", "share-first find-by-share", "STALE"),
    ("2 1 0 1 0 F01,M23 file-whole", "key-not-from-share", "STALE-UNREAD"),
    ("2 1 0 0 0 F01,M01,M01", "runs-stay", "GONE"),
    ("2 1 0 0 0 F01,M01,M01", "runs-stay no-file-test-at-write no-keys-test-at-write", "LINES"),
    ("2 1 0 0 0 F01,M23", "batches-stay", "GONE"),
    ("2 1 0 0 0 F01,M23", "keys-stay", "STALE"),
    ("2 1 0 0 0 F01,M23", "tags-stay", "STALE"),
    ("2 1 0 0 0 D01,M23", "link-stays", "STALE"),
    ("2 1 0 0 0 F01,A01", "any-key-erases", "ENDED"),
    ("2 1 0 0 0 F01,M23", "any-order-erases", "ENDED"),
    ("2 1 0 0 0 F01,M01,M01", "source-only", "LINES"),
    ("2 1 0 0 1 F012,M345 takeovers", "no-mark", "ENDED"),
    ("2 1 0 0 1 F012,M345 takeovers", "mark-some-tags", "ENDED"),
    ("2 1 1 0 1 F012,M345 cuts takeovers", "echo-first", "ENDED"),
    ("2 1 1 0 1 F012,M345 cuts takeovers", "tags-from-cut", "ENDED"),
    ("2 2 0 0 0 F01,M01", "store-twice", "ENDED"),
    ("2 2 0 0 0 F01,M01", "store-twice", "NAMES"),
    ("2 1 0 0 0 G012,M012", "no-file-test-at-write", "STALE"),
    ("2 1 0 0 0 F01,M01,M01", "no-file-test-at-start", ""),
    ("2 1 0 0 0 F01,M23 give-ups", "no-keys-test-at-write", ""),
    ("2 1 1 0 0 G012,M012 cuts", "key-after-share", "STUCK"),
    ("2 2 0 0 0 G012,M012 one-run-of-moves", "no-note", "STALE"),
    ("2 1 0 0 0 F01,M01,M01", "write-split", "LINES"),
    ("2 1 0 0 0 F01,M23 give-ups", "write-split", "ENDED"),
    ("2 1 0 0 0 F01,M23 give-ups", "give-up-split", "ENDED"),
    ("2 1 0 0 0 F01,M23 give-ups", "give-up-stored", "ENDED"),
    ("2 1 0 0 0 F01,M23 give-ups", "give-up-keys-of-stored", "ENDED"),
    ("2 1 0 1 0 F01,M23 give-ups", "give-up-unread", "ENDED"),
    ("2 1 0 0 0 F01,M23 give-ups", "give-up-keeps-runs", "GONE"),
    ("2 1 0 0 0 F01,M23 give-ups", "give-up-keeps-runs no-keys-test-at-write", "ENDED"),
    ("2 1 0 0 1 F012,M345 losses give-ups state-with-runs", "give-up-keeps-tags", ""),
    ("2 1 0 0 1 F012,M345 losses give-ups state-with-runs", "missing-share-is-gone", "GONE"),
    ("2 1 0 0 1 F012 losses", "loss-keeps-batch", "GONE"),
    ("2 1 0 0 0 F01,M23", "retire-stored", "ENDED"),
    ("2 1 0 0 0 F01,M01@1,M01@1", "no-order-at-naming", ""),
    ("2 1 0 0 1 F012,M34@1,M56@1 takeovers", "no-order-at-tell", "LINES"),
    ("2 1 0 0 0 F01,M01@1,M01@1", "no-order-at-naming no-order-at-tell", "LINES"),
    ("2 1 0 0 0 F01,M01@1,M01@1", "no-order-at-naming no-order-at-tell equal-erases", "ENDED"),
    ("2 1 0 0 1 F012 takeovers", "one-word-enters", "FROZEN-WORDS"),
    ("2 1 0 0 1 F01,M234 takeovers operators-stay", "retired-operators-taken", "FROZEN-WORDS"),
    ("2 1 0 0 1 F01,M234 takeovers silent own-ledgers operators-stay", "no-hand-on", ""),
    ("2 1 0 0 0 D01,M23", "dealer-keeps", "ENDED"),
    ("2 1 0 0 0 D012,M012", "publish-unreported", "STALE-UNBOUND"),
    ("2 1 0 0 1 F01,M23 reads", "over-bound", "ENDED"),
    ("2 1 0 0 2 F012,M345 losses", "over-bound", "ENDED"),
]
CLAUSES = {
    "table-rewritten": "A write: a copy that reads whole is not written again", "no-table-again": "A: write a table again",
    "table-after-share": "K.7 step 3: the table first", "bind-at-tell": "K.9: the binding at the draw, against one at the telling",
    "bind-at-store": "K.9: the binding at the draw, against one at the write", "no-floor-at-draw": "A draw: no higher file",
    "no-order-at-tell": "B tell: no equal or higher order is entered", "file-in-place": "A take: beside the held file",
    "no-bar": "A start: a file that fails bars its key", "failed-file-gives-way": "A take: then only as a word",
    "lower-file-stays": "A start: a lower file goes", "no-repeat-at-start": "K.9 step 3: a restart repeats it",
    "erase-before-file": "K.9 step 3: the file first", "share-first": "K.9 step 3: shares last",
    "find-by-share": "A take: the key by the binding", "key-not-from-share": "A take: else by the share",
    "runs-stay": "K.9 step 3: runs end", "batches-stay": "K.9 step 3: batches end", "keys-stay": "K.9 step 3: ML-KEM keys go",
    "tags-stay": "K.9 step 3: tags go", "link-stays": "K.9 step 3, S: the key of a link goes",
    "no-file-test-at-write": "K.10: no higher file at the write", "no-keys-test-at-write": "K.10: keys stand at the write",
    "any-key-erases": "K.9 step 3: places of this key", "any-order-erases": "A take: the order from the signed report",
    "source-only": "K.9 step 3: each lower place, against the source alone", "no-mark": "K.9 step 1: the mark",
    "mark-some-tags": "K.7 step 4: all tags", "echo-first": "K.7 step 4: tags after the writes",
    "tags-from-cut": "K.9: tags only from a whole share", "store-twice": "K.7, K.8: no share stands, and other runs end",
    "no-file-test-at-start": "A start a run: no higher file", "key-after-share": "K.9 step 2: the key in the binding first",
    "no-note": "K.9 step 2: the note", "write-split": "K.9: test and write are one step",
    "give-up-split": "K.11: test and give-up are one step", "give-up-stored": "K.9 step 4: no operator erases a share, here of a target",
    "give-up-keys-of-stored": "K.11: no give-up where a share stands, here of a target", "give-up-unread": "K.9: a share that fails stands",
    "give-up-keeps-runs": "K.11: runs end at a give-up", "give-up-keeps-tags": "A give up: tags go",
    "missing-share-is-gone": "A start: a share that is missing beside tags stands", "loss-keeps-batch": "S: a batch goes with its record",
    "retire-stored": "A retire, K.11: nothing stands, here of a target", "no-order-at-naming": "B name: above all in the ledger",
    "equal-erases": "K.9 step 3: strictly below", "one-word-enters": "B enter: words for T lines",
    "retired-operators-taken": "B head: until a higher file is in each ledger", "no-hand-on": "B hand on",
    "dealer-keeps": "G.13: the dealer erases", "publish-unreported": "G.13: all reports first", "over-bound": "g + 1 faulty places",
}
GROUPS = [("LOSS", "LOST ENDED TABLE"), ("STALE", "STALE STALE-UNBOUND STALE-UNREAD STALE-FLOOR STUCK"), ("GONE", "GONE"),
          ("FROZEN", "FROZEN-BAR FROZEN-WORDS FROZEN-FILE"), ("NAMES", "NAMES"), ("LINES", "LINES")]

wanted = [c + w for c, *e in CASES for w, x in zip(("", CARE, ALL), e) if x is not None]
wanted += [x for _, c, b, m in BREAKS for x in [c + " only:" + b] + [c + " " + w for w, _ in m]]
wanted += [x for _, c, w, _, _ in READINGS for x in (c, c + " " + w)] + [c for c, _ in PLAIN]
wanted += [x for c, w, b in CONTROLS for x in (c, c + " " + w + (" only:" + b if b else ""))]
wanted = list(dict.fromkeys(wanted))
with tempfile.TemporaryDirectory() as folder:
    subprocess.run(["cc", "-O3", "-o", folder + "/search", "_erasure-graupel.c"], check=True)
    run = lambda c: subprocess.run([folder + "/search", *c.split()], capture_output=True, text=True).stdout
    found = dict(zip(wanted, ThreadPool(4).map(run, wanted, 1)))
bad = 0


def result(case):
    """The broken claims, the count of states, whether the search ended, and the schedules."""
    head, *rest = found[case].splitlines() or [""]
    got = re.fullmatch(r"(.*) (in all|after) (\d+) states", head)
    if not got:
        return None, 0, False, {}
    return got[1].replace("kept", ""), int(got[3]), got[2] == "in all", dict(line.strip().split(": ", 1) for line in rest)


def judge(ok):
    global bad
    bad += not ok
    return "" if ok else "  UNEXPECTED"


def verdicts(case, want, label):
    got, states, ended, _ = result(case)
    parts = []
    for name, members in GROUPS:
        hit = [m for m in members.split() if m in (got or "").split()]
        parts.append(name + " " + ("kept" if not hit else "broken" if hit == [name] else "broken (" + ", ".join(hit) + ")"))
    print(f"  {label}: {states} states; " + "; ".join(parts) + judge(ended and got == want))


def schedule(case, claim):
    steps = result(case)[3].get(claim, "")
    needs = [text for pattern, text in ((r"read\(h|control", "an exposed place or a controlled host"), (r"lose\(", "a lost part"),
             (r"operator-[ts]", "an operator that is corrupted or leaves"), (r"read\(dealer", "a late read of the dealer"),
             ("crash", "a crash"), ("fails", "a failed read")) if re.search(pattern, steps)]
    print(f"    {claim}: {steps}\n    needs: " + (", ".join(needs) or "the schedule alone") + judge(steps and "?" not in steps))


def outcome(case, want):
    got, states, ended, _ = result(case)
    return (got or "kept" if got is not None else "not ended") + f", {states} states" + judge(ended and got == want)


print(ADDED + "\n\nThe specification, with Tables A to C, S and D")
for case, *expected in CASES:
    print(case)
    for words, want, label in zip(("", CARE, ALL), expected, ("N0 alone", "refuse-on-failure, N1, N3", "N1 to N4, M")):
        if want is not None:
            verdicts(case + words, want, label)
print("\nSchedules that break a claim under N0 alone")
for clause, case, claim, rules in BREAKS:
    print(f"{clause}\n  {case}")
    schedule(case + " only:" + claim, claim)
    for words, want in rules:
        print(f"  with {words}: " + outcome(case + " " + words, want))
        for other in [c for c in want.split() if not c.startswith("STALE-UN")]:
            schedule(case + " " + words, other)
print("\nReadings, and limits of the added rules")
for clause, case, word, one, two in READINGS:
    print(clause)
    for label, run, want, other in ((case, case, one, two), ("with " + word, case + " " + word, two, one)):
        print(f"  {label}: {outcome(run, want)}")
        for claim in sorted(set(want.split()) - set(other.split()))[:1]:
            schedule(run, claim)
print("\nThe bold words of Table A dropped")
for case, want in PLAIN:
    print(f"{case}: " + outcome(case, want))
    for claim in want.split():
        schedule(case, claim)
print("\nControls: one clause dropped or split")
for case, words, claim in CONTROLS:
    whole, states, ended, _ = result(case)
    print(f"{words} ({'; '.join(CLAUSES[w] for w in words.split())})")
    if claim:
        print(f"  {case}: no {claim} under the whole rule, {states} states" + judge(ended and claim not in whole.split()))
        schedule(case + " " + words + " only:" + claim, claim)
    else:
        print(f"  {case}: nothing more breaks; " + outcome(case + " " + words, whole))
print(f"\n{len(wanted)} searches, {sum(result(c)[1] for c in wanted)} states")
sys.exit(bad > 0)
