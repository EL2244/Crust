#!/usr/bin/env python3
"""Exhaustive search of erasure in Gyre: specs/gyre.md B.1, B.6 and B.8, with Table A of proofs/gyre-links.md and Table 5a of
proofs/second-committees.md. Rules A and B and premises P1 to P5 are those of proofs/gyre-erasure.md. Rule C, (C1), (K) and the readings
R1, R2 and R4 are those of proofs/gyre-erasure-hosts.md.

Run: python3 erasure-gyre.py

It needs a C compiler, four cores and 2 GB, and takes about two minutes. The model is _erasure-gyre.c, whose first lines explain a case.
Exit code 0 if each outcome is the one that this file expects. A claim is called kept only if the search ended.

Model. A place is one party under one label: master seed, link seed, stored share, filed words, processes and links. Signatures, hashes
and shares are sound but for exposed places. The adversary is coordinator and network. It orders all acts, holds gifts, acknowledgements and proofs
back, runs records of its own, poses as an old record under any name, crashes hosts, makes reads fail, and picks the time of each word of
a caller. It controls or damages at most f places of the first record and of each target of the key, counted from the draw of a master
seed to its erasure, and a host with no such place is free. P5 is no premise: each act has the tests and the grain that the text gives it.
All cases take R1, R2 and R4 but where a word drops one, so a failed read only stops an act, but for a stored proof.
Settings. careless: callers approve any task and any erasure (else they note purposes, keep labels rising and give the word to erase as
B.1 asks). proofs: hosts and callers store proofs, and a join needs the proof of its name. clean: no host is read or controlled.
late-control: only hosts with no place left are. leave: a host with no place left goes away. split: at most f places are read or
controlled, at most min(N - T, (N - 1)/2) are controlled, lost or read before the first proof of their record appears. open: a target has
no bound before its first gifts. mem, phase, births: processes, links, notices and draws are steps of their own. sell: holders of shares
outside the key's tree move them to strangers. filed: the word to erase is a step of its own. bad-reads: a start misreads a stored proof.
volatile: each stored proof is lost at once. true-source: newcomers are told the true old record.
Added rules. keep-proof: a proof that fails a read stays. kept is (K): a newcomer writes the proof beside its share for good and signs, and a
share goes or a join is approved only on a full proof, one with more than min(N - T, (N - 1)/2) such signatures. line: a proof travels
with the proofs of the moves before it, and with kept-line they are written beside the share too. rule-c is (C1) with Rule C: labels rise
along a line, and a place goes on a chain of proofs from an ancestor of its record to a higher label, under (K) only on a full last proof.
word-applies: a filed word applies the stored proofs. seeds-by-b: Rule B takes nameless seeds. b-without-word: Rule B asks for no word.

LOSS    a true share with both seeds is gone from a sound place, and no pair of name and record is whole with both seeds at each sound place.
KEY     no pair has f + 1 true shares at sound places.            GONE   an erased or given-up place holds a seed, share, process or link.
NAMES   two names of one purpose have a proof of a move, or more than (N + f)/2 certificates.
FROZEN  no pair has T sound holders and, unless it comes from key generation, a proof of its move at a clean host.
LINES   two pairs can sign, and neither a stored proof nor a later move ends one of them.   FORK   both can also move.
STALE   a clean host with nothing left to do stores a proof and holds a secret of another unexposed place of the key, by kind of place.
Left out: the inside of a batch, blame and the coordinator's use of notices, secrecy of the key (gyre/retired_keys.py has these two for master
seeds), the learning of keys and counts by callers, committees with different T or f, hedged draws, keys of tags, clocks, imports, shared
seeds, and hosts whose notes are changed.
In a schedule h3 is a host, r1 a record in the order of the case, a and b are keys, and y1 and y1' are names from two batches toward r1.
"""
import re
import subprocess
import sys
import tempfile
from multiprocessing.pool import ThreadPool

ONE, FOUR, TWICE = "3 1 1 K012 M7:a:345", "3 1 1 K0123 M7:a:4567", "3 1 2 K012 M7:a:345"
APART, SHARED, CHAIN = ONE + " M9:a:678", ONE + " M9:a:345", ONE + " M11:1:012"
FALSE, TWO_KEYS, KEEP = "3 1 1 K0123 M7:!a:4567 A1", "3 1 1 K01234=aabbx", " careless proofs volatile kept"
SPECIFIED = [  # text, case, claims that break
    ("one move, 3 of 3", TWICE + " careless mem phase births damage", ""),
    ("one move, 3 of 4", "3 1 2 K0123 M7:a:4567 careless mem phase births damage", ""),
    ("two targets, retries", "3 1 2 K0123 M7:a:4567 M9:a:89AB careless", ""),
    ("two targets on shared hosts", SHARED + " careless mem phase", ""),
    ("two targets on the old hosts, retries", "3 1 2 K0123 M7:a:0123 M9:a:0123 careless births", ""),
    ("a chain on the same hosts", "3 1 1 K0123 M7:a:0123 M11:1:0123 careless births phase damage", ""),
    ("four records on the same hosts", "3 1 1 K012 M7:a:012 M9:a:012 M11:1:012 careless births", ""),
    ("five records", APART + " M11:1:678 M13:2:345 careless", ""),
    ("four records, split bounds, open targets", FOUR + " M9:a:89AB M11:1:89AB careless split open", ""),
    ("key generation run twice, then a move", "3 1 2 G0123 M7:a:0123 careless births", ""),
    ("key generation run twice, processes", "3 1 2 G0123 careless births mem", ""),
    ("two keys of one record, both move", "3 1 2 G01234 M7:a:567 M9:b:567 careless sell", ""),
    ("a false old record, and moves from both", ONE + " M8:!a:345 M11:1:678 M12:1@2:678 careless sell", ""),
    ("two records of one purpose", "3 1 2 K0123 M7:a:4567 W1 M9:a:4567 careless", ""),
    ("two parties on one machine", "3 1 2 K0123 M7:a:4567 one:45 one:01 careless mem phase", ""),
    ("5 of 7, two targets on the old hosts", "5 2 1 K0123456 M7:a:0123456 M9:a:0123456 careless", ""),
    ("4 of 5, two targets on shared hosts, retries", "4 1 2 K01234 M7:a:56789 M9:a:56789 careless", ""),
    ("name not tied to the batch, link keys not signed", TWO_KEYS + " M7:!a:567 A1 M9:b:567 careless sell no-name-link no-link-signature", ""),
    ("stored proofs, one move", FOUR + " proofs mem", "FROZEN LINES"),
    ("stored proofs, one move on the same hosts", "3 1 1 K0123 M7:a:0123 proofs mem phase", ""),
    ("stored proofs, one move, clean hosts that stay", FOUR + " proofs clean mem phase", ""),
    ("stored proofs, a party that stored nothing", "3 1 1 K0123=aaan M7:a:0123 proofs clean mem phase", ""),
    ("stored proofs, two targets", APART + " proofs clean filed", "LINES"),
    ("stored proofs, two targets on shared hosts", SHARED + " proofs clean filed",
     "LINES STALE:higher STALE:lower-seed STALE:lower-share-no-word STALE:lower-share-with-word"),
    ("stored proofs, a chain back to the old hosts", CHAIN + " proofs clean", "FORK LINES STALE:older"),
]
BREAKS = [  # claim, text, case; then each added rule with its case (the claim must be kept there)
    ("FROZEN", "old hosts erase and leave (B.8)", FOUR + " proofs clean leave", [("kept", FOUR + " proofs clean leave kept")]),
    ("FROZEN", "old hosts erase and are controlled (B.8)", FOUR + " proofs late-control", [("kept", FOUR + " proofs kept"), ("join-unproved", FOUR + " proofs join-unproved")]),
    ("FROZEN", "a start drops a proof that it misreads (Table A)", FOUR + " proofs clean bad-reads",
     [("keep-proof", FOUR + " proofs clean bad-reads keep-proof"), ("kept", FOUR + " proofs bad-reads kept")]),
    ("FROZEN", "N - f < T (B.8)", ONE + " proofs kept", [("N = 4", FOUR + " proofs kept")]),
    ("LINES", "the proof for the higher label is held back (B.8)", APART + " proofs clean", [("rule-c line", APART + " proofs clean rule-c line")]),
    ("FORK", "no old host sees its proof, and the next callers drop it", CHAIN + " proofs clean", [("line", CHAIN + " proofs clean line")]),
    ("FORK", "the same under (K) and line: the full proof goes with two givers", FOUR + " M11:1:89AB careless proofs kept line",
     [("kept-line", FOUR + " M11:1:89AB careless proofs kept line kept-line")]),
    ("FORK", "a higher label beside a lower name that moved (B.8)", APART + " M11:1:345 proofs clean line",
     [("rule-c", APART + " M11:1:345 careless proofs clean line rule-c")]),
    ("LINES", "equal labels", ONE + " M7:a:678 careless proofs clean", []),
    ("STALE:lower-share-with-word", "the word to erase comes after the proof", SHARED + " proofs clean filed",
     [("word-applies seeds-by-b", SHARED + " proofs clean filed word-applies seeds-by-b")]),
    ("STALE:lower-share-no-word", "no word to erase (B.6)", SHARED + " proofs clean filed",
     [("b-without-word seeds-by-b", SHARED + " proofs clean b-without-word seeds-by-b"), ("rule-c", SHARED + " proofs clean rule-c")]),
    ("STALE:lower-share-no-word", "a late store under the lower label", SHARED + " proofs clean b-without-word",
     [("seeds-by-b", SHARED + " proofs clean b-without-word seeds-by-b")]),
    ("STALE:lower-seed", "a nameless seed under the lower label (B.8)", SHARED + " proofs clean", [("seeds-by-b", SHARED + " proofs clean seeds-by-b")]),
    ("STALE:higher", "a seed or share under the higher label (B.8)", SHARED + " proofs clean", []),
    ("STALE:side", "the same after the lower name moved (B.8)", APART + " M11:1:678 proofs clean",
     [("rule-c line", APART + " M11:1:678 careless proofs clean rule-c line")]),
    ("STALE:older", "a share two moves back", CHAIN + " proofs clean", [("line", CHAIN + " proofs clean line")]),
    ("STALE:other-key", "a member of the key generation that stored a second key (B.8)", "3 1 1 K0123=aaac M7:a:0123 proofs clean", []),
    ("STALE:damaged", "a damaged share of the old record (B.8)", "3 1 1 K0123 M7:a:0123 proofs damage", []),
    ("STALE:damaged", "a damaged share under the lower label (B.8)", FOUR + " M9:a:4567 careless proofs damage",
     [("rule-c", FOUR + " M9:a:4567 careless proofs damage rule-c")]),
]
ALL = KEEP + " kept-line line rule-c"
ADDED = [  # all claims but the named ones are kept
    ("(K), four records", FOUR + " M9:a:89AB M11:1:89AB" + KEEP, "FORK LINES"),
    ("(K), two targets, narrow asks", FOUR + " M9:a:89AB careless proofs narrow-ask bad-reads kept", "LINES"),
    ("(K), a chain on the same hosts", "3 1 1 K0123 M7:a:0123 M11:1:0123 births" + KEEP, "FORK LINES"),
    ("(K), retries, split bounds, open targets", "3 1 2 K0123 M7:a:4567 M9:a:89AB split open" + KEEP, "LINES"),
    ("(K), key generation run twice", "3 1 2 G0123 M7:a:4567" + KEEP, ""),
    ("(K), 5 of 7, split bounds", "5 2 1 K0123456 M7:a:789ABCD split" + KEEP, ""),
    ("(K), 3 of 7, split bounds", "3 1 1 K0123 M7:a:456789A split" + KEEP, ""),
    ("(K), Rule C and lines, two targets, split bounds", FOUR + " M9:a:89AB split" + ALL, ""),
    ("(K), Rule C and lines, two targets on shared hosts, split bounds", FOUR + " M9:a:4567 split" + ALL, ""),
    ("(K), Rule C and lines, a chain, split bounds", FOUR + " M11:1:89AB split" + ALL, ""),
    ("(K), Rule C and lines, two targets, test and last act apart", FOUR + " M9:a:89AB phase" + ALL, ""),
    ("(K), Rule C and lines, four records", FOUR + " M9:a:89AB M11:1:89AB" + ALL, ""),
    ("(K), Rule C and lines, four records on shared hosts", FOUR + " M9:a:4567 M11:1:0123" + ALL, ""),
    ("(K), Rule C and lines, 4 of 5, a chain back to the old hosts", "4 1 1 K01234 M7:a:56789 M11:1:01234 split" + ALL, ""),
    ("(K), Rule C and lines, five records", APART + " M11:1:345 M13:2:678 clean" + ALL, ""),
    ("Rule C, four records, split bounds, open targets", FOUR + " M9:a:89AB M11:1:89AB careless split open rule-c", ""),
    ("Rule C, four records, test and last act apart", FOUR + " M9:a:89AB M11:1:89AB careless phase rule-c", ""),
    ("Rule C, a false old record", ONE + " M8:!a:345 M11:1:678 careless sell rule-c", ""),
    ("seeds-by-b and b-without-word, retries", "3 1 2 K0123 M7:a:4567 M9:a:4567 careless seeds-by-b b-without-word", ""),
]
READINGS = [  # claim, the narrow reading, case, its word
    ("STALE:old-seed", "R4: a start applies stored proofs to old names alone (B.6); nameless seed", "3 1 1 K0123=aaan M7:a:0123 proofs clean", "narrow-start"),
    ("STALE:lower-share-with-word", "the same; abandoned name", SHARED + " proofs clean filed word-applies seeds-by-b", "narrow-start"),
    ("FROZEN", "new callers ask old hosts and noted callers alone (B.6)", APART + " proofs clean", "narrow-ask"),
    ("LOSS", "R1: a link seed that fails a read is absent at the draw (B.1)", ONE + " careless clean", "absent-at-draw"),
    ("LOSS", "a write that succeeded is not durable (B.1), or a disk is restored (B.8)", ONE + " careless clean", "restore"),
    ("LOSS", "R2: two parties of one machine find a share by name and record alone (B.1; Table 5a adds the point)", ONE + " one:34 careless clean", "pair-alone"),
    ("LOSS", "R2: two parties of one machine lose the master seeds of a label together (B.1)", "3 1 1 K01234=abbbn one:04 careless sell clean", "label-wide"),
]
ROWS = [  # the table of section 4 of proofs/gyre-erasure.md; a claim with a minus sign is kept
    ("KEY", "parent, any approval: a fresh key goes", ONE + " careless clean", "no-parent"),
    ("KEY", "parent: strangers pose as the source of a live name", ONE + " true-source late-control", "no-parent"),
    ("KEY", "parent, in the test of a task alone: the same", ONE + " true-source late-control", "no-parent-test"),
    ("KEY", "parent: worthless shares under the true name", ONE + " clean", "no-parent"),
    ("KEY", "parent, in the test of a task alone: the same", ONE + " clean", "no-parent-test"),
    ("-LOSS", "record in an acknowledgement, alone", FALSE + " careless sell", "no-record"),
    ("-LOSS", "record in an acknowledgement, alone, two labels", ONE + " M8:!a:345 careless sell", "no-record"),
    ("KEY", "record in an acknowledgement, link keys not signed", FALSE + " careless clean no-link-signature", "no-record"),
    ("KEY", "record in an acknowledgement, one master seed for all labels", ONE + " M8:!a:345 clean one-master", "no-record"),
    ("KEY", "order of labels: siblings erase each other, the proof of the abandoned name last", APART + " clean", "any-order"),
    ("KEY", "order of labels: equal labels count as lower", ONE + " M7:a:678 careless clean", "any-order"),
    ("KEY", "order of labels: a proof erases its own target", ONE + " clean", "equal-order"),
    ("KEY", "origin", "3 1 1 K012345=aaabbb M7:a:678 M9:b:678 clean", "no-origin"),
    ("KEY", "origin, five places", TWO_KEYS + " M7:a:567 sell", "no-origin"),
    ("KEY", "zeros in key generation", "3 1 1 Z012 clean", "no-zeros"),
    ("KEY", "givers in a proof: none", ONE + " clean", "no-givers"),
    ("KEY", "givers in a proof: f", FOUR, "f-givers"),
    ("KEY", "the giver's test of the key", ONE + " clean", "no-key-test"),
    ("KEY", "P2", ONE + " clean", "no-p2"),
    ("KEY", "P2: keys that controlled callers show after a give-up are not counted", ONE + " births late-control", "late-keys"),
    ("KEY", "P1, f + 1 places", FOUR, "over"),
    ("LOSS", "acknowledgements of all newcomers but one", FOUR + " clean", "missing-acknowledgement"),
]
C = " careless clean"
CONTROLS = [
    ("KEY", "the acknowledgement leaves before the store", ONE + C, "acknowledgement-first"),
    ("LOSS", "the acknowledgement leaves after a failed store", TWICE + C, "acknowledgement-on-failure"),
    ("NAMES", "the same", TWICE + C, "acknowledgement-on-failure"),
    ("LOSS", "a store replaces a name", TWICE + C, "store-twice"),
    ("NAMES", "the same", TWICE + C, "store-twice"),
    ("LOSS", "store: test apart from write, beside a give-up", ONE + C, "store-apart"),
    ("NAMES", "store: test apart from write, two batches", TWICE + C, "store-apart"),
    ("NAMES", "store: test apart from write, two key generations", "3 1 2 G0123 careless", "store-apart"),
    ("-LOSS", "a store is cut at a crash", TWICE + " careless", "store-torn"),
    ("KEY", "the same, and the acknowledgement is sent again untested", ONE + C, "store-torn resend-untested"),
    ("-LOSS", "a store does not test its seed", TWICE + " careless", "store-unseeded"),
    ("LOSS", "the same, and a give-up ends no process: a late store", ONE + C, "store-unseeded processes-stay"),
    ("FROZEN", "the same: holders that cannot give", FOUR + " proofs clean", "store-unseeded processes-stay"),
    ("LOSS", "R1: a failed read frees the seed at a store", TWICE + C, "absent-at-store"),
    ("LOSS", "R1: a failed read frees the seed at a give-up", ONE + C, "absent-at-give-up"),
    ("LOSS", "R1: a failed read frees the seed at a proof", "3 1 1 K012345=aaabbb careless sell clean", "absent-at-proof"),
    ("LOSS", "a give-up takes the seeds of a share after its acknowledgement", ONE + C, "give-up-named"),
    ("LOSS", "give-up: test apart from erasure", ONE + C, "give-up-apart"),
    ("LOSS", "nameless seed on a proof: test apart from erasure", "3 1 1 K012345=aapbbb careless sell clean", "seed-apart"),
    ("KEY", "a host is retired by command after its acknowledgement", ONE + C, "command"),
    ("LOSS", "a newcomer erases the abandoned name when it stores the next", ONE + " M9:a:346" + C, "erase-at-store"),
    ("KEY", "the same, with retries", TWICE + " M9:a:3456" + C, "erase-at-store"),
    ("KEY", "Rule A tests the name alone", ONE + C, "by-name"),
    ("KEY", "an erasure takes each share of the same name", ONE + " M8:!a:345 sell" + C, "takes-along"),
    ("KEY", "a store replaces each share of the same name", ONE + " M8:!a:345" + C, "stores-over"),
    ("GONE", "a give-up ends no process", ONE + C + " mem", "processes-stay"),
    ("GONE", "an erasure on a proof ends no process", ONE + C + " mem no-give-up", "processes-stay"),
    ("LOSS", "the same clause: a later read signs the missing acknowledgement", ONE + " careless mem", "processes-stay"),
    ("GONE", "a give-up ends no link", ONE + C + " mem", "links-stay"),
    ("GONE", "an erasure on a proof ends no link", ONE + C + " mem no-give-up", "links-stay"),
    ("GONE", "a notice counts as an erasure", ONE + C + " phase", "notice-is-evidence"),
    ("GONE", "a label is used again", ONE + C, "label-again"),
    ("GONE", "link seed: test apart from write", ONE + C + " births", "draw-apart"),
    ("GONE", "a restored disk brings seeds back", ONE + C + " no-give-up", "restore"),
    ("STALE:damaged", "an erasure is cut after the share", "3 1 1 K012 M7:a:012 proofs clean", "erase-torn"),
    ("STALE:old-seed", "an erasure is cut after the name, narrow start", "3 1 1 K012 M7:a:012 proofs clean narrow-start", "erase-torn"),
    ("-STALE:old-share", "an erasure is cut after the master seed", "3 1 1 K012 M7:a:012 proofs clean", "seeds-first"),
    ("STALE:old-share", "the same, and a start applies no proof", "3 1 1 K012 M7:a:345 proofs clean", "seeds-first no-start"),
    ("STALE:old-share", "a start applies no proof", "3 1 1 K012 M7:a:012 proofs clean", "no-start"),
    ("FROZEN", "the proof is written after the erasure", FOUR + " proofs clean", "proof-apart"),
    ("FROZEN", "proofs are dropped early", FOUR + " proofs clean", "drop-early"),
    ("LINES", "a join needs no proof", ONE + " M11:1:678 proofs clean line", "join-unproved"),
    ("FROZEN", "(K): one signature less", FOUR + " proofs kept", "kept-one-less"),
    ("FROZEN", "(K): one signature less, split bounds", FOUR + " careless proofs kept split", "kept-one-less"),
    ("FROZEN", "(K): signature before the write", FOUR + " proofs kept", "kept-first"),
    ("FROZEN", "(K): the proof beside the share is dropped at a failed read", FOUR + " proofs kept", "kept-dropped"),
    ("FROZEN", "(K): for Rule A alone", APART + " proofs clean leave kept", "kept-old-only"),
    ("LINES", "(K): a join is approved on a proof that is not full", ONE + " M11:1:678 proofs clean kept line kept-line", "approve-bare"),
    ("FROZEN", "(K), limit: a place that is read late does not count as a holder", FOUR + " careless proofs kept split", "reads-block"),
    ("LINES", "Rule C, limit: only old hosts know both targets, and they leave", APART + " careless proofs clean leave kept line rule-c", "known"),
    ("-LINES", "the same, and they stay", APART + " careless proofs clean kept line rule-c", "known"),
    ("-LINES", "the same on shared hosts", SHARED + " careless proofs clean leave kept line rule-c", "known"),
    ("FROZEN", "(K), limit: the network leaves T of 6 holders that did not sign", "3 1 1 K0123 M7:a:456789 clean" + KEEP, "cut-off"),
    ("-FROZEN", "the same at 3 of 4", FOUR + " split" + KEEP, "cut-off"),
    ("FROZEN", "(K) and Rule C: a nameless place goes on a proof that is not full, and stores before the last act", APART + " clean phase rule-c" + KEEP, "c-bare"),
    ("FROZEN", "the same at 3 of 4", FOUR + " M9:a:89AB phase rule-c" + KEEP, "c-bare"),
    ("-FROZEN", "the same with test and erasure in one act", FOUR + " M9:a:89AB rule-c" + KEEP, "c-bare"),
    ("KEY", "Rule C without (C1)", "3 1 1 K012 M9:a:345 M5:1:678 rule-c" + C, "c-any-label"),
    ("KEY", "Rule C: zero counts as an ancestor", ONE + " rule-c" + C, "c-zero"),
    ("KEY", "Rule C: an equal label", ONE + " rule-c" + C, "c-equal"),
]
CLAIMS = ["LOSS", "KEY", "GONE", "NAMES", "FROZEN", "LINES", "FORK"]


def short(steps):
    """Joins equal steps of several hosts."""
    out = []
    for step in steps:
        host = re.search(r"h\d+", step) if not step.startswith("holders") else None
        text = step.replace(host[0], "@", 1) if host else step
        if host and out and out[-1][0] == text: out[-1][1].append(host[0])
        else: out.append((text, [host[0]] if host else []))
    return "; ".join(text.replace("@", "+".join(hosts)) for text, hosts in out)


jobs = [c for _, c, _ in SPECIFIED + ADDED]
for claim, _, case, rules in BREAKS: jobs += [f"{case} only:{claim}"] + [m for _, m in rules]
for claim, _, case, word in READINGS + ROWS + CONTROLS:
    jobs += [f"{case} {word}" if claim[0] == "-" else f"{case} {word} only:{claim}", case]
    if claim[0] != "-" and "clean" not in case.split(): jobs.append(f"{case} {word} clean".replace(" late-control", ""))
jobs = list(dict.fromkeys(jobs))
with tempfile.TemporaryDirectory() as folder:
    subprocess.run(["cc", "-O3", "-o", folder + "/search", "_erasure-gyre.c"], check=True)
    run = lambda c: subprocess.run([folder + "/search", *c.split(), "max:9000000"], capture_output=True, text=True).stdout.splitlines()
    done = dict(zip(jobs, ThreadPool(4).map(run, jobs, 1)))
bad = 0


def result(case):
    (state, count, *_), found = done[case][0].split(), {}
    for line in done[case][1:]:
        claim, rest = line.split(" ", 1)
        found[claim] = rest.split("; ")
    return state, int(count), found


def check(ok):
    global bad
    bad += not ok
    return "" if ok else "  UNEXPECTED"


def kept(case, claim):
    state, count, found = result(case)
    return f"{claim} kept in {count} states" + check(state == "ended" and claim not in found)


def broken(case, claim):
    found = result(f"{case} only:{claim}")[2].get(claim)
    if not found: return f"{claim} not broken" + check(False)
    counted = sum(s.endswith(("is controlled", "is read", "is damaged", "its disk")) for s in found) + ("x" in case.split("=")[-1].split()[0] and "=" in case)
    free = sum(s.endswith(("(free)", "leaves")) for s in found)
    return f"{claim} broken, {found[0]}, {counted} counted faults, {free} hosts gone after their erasure: {short(found[1:])}"


def table(title, rows):
    print(title)
    for text, case, want in rows:
        state, count, found = result(case)
        asked = CLAIMS if "proofs" in case.split() else CLAIMS[:4]
        verdict = ", ".join(f"{c} {'broken' if c in found else 'kept'}" for c in asked)
        if "proofs" in case.split() and "kept" not in case.split(): verdict += ", STALE " + (" ".join(c[6:] for c in found if c[:5] == "STALE") or "kept")
        verdict += "; whole after an erasure: " + (" ".join(done[case][0].split()[2:]) or "none")
        print(f"  {text} [{case}]: {count} states; {verdict}" + check(state == "ended" and sorted(found) == sorted(want.split())))


def controls(title, rows, whole):
    print(title)
    for claim, text, case, word in rows:
        print(f"  {text} [{case} | {word}]")
        if claim[0] == "-": print("    " + kept(f"{case} {word}", claim[1:])); continue
        print("    " + broken(f"{case} {word}", claim))
        if "clean" not in case.split():
            state, count, found = result(f"{case} {word} clean".replace(" late-control", ""))
            print(f"    on clean hosts: {claim} {'broken' if claim in found else f'kept in {count} states'}" + check(state == "ended"))
        print(f"    {whole}: " + kept(case, claim))


table("The rules as specified", SPECIFIED)
print("Claims that break as specified and under each added rule in the case, then with more rules. (B.8): that section states the limit or clause.")
for claim, text, case, rules in BREAKS:
    print(f"  {text} [{case}]\n    " + broken(case, claim))
    for name, ruled in rules: print(f"    with {name} [{ruled}]: " + kept(ruled, claim))
table("The added rules on larger cases", ADDED)
controls("Clauses with two readings", READINGS, "wide reading")
controls("The tests of the two rules, each dropped", ROWS, "with the test")
controls("Controls: a clause dropped or split", CONTROLS, "with the clause")
sys.exit(bad > 0)
