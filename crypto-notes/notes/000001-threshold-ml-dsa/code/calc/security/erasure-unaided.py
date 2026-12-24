#!/usr/bin/env python3
"""Exhaustive search of the steps on old shares in unaided Moulin (specs/moulin-unaided.md, sections 1, 2, 6, 8, 9).

Run: python3 erasure-unaided.py

It needs a C compiler, four cores and 3 GB, and takes about three minutes. The model is _erasure-unaided.c.
Exit code 0 if each search ends with the outcome that stands beside its case below.

Model. Tags, signatures and shares are ideal. A key file needs T signers on one name, each unexposed one with share
and mark. A share may be false at a place that is exposed at the first mark on its name. The adversary is coordinator
and network. It orders all acts, cuts an act by a crash after or inside a write, makes reads of stored parts fail,
reads or controls up to f = T - 1 places of a committee, and makes up to g = N - T faulty, where a read before the
first file on the committee is a fault. It holds files back, and picks each word of an application within the duties.
Applications keep each "must" of section 9: a file on the source committee, T' words before a machine with no new
place takes a file, no word from below the held file. Each piece of advice is a word of a case. Numbers are ideal
(each target above all before it) but under the word "numbers", where each application keeps its own, as in step 5.

Claims, for an honest key. LOSS: a share that a sound place echoed is gone, and no committee with a file at or above
the highest that a clean machine stored has T sound places with true shares of one name and their keys. LOST: no
committee has them. STALE: a machine has stored a file and finished step 3, and keeps a secret of an unexposed lower
place that took part in a run on the key. GONE: a place that counts as ended holds a secret. FROZEN: no T sound places
can move the key in use to fresh places, with files that machines with a sound share keep or that marks can sign.
LINES: files on two committees of one order. The next four show where a secret or a number stays. NAMES: files on
two names of one committee. HOLLOW: a file on the top committee names a sharing that fewer than T sound places hold,
which the theorem bars only where g bounds the faults for this name. PINNED: a cut share of a key generation bars
both step 3 and the clearing. MISTOLD: an application keeps the true number with another hash.

Rules S0 to S2 and K1 to K4 are those of proofs/moulin-unaided-erasure.md. All cases take S0 as given. S1, S2 and K3
hold unless a word no-S1, no-S2 or no-K3 drops one, and K1, K2 and K4 hold only under their word. K2 brings K1 and
the bound 2g < N, and K4 is played as no telling and no top number. A step 3 that passes over a place under S1 has
finished for the memory alone, and one whose file fails under S2 has not finished.

Left out: keys listed in two committees, the flag on keys, the tag on a mark and its erasure, lists that fail, a run
that leaves several names (two runs cover it), restored disks, release of a machine, a reader that disturbs the runs
of an honest coordinator, the count of small steps below the top number, clocks, and whether the words that a rule
waits for ever come.

A case is: committees, caps on faults, cut acts, failed reads and runs (99: none), then words. F2:012 is a committee
of threshold 2 on machines 0 to 2 with its key and file, G generates a key, M is a target. In a schedule h3 is a
machine, k1 a committee and k1b its second run or name. Steps that only add options are taken at once, so a printed
schedule is a shortest one with these steps in place, and the word "plain" turns this off.
"""
import subprocess
import sys
import tempfile
from multiprocessing.pool import ThreadPool

SHOULD = "readback end-given-up seen-file verifier-file"
SPECIFIED = [  # whole searches: the claims that break, and no other
    ("F2:01,M2:23 99 99 0 2", "NAMES HOLLOW"),
    ("F2:01,M2:01 99 99 2 1 late-join damage files-rot", ""),
    ("F2:012,M2:345 99 0 0 1 damage", ""),
    ("F2:012,M2:345 99 1 1 1", ""),
    ("F2:012,M2:012 99 0 0 1 late-join", ""),
    ("F2:012,M2:012 99 1 2 1", ""),
    ("F3:012,M2:345 99 1 1 1", ""),
    ("F3:0123,M3:4567 99 0 0 1", ""),
    ("F2:01,M3:23456 99 0 0 1", ""),
    ("F2:01,M2:234 99 0 0 1 sound-from-mark damage", ""),
    ("F2:01,M2:234 99 0 0 2", "NAMES HOLLOW"),
    ("F2:01,M2:234 1 0 0 2 name-b-rots", "NAMES HOLLOW"),
    ("F2:01,M2:23,M2:456 99 0 0 1", ""),
    ("F2:012,M2:345,M2:678 1 0 0 1", ""),
    ("F2:01,M2:23,M2:45 99 1 0 1 late-falls", ""),
    ("F2:01,M2:23,M2:45 0 1 0 1 late-join", ""),
    ("F2:01,M2:23,M2:45 0 0 1 1 late-join", ""),
    ("F2:01,M2:01,M2:01,M2:01 99 1 0 1", ""),
    ("F2:01,F2:01,M2:01,M2:01 99 1 2 1", ""),
    ("F2:01,M2:23 1 1 2 2 own-key", "NAMES HOLLOW"),
    ("G2:01,M2:23 99 1 0 2", "NAMES HOLLOW PINNED"),
    ("G2:01,M2:01 99 1 1 2", "NAMES HOLLOW PINNED"),
    ("G2:012,M2:345 99 0 0 1 verifier-file", ""),
    ("G2:012 99 1 0 2", "FROZEN PINNED"),
    ("F2:012,M2:345 99 0 0 1 files-rot", "FROZEN"),
    ("F2:012,M2:012 99 1 1 1 files-rot", "FROZEN"),
    ("F2:012,M3:0134 99 0 0 1 files-rot", "FROZEN"),
    ("F2:012,M2:012 99 1 0 1 damage lose-place late-join", "FROZEN"),
    ("F2:012,M2:034 99 0 0 1", "FROZEN"),
    ("F2:012,M2:012,M2:012 99 0 0 1", "FROZEN"),
    ("F2:01,M2:2345 99 0 0 1", "FROZEN"),
    ("F2:01,M2:23 99 0 0 1 numbers late-falls", ""),
    ("F2:01,M2:234 99 0 0 1 numbers late-falls", "FROZEN"),
    ("F2:01,M2:23,M2:45 0 0 0 1 numbers late-falls", "FROZEN"),
    ("F2:01,M2:23,M2:01,M2:23 0 0 0 1 numbers tell-first", "LINES"),
]
BREAKS = [  # a schedule under the specification; words under which it stands; words that each bar it
    ("the files of the new machines fail for good", "F2:012,M2:345 99 0 0 1 files-rot", "FROZEN", [SHOULD], ["K1"]),
    ("N' = 2T'", "F2:01,M2:2345 99 0 0 1", "FROZEN", [SHOULD, "K1"], ["more-words", "g-below-half"]),
    ("N' > 2T'", "F2:01,M2:23456 99 0 0 1 g-below-half", "FROZEN", [SHOULD, "K1"], ["K2", "g-below-t"]),
    ("reports on a first committee", "G2:01234 99 0 0 1 verifier-file g-below-half", "FROZEN", [], ["K2", "g-below-t"]),
    ("a key in use with no file", "G2:012 99 0 0 1", "FROZEN", [], ["verifier-file", "K2"]),
    ("a shared machine whose file fails for good", "F2:012,M3:0134 1 0 0 1 files-rot", "FROZEN", [SHOULD], ["K1"]),
    ("a machine in both committees", "F2:012,M2:034 99 0 0 1", "FROZEN", [SHOULD, "K1"], ["K2"]),
    ("two targets on the old machines", "F2:012,M2:012,M2:012 99 0 0 1", "FROZEN", [SHOULD, "K1"], ["K2"]),
    ("one such target, one old place lost", "F2:012,M2:012 99 0 0 1 lose-place", "FROZEN", [SHOULD], ["K2"]),
    ("the top number, one cheater", "F2:01,M2:234 1 0 0 1 numbers late-falls", "FROZEN", [SHOULD], ["K4", "step-on-telling"]),
    ("the top number, no fault", "F2:01,M2:23,M2:45 0 0 0 1 numbers late-falls tell-first", "FROZEN",
     [SHOULD, "own-floor", "K2"], ["K4", "step-on-telling"]),
    ("equal orders, no fault", "F2:01,M2:23,M2:01,M2:23 0 0 0 1 numbers tell-first", "LINES", [], ["tie-break", "no-low-words"]),
]
DROPS = [  # a rule, and a schedule without it; words under which it stands; words that bar it as the rule does
    ("S1", "the key hash fails", "F2:01,M2:23,M2:45 0 0 1 1 parts-fail", "STALE", [SHOULD], []),
    ("S1", "share and key hash fail", "F2:01,M2:23 0 0 2 1 parts-fail", "STALE", [SHOULD], []),
    ("S2", "the same file again, cut", "F2:012,M2:345 99 1 0 1", "FROZEN", [SHOULD], ["K1"]),
    ("S2", "the file fails at a start", "F2:01,M2:23 0 1 1 1 files-fail", "STALE", [SHOULD], []),
    ("S2", "the file fails at C1", "F2:01,M2:23,M2:45 0 0 1 1 files-fail late-join", "STALE", [], ["end-given-up"]),
    ("S2", "the file is cut, a target was not told", "F2:01,M2:23,M2:45 0 1 0 1 late-join untold", "STALE", [], []),
    ("K3", "a second name after a read", "F2:01,M2:234 2 0 0 2", "FROZEN", [SHOULD, "K2", "refuse-low-source"], []),
    ("K3", "a second name fails for good", "F2:01,M2:234 0 0 0 2 name-b-rots", "FROZEN", [SHOULD, "K2"], []),
]
READINGS = [  # readings that break the claim, which holds with one word less or with the last word
    ("C1: a key hash that fails counts as absent", "F2:01,M2:23 0 0 3 2 own-key", "LOST", "no-S1 fail-as-absent", None),
    ("step 3: an order that fails counts as lower", "F2:012 0 0 4 1", "LOST", "no-S1 missing-order-low", None),
    ("ended: no keys after a start", "F2:01,M2:23 99 1 0 1", "GONE", "ended-by-keys", "coin-first"),
    ("ended: told, and below the held file", "F2:01,M2:23,M2:45 0 0 0 1 late-join", "GONE", "ended-by-file", "bind-at-telling"),
    ("g only where the first file leads", "F2:01,M2:23,M2:456 3 0 0 1", "FROZEN", "lead-only", None),
    ("no g for a target that was given up", "F2:01,M2:23,M2:45 1 0 0 1", "LOST", "given-up-free", None),
    ("K2 takes away the guard on numbers", "F2:01,M2:23 0 0 0 1 numbers late-falls", "FROZEN", "K2", "K4"),
    ("a part that fails stops step 3", "F2:01,M2:01 0 1 0 1", "FROZEN", "stop-on-fail", None),
]
LIMITS = [  # further limits
    ("one false answer keeps the old number", "F2:012,M2:34,M2:01,M2:34 0 0 0 1 numbers tell-first no-low-words one-cheater", "LINES"),
    ("one false answer brings another hash", "F2:012,M2:01,M2:01 1 0 0 1 numbers", "MISTOLD"),
    ("cleared places fall and report a key", "G2:01 0 0 0 1 late-falls", "FROZEN"),
]
RULES = [  # with K1 and K2
    ("F2:01,M2:01 99 99 2 1 late-join damage files-rot", ""),
    ("F2:012,M2:345 99 1 1 1", ""),
    ("F2:012,M2:034 99 1 0 1 lose-place", ""),
    ("F2:012,M2:012 99 1 1 1 files-rot", ""),
    ("F2:012,M2:012 99 1 0 1 damage lose-place late-join", ""),
    ("F3:012,M2:345 99 1 1 1", ""),
    ("F2:01,M3:23456 99 0 0 1", ""),
    ("G2:012,M2:012 99 1 0 1", "PINNED"),
    ("F2:012,M3:0134 99 0 0 1 files-rot", ""),
    ("F2:01,M2:2345 99 1 1 1", ""),
    ("F2:01,M2:23456 99 0 0 1", ""),
    ("F3:0123,M3:4567 99 0 0 1", ""),
    ("F2:01,M2:234 99 0 0 2", "NAMES HOLLOW"),
    ("F2:01,M2:234 99 0 0 2 sound-from-mark", "NAMES HOLLOW"),
    ("F2:01,M2:234 1 0 0 2 name-b-rots", "NAMES HOLLOW"),
    ("F2:01,M2:23 1 1 2 2 own-key", "NAMES HOLLOW"),
    ("G2:012,M2:345 99 0 0 1", ""),
    ("G2:0123,M2:45 2 0 0 1", ""),
    ("G2:01,M2:01 99 1 1 2", "NAMES HOLLOW PINNED"),
    ("F2:01,M2:23,M2:45 99 1 0 1 late-falls", ""),
    ("F2:01,M2:23,M2:45 0 1 0 1 late-join untold", ""),
    ("F2:012,M2:012,M2:012 99 0 0 1", ""),
    ("F2:012,M2:034,M2:012 1 0 0 1", ""),
    ("F2:01,F2:01,M2:01,M2:01 99 1 2 1", ""),
    ("F2:01,M2:01,M2:01,M2:01 99 1 0 1", ""),
    ("F2:012,M2:345 99 0 0 1 numbers late-falls K4", ""),
    ("F2:01,M2:23,M2:45 99 0 0 1 numbers late-falls K4", ""),
    ("F2:01,M2:23,M2:01,M2:23 0 0 0 1 numbers late-falls K4", "LINES"),
    ("F2:01,M2:23,M2:01,M2:23 0 0 0 1 numbers late-falls K4 tie-break", "HOLLOW"),
]
CONTROLS = [  # a case, the claim, and the clause, duty or premise that is dropped or split
    ("F2:012,M2:345 1 0 0 1", "LOST", "no-mark"),
    ("F2:012,M2:345 1 0 0 1", "LOST", "echo-first"),
    ("F2:012,M2:345 0 0 0 1", "LOST", "old-sign"),
    ("F2:01,M2:234 1 0 0 1", "LOST", "planted-mark"),
    ("F2:01,M2:234 1 0 0 2", "HOLLOW", "mark-no-name"),
    ("F2:01,M2:234 1 0 0 2", "LOST", "store-replaces"),
    ("F2:01,M2:23 0 0 0 1", "LOSS", "any-order"),
    ("F2:01,F2:01,M2:23 0 0 0 1", "LOST", "any-key"),
    ("F2:01,M2:23,M2:23 0 0 1 1 no-order-rule", "LOST", "equal-erases"),
    ("F2:01,M2:23,M2:23 0 0 0 1", "LINES", "no-order-rule"),
    ("G2:01,M2:23 0 0 0 2", "LOST", "gen-no-retest"),
    ("F2:01,M2:23,M2:45 0 0 0 1", "LOST", "clear-untested"),
    ("F2:01,M2:23 0 0 0 1", "LOST", "split-clear"),
    ("F2:01,M2:23 0 0 0 1", "GONE", "clear-keeps-sessions"),
    ("F2:01,M2:234 1 0 0 1 clear-keeps-sessions", "LOST", "store-no-keys"),
    ("F2:01,M2:23 0 0 0 1 clear-keeps-sessions batch-no-keys", "FROZEN", "store-no-keys"),
    ("F2:01,M2:23 0 1 0 1 ended-by-keys coin-first", "GONE", "clear-keys-first"),
    ("F2:01,M2:23 0 1 0 1 ended-by-keys coin-first", "GONE", "file-after-erase"),
    ("F2:01,M2:23,M2:45 0 0 0 1", "STALE", "keep-sessions"),
    ("F2:01,M2:23 0 0 0 1", "STALE", "keep-batches"),
    ("G2:01,M2:23 0 0 0 2", "STALE", "keep-other-gen"),
    ("F2:01,M2:23 0 0 0 1", "STALE", "keep-seed"),
    ("F2:01,M2:23 0 0 0 1", "STALE", "keep-coin"),
    ("F2:01,M2:23 0 1 0 1", "STALE", "no-repeat"),
    ("F2:01,M2:23 0 1 0 1", "STALE", "hashes-first"),
    ("F2:01,M2:23 0 1 0 1 shares-first", "STALE", "by-share"),
    ("F2:012,M2:345 1 0 0 1 damage", "STALE", "by-share"),
    ("G2:012,M2:345 1 0 0 1 damage", "STALE", "no-hash-at-store"),
    ("F2:01,M2:23,M2:45 0 0 0 1", "STALE", "no-key-hash"),
    ("F2:01,M2:23,M2:45 0 0 0 1", "STALE", "record-at-store"),
    ("F2:01,M2:23,M2:45 0 0 0 1 shares-only", "STALE", "drop-unless-share"),
    ("F2:01,M2:23,M2:45 0 0 1 1 parts-fail shares-only no-S1", "STALE", "store-no-floor"),
    ("G2:012,M2:012 0 0 0 1 no-source-file shares-only", "STALE", "store-no-floor"),
    ("F2:01,M2:23,M2:45 0 0 0 1 late-join", "STALE", "drop-file"),
    ("F2:01,M2:23,M2:45 0 0 0 1 late-join", "STALE", "lower-replaces"),
    ("F2:01,M2:23,M2:45 0 0 0 1 late-join", "STALE", "c1-no-floor"),
    ("F2:01,M2:23,M2:45 0 0 0 1 late-join", "STALE", "split-c1"),
    ("F2:01,M2:23,M2:45 0 0 0 1", "STALE", "split-store"),
    ("F2:01,M2:23,M2:45 0 0 0 1 late-join", "STALE", "split-take"),
    ("G2:012,M2:012 0 0 0 1", "STALE", "no-source-file"),
    ("F2:01,M2:01 0 0 0 1 numbers", "FROZEN", "no-source-file"),
    ("F2:012,M2:345 1 0 0 1", "FROZEN", "no-words"),
    ("F2:01,M2:23 0 0 0 1 numbers late-falls", "FROZEN", "no-low-words"),
    ("F2:01,M2:23 0 0 0 1 numbers", "FROZEN", "no-step-bound"),
    ("F2:012,M2:345 1 0 0 1", "FROZEN", "deal-needs-mark"),
    ("F2:01,M2:234 2 0 0 1", "LOST", "early-read-sound"),
    ("F2:01,M2:234 2 0 0 1", "LOST", "over-g"),
]
SPARE = [  # a clause dropped alone, where another one covers it
    ("F2:01,M2:23,M2:45 0 0 0 1 late-join keep-consents", ""),
    ("F2:01,M2:23,M2:45 1 1 0 1 shares-first", ""),
    ("F2:01,M2:23,M2:45 1 1 0 1 by-hash", ""),
    ("F2:01,M2:23,M2:45 1 1 0 1 store-no-keys", ""),
    ("F2:01,M2:23 1 0 0 2 own-key any-key-file", "NAMES HOLLOW"),
    ("G2:01,M2:23 99 1 0 1 hash-after-share", "PINNED"),
    ("G2:01,M2:23 0 0 0 2 late-join gen-no-test", "NAMES"),
    ("G2:012,M2:012 99 0 0 1 verifier-file no-source-file seen-file", ""),
]
PLAIN = [  # the reductions of the search are off, and the verdicts stay
    ("F2:01,M2:23 99 1 1 1", ""),
    ("F2:01,M2:23 99 1 1 1 no-S1 no-S2", "STALE"),
    ("F2:01,M2:01 99 1 0 2", "NAMES HOLLOW"),
    ("F2:01,M2:234 99 0 0 1", ""),
    ("F2:012,M2:012 99 0 0 1", ""),
    ("F2:01,M2:01,M2:01 99 0 0 1", ""),
    ("G2:01,M2:01 99 1 0 1 verifier-file", "PINNED"),
    ("F2:01,M2:23 99 1 2 1 K2", ""),
    ("F2:012,M2:034 2 0 0 1 K2", ""),
]

jobs = []  # (heading, case, the claims that must break, whether to print schedules)


def one(title, case, claim, broken, show):
    jobs.append((title, f"{case} only:{claim}", claim if broken else "", show))


jobs += [("The specification" if i == 0 else None, c, b, "new") for i, (c, b) in enumerate(SPECIFIED)]
for title, case, claim, stands, bars in BREAKS:
    one(f"Break: {title}", case, claim, True, True)
    for w in stands:
        one(None, f"{case} {w}", claim, True, False)
    for w in bars:
        one(None, f"{case} {w}", claim, False, False)
for rule, title, case, claim, stands, bars in DROPS:
    one(f"Without {rule}: {title}", f"{case} no-{rule}", claim, True, True)
    for w in stands:
        one(None, f"{case} no-{rule} {w}", claim, True, False)
    one(None, case, claim, False, False)
    for w in bars:
        one(None, f"{case} no-{rule} {w}", claim, False, False)
for title, case, claim, word, bar in READINGS:
    one(f"Reading: {title}", f"{case} {word}", claim, True, True)
    for w in word.split():
        one(None, " ".join([case] + [x for x in word.split() if x != w]), claim, False, False)
    if bar:
        one(None, f"{case} {word} {bar}", claim, False, False)
for title, case, claim in LIMITS:
    one(f"Limit: {title}", case, claim, True, True)
jobs += [("With K1 and K2" if i == 0 else None, f"{c} K2", b, False) for i, (c, b) in enumerate(RULES)]
for i, (case, claim, word) in enumerate(CONTROLS):
    one("Controls, each beside its case with the clause in place" if i == 0 else None, f"{case} {word}", claim, True, True)
    one(None, case, claim, False, False)
jobs += [("Dropped alone, with no claim lost" if i == 0 else None, c, b, False) for i, (c, b) in enumerate(SPARE)]
jobs += [("With and without reductions" if i == 0 else None, c + w, b, False)
         for i, (c, b, w) in enumerate((c, b, w) for c, b in PLAIN for w in ("", " plain"))]

with tempfile.TemporaryDirectory() as folder:
    subprocess.run(["cc", "-O3", "-o", folder + "/search", "_erasure-unaided.c"], check=True)
    cases = list(dict.fromkeys(case for _, case, _, _ in jobs))
    run = lambda c: subprocess.run([folder + "/search", *c.split()], capture_output=True, text=True).stdout.splitlines()
    got = dict(zip(cases, ThreadPool(4).map(run, cases, 1)))
bad, seen, said = 0, set(), set()
for title, case, want, show in jobs:
    if title:
        print(f"\n{title}" if said else title)
    if case in said:
        continue
    said.add(case)
    count, verdicts = got[case][0].split(": ")
    words = verdicts.split()
    broken = [a for a, b in zip(words[::2], words[1::2]) if b == "broken"]
    kept = [a for a, b in zip(words[::2], words[1::2]) if b == "kept"]
    ok = broken == want.split() and len(broken) + len(kept) == len(words) // 2
    bad += not ok
    rest = kept[0] if len(words) == 2 and kept else "the others" if broken else "all"
    text = "; ".join([f"{' '.join(broken)} broken"] * bool(broken) + [f"{rest} kept"] * bool(kept))
    print(f"{case}: {count}, {text}" + ("" if ok else f"  WRONG, wanted broken: {want or 'none'}"))
    for line in got[case][1:]:
        claim = line.split(":")[0].strip()
        if show is True or not ok or (show == "new" and claim in ("NAMES", "HOLLOW", "PINNED") and claim not in seen):
            print(line)
            seen.add(claim)
sys.exit(bad > 0)
