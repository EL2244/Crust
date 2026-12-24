#!/usr/bin/env python3
"""Exhaustive search of the rule on key files.

Run: python3 key-files.py [large]

It needs a C compiler and takes about ten minutes. The model is _key-files.c, whose first lines explain a case.
Exit code 0 if the rule is kept in each case, each control fails as wanted, each control's case is kept
once the rule is whole again, the cases of COVERED and OPTIONS end as wanted, and each control but those of
OUTSIDE also fails where dealers wait for new places and a begin closes a record that is due. The cases of "large" take
about twenty minutes and 6 GB.

LOST: fewer than T sound places hold any one sharing of a key that has a file. In a control no open place can
still store it. FROZEN: they hold but cannot deal.
STALE: an idle host that was handed a file keeps a secret of a lower place. ORPHAN: that place stores another key.
STUCK: a host whose file went bad cannot erase by its own steps.
UNDEAD: a place that was reported gone holds a secret. TWO-KEYS, TWO-NAMES, TWO-LINES: claim 1 or 4 fails.
NOT-WHOLE: a sound place of a committee with a file lacks the sharing before its host took a higher file.
NOT-BOUND: a place holds values of a key with a file, and its head does not name this key.
In a trace, h3 is a host, K1 a committee and K1b its second run.
"""
import subprocess
import sys
import tempfile
from multiprocessing.pool import ThreadPool

RULE = [  # T, f, over, faults, runs, grain, committees, settings
    "2 1 0 99 1 2 G012,M345 one-approval",
    "2 1 0 99 2 1 G012,M345 one-approval",
    "2 1 0 99 2 1 F012,M345 marks one-approval",
    "2 1 0 99 1 2 G01,M01,M01 one-approval",
    "2 1 0 99 1 0 F012,M345,M678 equal-numbers one-approval",
    "2 1 0 1 1 1 F012,M012,M012 equal-numbers one-approval",
    "2 1 0 1 1 0 F012,M345,M012 late-births equal-numbers one-approval",
    "2 1 0 1 1 0 F012,F012,M012,M012 one-approval",
    "2 1 0 1 1 1 F012,G012,M012 one-approval",
    "2 1 0 99 1 1 F012,M345 source-file publish-first marks",
    "3 2 0 99 1 2 F0123,M4567 one-approval",
    "3 1 0 99 1 1 G0123,M4567 one-approval",
    "3 2 0 99 1 0 F01234,M56789 one-approval",
    "2 1 0 1 2 1 G012,M345 all-join one-approval",
    "2 1 0 1 1 0 F01,M01,M23,M23 equal-numbers late-births one-approval",
    "2 1 0 99 2 1 D012,M345 one-approval",
    "2 1 2 99 1 1 G01,M01,M01 one-approval many-faults",
    "3 2 3 99 1 1 F0123,M4567 one-approval many-faults",
    "2 1 2 2 1 0 F012,M345,M012 equal-numbers one-approval many-faults",
    "2 1 2 99 2 0 G01,M23 one-approval many-faults",
    "2 1 0 99 1 2 F012,M345 additions one-approval",
    "2 1 0 99 1 1 G012,M345 failed-writes marks one-approval",
    "2 1 0 1 2 1 F012,M345 failed-writes marks one-approval",
    "2 1 0 99 1 2 G01,M01,M01 failed-writes one-approval",
    "2 1 0 2 1 1 F01,M01,M01 bad-files late-births one-approval",
    "2 1 0 99 1 2 F01,M01 bad-files failed-writes additions one-approval",
    "2 1 0 2 2 0 D012,M345 dealer-word one-approval",
    "2 0 0 99 1 0 F012,M012,M012 dead-targets equal-numbers",
    "2 0 0 99 1 1 F012,M345 dead-targets source-file publish-first marks",
    "2 0 0 99 1 0 F01,M23,M01 dead-targets late-births equal-numbers",
    "2 0 0 99 1 0 F01,M23 dead-targets failed-writes bad-files additions marks",
    "3 0 0 99 1 0 F0123,M4567 dead-targets",
]
LARGE = [
    "2 1 0 99 1 1 F012,M345,M678 one-approval",
    "2 1 0 99 1 0 F012,M012,M012 equal-numbers one-approval",
    "2 1 0 2 1 0 F012,M345,M012 late-births equal-numbers one-approval",
    "2 1 0 1 1 0 F012,M012,M012,M012 one-approval",
    "2 1 0 2 1 0 F012,F012,M012,M012 one-approval",
    "2 1 0 99 2 1 G01,M01,M01 one-approval",
    "2 1 0 0 2 0 G012,M345,M012 one-approval",
    "2 1 0 99 2 2 F012,M345 marks one-approval",
    "2 1 0 1 1 0 F012,M345,M345 source-file publish-first marks",
    "3 1 0 99 1 0 F0123,M4567,M0123 one-approval",
    "3 2 0 99 2 0 G0123,M4567 one-approval",
    "3 2 0 99 2 0 G01234,M567 one-approval",
    "2 1 0 99 1 0 F01,M01,M23,M23 equal-numbers late-births one-approval",
]
CONTROLS = [  # a case with one part of the rule taken out, or two where COVERED shows that one is too few, and what must follow
    ("2 1 0 1 1 0 F012,M345 no-mark", "LOST"),
    ("2 1 0 1 1 0 F012,M345 echo-first", "LOST"),
    ("2 1 0 1 2 0 F012,M345 echo-without-name", "LOST"),
    ("2 1 0 0 1 0 F012,M345 old-places-approve", "LOST"),
    ("2 1 0 1 2 0 F012,M345 store-twice", "LOST"),
    ("2 1 0 0 1 0 F012,M345,M678 any-order-erases", "LOST"),
    ("2 1 0 0 1 0 F012,F012,M345 any-key-erases", "LOST"),
    ("2 1 0 0 1 0 F012,M345,M345 equal-numbers equal-erases", "LOST"),
    ("2 1 0 0 1 0 F012,M345,M345 equal-numbers all-files no-tie-break", "TWO-LINES"),
    ("2 1 0 0 1 0 F01,M01,M01,M01 all-files siblings-only", "TWO-LINES"),
    ("2 1 0 0 1 0 F01,M01,M01,M01 all-files siblings-only source-file", "TWO-LINES"),
    ("2 1 0 1 1 0 F012,M345 give-up-stored marks", "LOST"),
    ("2 1 0 0 1 0 F012,M345 give-up-keys-only all-join", "UNDEAD"),
    ("2 1 0 0 1 0 F012,M345 give-up-keys-only store-without-test all-join", "FROZEN"),
    ("2 1 0 0 1 2 F01,M23,M01 store-without-test", "STALE"),
    ("2 1 0 1 1 2 F012,M345 store-without-test wipe-without-test", "LOST"),
    ("2 1 0 0 1 0 F012,M345,M012 bind-at-begin", "STALE"),
    ("2 1 0 0 1 0 F012,M345,M012 bind-at-store all-join", "STALE"),
    ("2 1 0 0 2 0 G012,M345 bind-generation-early store-any-key all-join", "ORPHAN"),
    ("2 1 0 0 1 0 G012,M345 no-first-file all-join", "STALE"),
    ("2 1 0 0 2 0 G012,M345 no-first-file all-join", "ORPHAN"),
    ("2 1 0 0 1 0 G012,M345 mark-among-members", "STALE"),
    ("2 1 0 0 2 0 F01,G01,M01 reuse-committee all-join", "ORPHAN"),
    ("2 1 0 0 2 0 G012,M345 end-this-key-only all-join", "STALE"),
    ("2 1 0 0 2 0 G012,M345 end-this-key-only store-without-test all-join", "TWO-KEYS"),
    ("2 1 0 1 1 2 F012,M345 word-before-share echo-without-body", "LOST"),
    ("2 1 0 0 1 2 F012,M345 share-first", "UNDEAD"),
    ("2 1 0 1 1 2 F012,M345 share-first", "LOST"),
    ("2 1 0 0 1 2 F012,M345 share-first find-by-share", "STALE"),
    ("2 1 0 0 1 1 F012,M345 no-repeat-at-start", "STALE"),
    ("2 1 0 1 1 0 F012,M345 find-by-share", "STALE"),
    ("2 1 0 0 1 2 F012,M345 begin-when-closed", "UNDEAD"),
    ("2 1 0 0 1 0 F012,M345,M012 late-births no-floor-at-birth", "STALE"),
    ("2 1 0 0 1 0 F012,M345,M012 late-births equal-numbers birth-at-equal-number", "STALE"),
    ("2 1 0 0 1 0 F012,M345,M012 late-births drop-without-place", "STALE"),
    ("2 1 0 0 1 0 F01,F01,M23,M01 deal-to-other-key", "STALE"),
    ("2 1 0 0 1 0 F012,M345,M012 late-births birth-in-two-steps", "STALE"),
    ("2 1 0 0 1 2 F012,M345 begin-in-two-steps", "UNDEAD"),
    ("2 1 0 0 1 2 F01,M23,M01 mark-in-two-steps marks", "STALE"),
    ("2 1 0 1 1 0 F012,M345 give-up-in-two-steps", "LOST"),
    ("2 1 0 0 1 1 F012,M345 take-in-two-steps", "STALE"),
    ("2 1 0 1 1 0 F012,M345 late-births retire-in-two-steps", "LOST"),
    ("2 1 0 1 1 0 F012,M345 deal-needs-mark marks", "FROZEN"),
    ("2 1 0 1 1 0 F012,M345 source-file marks", "FROZEN"),
    ("2 1 0 2 1 0 F012,M3456 marks mark-on-damage", "LOST"),
    ("2 1 0 0 1 2 F012,M345 sessions-survive-start", "UNDEAD"),
    ("2 1 0 1 1 0 F012,M345 head-lost-unseen", "UNDEAD"),
    ("2 1 0 0 1 0 F01,M23,M01,M01 late-births file-write-cut", "STALE"),
    ("2 1 0 0 1 0 F012,M345,M678 order-by-low-byte", "LOST"),
    ("2 1 0 0 1 0 F012,M345,M678 low-byte-everywhere", "STALE"),
    ("2 1 0 0 2 0 D0123 dealer-marks", "TWO-NAMES"),
    ("2 1 0 0 1 0 D012,M345 dealer-marks dealer-key-unnamed", "STALE"),
    ("2 1 0 1 1 0 D012,M345 dealer-word dealer-deals-later", "LOST"),
    ("2 1 0 0 1 0 F012,M345 additions additions-in-check", "LOST"),
    ("2 1 0 0 1 0 F012,M345 additions additions-outside-body", "STALE"),
    ("2 1 0 1 1 0 F012,M345 failed-writes marks no-rewrite-at-start", "LOST"),
    ("2 1 0 1 1 0 F012,M345 failed-writes marks late-read-serves", "LOST"),
    ("2 1 0 0 1 0 F012,M345 failed-writes rewrite-untested", "LOST"),
    ("2 1 0 1 1 0 F01,M23,M01 late-births bad-files passing-files take-while-bad", "STALE"),
    ("2 1 0 1 1 0 F01,M01 bad-files bad-file-stays", "STUCK"),
    ("2 1 0 0 1 0 F012,M345 claims-count", "FROZEN"),
    ("2 0 0 99 1 0 F012,M345 dead-targets hand-untested", "LOST"),
    ("2 0 0 99 1 0 F012,M345 dead-targets ask-below-last-only", "LOST"),
    ("2 0 0 99 1 0 F012,M345 dead-targets said-to-stand", "LOST"),
    ("2 0 0 99 1 0 F012,M345,M012 dead-targets birth-takes-highest", "LOST"),
    ("2 0 0 99 1 0 F012,M345 dead-targets failed-writes ask-skips-failed-heads", "LOST"),
    ("2 0 0 99 1 0 F012,M345 dead-targets old-answers", "LOST"),
    ("2 1 0 99 1 0 F012,M345 dead-targets", "LOST"),
    ("2 1 0 1 1 0 F012,M345 marks echoes-on-bad-read", "LOST"),
    ("2 1 0 0 1 1 F012,M345 read-at-take", "STALE"),
    ("2 1 0 0 1 0 F012,M345 additions failed-writes wipe-what-reads", "STALE"),
    ("2 1 0 0 1 2 F012,M345 failed-writes wipe-what-reads", "UNDEAD"),
    ("2 1 0 0 1 2 F01,M01,M01 failed-writes space-without-head", "LOST"),
    ("2 1 0 0 1 0 F012,M345 acts-during-start", "LOST"),
    ("2 1 0 0 1 0 F01,M23,M01 late-births acts-during-start", "STALE"),
    ("2 1 0 2 1 0 F012,M345 early-read-is-sound", "LOST"),
    ("2 1 1 2 1 0 F012,M345", "LOST"),
    ("2 2 0 2 1 0 F0123,M4567", "LOST"),
    ("2 1 0 1 1 0 F012,M345 theft-is-free", "LOST"),
    ("2 1 0 1 1 0 F012,M345 no-mark", "NOT-WHOLE"),
    ("2 1 0 0 1 0 F012,M345,M012 bind-at-store all-join", "NOT-BOUND"),
]
LIVE = "only:STALE,ORPHAN,UNDEAD"
COVERED = [  # one part taken out, where another test or a premise still bars the result named
    "2 1 0 99 1 2 F012,M345 store-without-test only:LOST",
    "2 1 0 99 1 0 F012,M345 give-up-keys-only all-join only:FROZEN",
    "2 1 0 0 2 0 G012,M345 end-this-key-only all-join only:TWO-KEYS",
    "2 1 0 1 2 0 G012,M345 bind-generation-early all-join " + LIVE,
    "2 1 0 0 2 0 G012,M345 store-any-key all-join",
    "2 1 0 99 1 2 F012,M345 word-before-share only:LOST",
    "2 1 0 0 1 2 F012,M345 share-first only:STALE",
    "2 1 0 1 1 0 F012,M345,M678 low-byte-everywhere only:LOST",
    "2 1 0 0 1 0 F012,M345 give-up-stored marks only:LOST",
    "2 1 0 1 1 0 D012,M345 dealer-key-unnamed " + LIVE,
    "2 1 0 1 1 0 D012,M345 dealer-marks " + LIVE,
    "2 1 0 1 1 0 D012,M345 dealer-deals-later only:LOST",
    "2 1 0 0 1 0 G012,M345 mark-among-members all-join",
    "2 1 0 0 1 0 F012,M345,M012 late-births no-floor-at-birth all-join due-test",
    "2 1 0 0 1 0 F012,M345,M012 late-births equal-numbers birth-at-equal-number all-join due-test",
    "2 1 0 0 1 0 F012,M345,M012 late-births birth-in-two-steps all-join due-test",
]
OUTSIDE = ["mark-among-members", "no-floor-at-birth", "birth-at-equal-number", "birth-in-two-steps"]
OPTIONS = [  # outside the rule: a log that cancels, bars on marks, and a lasting key whose read counts
    ("2 1 0 99 2 0 F012,M345 log marks", "kept"),
    ("2 1 0 99 1 1 F012,M345 log marks one-approval", "kept"),
    ("2 1 0 0 1 0 F012,M345 log marks cancel-after-file", "LOST"),
    ("2 1 0 99 2 0 F012,M345 bars marks", "kept"),
    ("2 1 0 99 1 0 F012,M3456 bars marks", "kept"),
    ("3 2 0 99 1 0 F0123,M4567 bars marks", "kept"),
    ("2 1 0 99 1 0 F012,M3456 bars marks one-approval", "LOST"),
    ("2 1 0 2 1 0 F012,M345 bars marks one-bar-short", "LOST"),
    ("2 1 0 2 1 0 F012,M345 bars marks lost-counts-as-bar", "LOST"),
    ("2 1 0 2 1 0 F012,M345 bars marks note-before-closed", "LOST"),
    ("2 1 0 2 1 0 F012,M345 bars marks barred-does-not-serve", "FROZEN"),
    ("2 1 0 99 1 0 F012,M345 lasting-keys marks", "kept"),
]

SETTINGS = {"source-file", "publish-first", "all-join", "late-births", "marks", "equal-numbers", "one-approval", "many-faults",
            "additions", "failed-writes", "bad-files", "passing-files", "dead-targets", "dealer-word", "all-files"}


def restored(case):
    """The same case under the whole rule and within the bounds."""
    t, f, _, *rest = case.split()
    kept = [w for w in rest[4:] if w in SETTINGS]
    kept += [w for w in ("publish-first", "marks") if "source-file" in kept and w not in kept]
    most = 0 if "dead-targets" in kept else int(t) - 1  # with false answers (D2) shows less than T whole records
    return " ".join([t, str(min(int(f), most)), "0", *rest[:4], *kept])


def aimed(case, want):
    """A case that must fail is searched for its result alone, and a loss must be final."""
    return (case if want == "kept" else case + " final" * (want == "LOST") + " only:" + want), want


twins = [c for c in dict.fromkeys(restored(c) for c, _ in CONTROLS) if c not in RULE]
cases = [(c, "kept") for c in RULE + twins] + [aimed(*c) for c in CONTROLS] + [(c, "kept") for c in COVERED] + [aimed(*c) for c in OPTIONS]
if sys.argv[1:] == ["large"]:
    cases = [(c, "kept") for c in LARGE]
with tempfile.TemporaryDirectory() as folder:
    subprocess.run(["cc", "-O3", "-o", folder + "/search", "_key-files.c"], check=True)
    run = lambda c: subprocess.run([folder + "/search", *c[0].split()], capture_output=True, text=True).stdout
    bad = 0
    for (case, want), got in zip(cases, ThreadPool(4).imap(run, cases)):
        bad += not got.startswith(want + " after")
        print(f"{case}: wanted {want}, {got}", end="")
    if sys.argv[1:] != ["large"]:
        inside = [aimed(c + " all-join" * ("all-join" not in c) + " due-test", want) for c, want in CONTROLS]
        kept = [c for (c, want), got in zip(inside, ThreadPool(4).imap(run, inside)) if not got.startswith(want + " after")]
        bad += [w for c in kept for w in c.split() if w in OUTSIDE] != OUTSIDE or len(kept) != len(OUTSIDE)
        print(f"Under all-join and due-test {len(inside) - len(kept)} of {len(inside)} controls end as before. These do not:")
        print("".join(f"    {c}\n" for c in kept), end="")
    sys.exit(bad > 0)
