#!/usr/bin/env python3
"""usage: Test/compiled.py [TEST]      The command for check.py mutate --vectors (see TESTS.md).

Compiles the test programs from the changed text and fails if TEST fails. Without TEST, it runs the short tests
of the programs whose C code has changed. A program that does not compile has refused nothing."""
import json, os, re, subprocess, sys, tempfile

PRIME = "../potluck/rust/crates/faest/tests/vectors.txt"
attacks = lambda form, names: ["attacks " + form % name for name in names.split()]
SHORT = [f"kat Test/kats_first.json 0 {s}" for s in ("EM-128f", "128f")] + [f"primekat {PRIME} {s}" for s in ("EM-128f", "128f")] \
    + ["rejected 128f EM-128f", "kat Test/kats_second_xk.json 1 128f"] \
    + [f"kat Test/kats_first.json 0 {s}" for s in "EM-128s 128s EM-192f 192f EM-256f 256f".split()] \
    + attacks("%s wins 0", """honestIsValid reuseIsValid keyAfterOne keyAfterSplit keyAfterTwoQuorums keyAfterTwoSessions
        keyAfterOthers keyAfterRetry lateIsValid ownCoins ownShare checkValues ownA secondDigest-norecords ownerSignsOther
        ownerSignsSameTwo""") \
    + attacks("%s loses 0", """reuse otherMessage otherA oneVote twoQuorums twoSessions extrapolate-norecords split shiftKey readCheck
        transplant replay replayTwice replayWithJunk keyAfterAll late secondDigest ownerSignsSame ownerSignsSameOne""") \
    + ["game ctr", "party honest right", "CHEAT=0 party share stops", "CHEAT=0 party equivocate stops",
       "CHEAT=0,135,5 party plain stops", "CHEAT=0,135,5 party fixup stops", "CHEAT=0,135,70 party early stops",
       "static games", "static probes", "games"]

os.makedirs(".lake/test/cache", exist_ok=True)
with tempfile.TemporaryDirectory(dir=".lake") as out:
    os.symlink(os.path.abspath(".lake/test/cache"), out + "/cache")
    built, changed = {}, os.environ.get("MUTANT_MODULES")
    for test in [" ".join(sys.argv[1:])] if sys.argv[1:] else SHORT:
        program = re.search(r"(?:^| )([a-z]+)", test)[1]
        if program not in built:
            build = lambda **env: subprocess.run([sys.executable, "Test/Potluck/build.py", out, program],
                                                 env=dict(os.environ, **env), capture_output=True, text=True)
            old, new = build(MUTANT_MODULES=""), build()
            if old.returncode: sys.exit(137)  # no verdict
            built[program] = new.returncode == 0 and (not changed or new.stdout != old.stdout)
        if built[program]:
            env = dict(os.environ, PATH=f"{os.path.abspath(out)}:{os.environ['PATH']}", LEAN_ABORT_ON_PANIC="1")
            few = "" if test.endswith("128f") else "KAT_FEW=1"
            r = subprocess.run(["bash", "-c", f"ulimit -s unlimited -d 6000000; env {few} {test}"], env=env, capture_output=True, text=True)
            if r.returncode in (-9, 137) or re.search("out of memory|[Ss]tack overflow|bad_alloc|Cannot allocate", r.stderr):
                sys.exit(137)  # a limit, not a refusal
            if r.returncode or "self-check: false" in r.stdout or program == "rejected" and json.loads(r.stdout) != json.load(open("Test/kats_rejected.json"))[:10]:
                sys.exit(f"fails: {test}")
