#!/usr/bin/env python3
"""tokens.py: puts known flaws into a copy of code/tokens and checks that the named tests of desk.rs and
partition.rs then fail. JOBS copies work side by side. Writes results/mutants-hand-tokens.txt."""
import os, queue, re, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

def first(r, refuse):
    """Showing reads record r before the wallet."""
    return [("(At::TakeRead(plan(c, SHOW, i, now)), Action::Read(WALLET))", f"(At::DueRead(plan(c, SHOW, i, now)), Action::Read({r}))"),
            ("    match times(ev) {\n        Err(e) => fail(e),\n        Ok((old, done)) => {",
             "    if p.op == SHOW {\n        let b = bytes(ev, MAX_RECORD).unwrap_or_default();\n"
             f"        return if {refuse} {{ fail(Error::Empty) }} else {{ (At::TakeRead(p), Action::Read(WALLET)) }};\n    }}\n"
             "    match times(ev) {\n        Err(e) => fail(e),\n        Ok((old, done)) => {")]

ONE = ("(if op == REFILL { (n + 1) % 3 } else { n }) as u8", "(n * 0 + op as u64 * 0) as u8")
ALL = {
    "list at a challenge": ([("(At::TakeRead(plan(c, SHOW, i, now)), Action::Read(WALLET))",
                              "(At::List(plan(c, SHOW, i, now), Vec::new(), Vec::new()), Action::List)")], "junk_silence the_client"),
    "gate on the periods tried": (first("DONE", "b.len() >= 10 && value(&b[2..10]) > begun(c, p.now)"), "the_client"),
    "gate on the stored key": (first("KEY", "b.len() == 0"), "the_client"),
    "gate on the count": (first("FAILURES", "b.len() > 2"), "the_client"),
    "on demand": ([("(None, _) => fail(Error::Empty),", "(None, _) => (At::DueRead(p), Action::Read(DONE)),")],
                  "forgetting_and_idle the_client"),
    "two tries a visit": ([("m.shown = true;", "m.shown = false;")], "drain_and_poll the_client"),
    "shown at once, one shelf": ([ONE, ("x.ends < p.till && fit(p, x)", "fit(p, x)")], "drain_and_poll nothing_outlasts the_client"),
    "kept after its end": ([(" && p.now < x.ends", "")], "junk_silence the_client"),
    "one shelf": ([ONE], "other_cells the_client"),
    "old lists serve": ([("date.saturating_add(c.window) < now", "date.saturating_add(c.window) < now / u64::MAX")], "an_old_build"),
    "refill reads the wallet": ([ONE, ("(At::DueRead(plan(c, REFILL, field[0] as usize, now)), Action::Read(DONE))",
                                       "(At::TakeRead(plan(c, REFILL, field[0] as usize, now)), Action::Read(WALLET))"),
                                 ("(None, _) => fail(Error::Empty),", "(None, _) if p.op == REFILL => (At::DueRead(p), Action::Read(DONE)),\n"
                                  "            (Some(_), _) if p.op == REFILL => (At::Idle, Action::Count(0)),\n            (None, _) => fail(Error::Empty),")],
                                "the_client"),
    "key at the time of the refill": ([("c.kind.value, begun(c, p.now))", "c.kind.value, p.now)")], "nothing_outlasts the_client"),
    "return to an older key": ([("match current(d, c.kind.value, begun(c, p.now)) {",
                                 "match current(d, c.kind.value, begun(c, p.now)).or(d.listed.keys.last().cloned()) {")],
                               "no_return the_client"),
    "no lease": ([("    } else if swaps(a, DONE) {\n        PEEK\n", "    } else if swaps(a, 9) {\n        PEEK\n")], "the_client"),
    "lease ignored": ([("until < now, TAKE", "until < u64::MAX, TAKE")], "the_client"),
    "lease without end": ([("k.began.saturating_add(LIFE + SLACK)", "u64::MAX - 1")], "the_client"),
    "lease too short": ([("k.began.saturating_add(LIFE + SLACK)", "k.began.saturating_add(SLACK)")], "the_client"),
    "lease kept": ([("if k.holds { RELEASE } else { IDLE }", "IDLE")], "the_client"),
    "no bar": ([("goes(k, unbarred(&ev), PASS)", "goes(k, unbarred(&ev) || true, PASS)")], "the_client known_attacks"),
    "bar stays": ([("k.last, Vec::new())", "k.last, alloc::vec![1; 1])")], "the_client"),
    "refills at any time": ([("(k.op == REFILL && !due(c, now))", "false")], "the_client known_attacks exchanged"),
    "refills until the end": ([("x < c.period - CLOSE", "x < c.period")], "the_client known_attacks"),
    "list tested by the clock": ([("end - CLOSE <= date", "began <= date")], "the_client known_attacks"),
    "list dated ahead": ([(" && date <= end.saturating_add(DAY)", "")], "known_attacks"),
    "no deadline": ([("k.last < now || stage", "stage")], "the_client"),
    "long visits": ([("{ LIFE } else { SLACK }", "{ LIFE } else { LIFE }")], "the_client"),
    "long refills": ([("pub const LIFE: u64 = 3600;", "pub const LIFE: u64 = 9000;")], "the_client"),
    "objects serve twice": ([("k.started && k.op != SHOW", "k.started && k.op == 9")], "the_client"),
}

root = Path(__file__).resolve().parents[2]
free, top = queue.Queue(), Path(tempfile.mkdtemp())
for i in range(int(os.environ.get("JOBS", 4))):
    (top / str(i)).mkdir()
    for x in "Cargo.toml Cargo.lock rust-toolchain.toml code".split():
        (shutil.copytree if (root / x).is_dir() else shutil.copy)(root / x, top / str(i) / x)
    free.put(top / str(i))
files = [f"code/tokens/src/{f}" for f in ("machine.rs", "host.rs", "desk.rs")]
clean = [(root / f).read_text() for f in files]

def failing(edits):
    texts = [clean[0].replace("token_input,", "token_input, value,"), *clean[1:]] if edits else clean
    for a, b in edits:
        assert sum(t.count(a) for t in texts) in (1, 2), a
        texts = [t.replace(a, b) for t in texts]
    work = free.get()
    for f, t in zip(files, texts):
        (work / f).write_text(t)
    run = lambda *a: subprocess.run(["cargo", "test", "--release", "--no-fail-fast", *a], cwd=work, capture_output=True, text=True,
                                    env=dict(os.environ, CARGO_TARGET_DIR=str(work / "target")))
    out = [run("-p", "sylvanite-tokens", "--test", "desk"), run("-p", "sylvanite", "--all-features", "--test", "partition")]
    free.put(work)
    text = "".join(o.stdout for o in out)
    assert text.count("test result") == 2, "".join(o.stderr for o in out)[-3000:]
    return re.findall(r"^test (\w+) \.\.\. FAILED", text, re.M)

try:
    with ThreadPoolExecutor(free.qsize()) as pool:
        bad, *failed = pool.map(failing, [[], *(edits for edits, _ in ALL.values())])
finally:
    shutil.rmtree(top)
body = f"{len(ALL)} faults\n"
for (name, (_, tests)), got in zip(ALL.items(), failed):
    missed = [t for t in tests.split() if not any(g.startswith(t) for g in got)]
    bad += missed
    body += f"{'missed' if missed else 'refused'}\t{name}\t{tests}\n"
print(body)
subprocess.run([sys.executable, "../../tools/check/record.py", "write", "mutants", "results/mutants-hand-tokens.txt", "FAIL" if bad else "PASS",
                "Cargo.toml", "Cargo.lock", "rust-toolchain.toml", "code", "!code/wasm/js/*", "tools/mutate/tokens.py"], input=body, text=True, cwd=root, check=True)
sys.exit(f"tokens mutants: refused: {bad}" if bad else 0)
