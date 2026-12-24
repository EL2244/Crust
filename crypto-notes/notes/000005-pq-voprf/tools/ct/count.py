#!/usr/bin/env python3
"""count.py BINARY [update] [CASES]: counts what the cases run, in a build with -Cinstrument-coverage. Memcheck trusts every mark; this does not.
1. A timed case runs each branch of code/ as often at seeds 0, 1 and 2.
2. Each function calls public64, public_bool and public_slice as often as marks.list says, and nothing else marks.
3. Without CASES: some case runs each function that secretCalls names (lean/Sylvanite/Spec/Claims/Calls)."""
import os
import re
import subprocess
import sys
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT, LIST = HERE.parents[1], HERE / "marks.list"
run = lambda *c, **kw: subprocess.run(c, capture_output=True, text=True, check=True, **kw).stdout
BIN = Path(run("rustc", "--print=target-libdir").strip()).parent / "bin"
binary, update, only = sys.argv[1], "update" in sys.argv[2:], set(sys.argv[2:]) - {"update"}
cases = {n: t == "true" for _, n, t in map(str.split, run(binary, "list", env=os.environ | {"LLVM_PROFILE_FILE": os.devnull}).splitlines())}
if only - cases.keys() or not cases:
    sys.exit(f"count: no case {' '.join(only - cases.keys())}")
cases = {n: t for n, t in cases.items() if n in only or not only}
source = {str(p.relative_to(ROOT)): p.read_text().split("\n") for g in ("code/*/src/**/*.rs", "tools/ct/src/**/*.rs") for p in ROOT.glob(g)}


def counts(job):
    """How often each line (DA) and each side of a branch (BRDA) ran."""
    with tempfile.TemporaryDirectory() as w:
        run(binary, "run", *job, env=os.environ | {"LLVM_PROFILE_FILE": f"{w}/raw"})
        run(BIN / "llvm-profdata", "merge", "-sparse", f"{w}/raw", "-o", f"{w}/all")
        text = run(BIN / "llvm-cov", "export", "-format=lcov", "-skip-functions", "-num-threads=1", f"-instr-profile={w}/all", binary)
    out = Counter()
    for file, body in re.findall(r"^SF:(.*?)\n(.*?)^end_of_record", text, re.M | re.S):
        if (file := os.path.relpath(os.path.normpath(file), ROOT)) in source:
            for kind, line, arm, n in re.findall(r"^(DA|BRDA):(\d+),(\d+,\d+,)?(\d+)$", body, re.M):
                out[file, int(line), arm] += int(n)
    return +out


def line_of(file, pattern, start=0):
    return next(i + 1 for i in range(start, len(source[file])) if re.search(pattern, source[file][i]))


def marks(c):
    """Calls of the three functions by caller, and the marks that came by another way."""
    out = Counter()
    for (file, line, arm), n in c.items():
        if not arm and not file.startswith("code/ct/") and re.search(r"^[^/]*\bpublic(64|_bool|_slice)\(", source[file][line - 1]):
            fn = next(m[1] for l in reversed(source[file][:line]) if (m := re.search(r"\bfn (\w+)", l)))
            out[f"{file.split('/')[1]}/{Path(file).stem}:{fn}"] += n
    entered = lambda file, *fns: sum(c[file, line_of(file, rf"\bfn {f}\b"), ""] for f in fns)
    more = entered("code/ct/src/check.rs", "public", "mark") - entered("tools/ct/src/lib.rs", "secret") - out.total()
    out["unnamed" if more > 0 else "skipped"] = abs(more)  # && can skip a call on a line that runs
    return " ".join(f"{k}={n}" for k, n in sorted(out.items()) if n and not k.startswith("ct/"))


jobs = [(n, s) for n, timed in cases.items() for s in ("012" if timed else "1")]
with ThreadPoolExecutor(os.cpu_count()) as pool:
    seen = dict(zip(jobs, pool.map(counts, jobs)))
listed = dict(l.partition(" ")[::2] for l in LIST.read_text().splitlines() if l[0] != "#")
bad = []
for name, timed in cases.items():
    tested = lambda s: {k: n for k, n in seen[name, s].items() if k[0].startswith("code/") or k[0].endswith("controls.rs")}
    differ = sorted({k[:2] for s in "02" * timed for k in tested(s) | tested("1") if tested(s).get(k) != tested("1").get(k)}, key=lambda k: ("/ct/" in k[0], k))
    if bool(differ) != (name in ("leak_branch", "leak_once", "leak_marked")):
        bad.append(f"{name}: the seed changes how often these run: " + " ".join(f"{f}:{l}" for f, l in differ[:8]))
    if update:
        listed[name] = marks(seen[name, "1"])
    if ("unnamed" in (have := marks(seen[name, "1"]))) != (name == "leak_marked") or have != listed.get(name):
        bad.append(f"{name}: marks {have}; marks.list has {listed.get(name)}")
if update:
    LIST.write_text("# Calls of public_* that each case makes at seed 1. Written by count.py; read what changes.\n" + "".join(f"{k} {v}".rstrip() + "\n" for k, v in listed.items()))
if not only:
    ran = {k for c in seen.values() for k in c}
    calls = "".join(p.read_text() for p in ROOT.glob("lean/Sylvanite/Spec/Claims/Calls/*.lean"))
    rows = set(re.findall(r"Of\.sylvanite_([\w.]+)\.tr", calls)) - {"core.Perm.keccak_rs"}  # an instance, not a function
    bad += ["no function found in Spec/Claims/Calls"] * (not rows)
    for row in sorted(rows):
        crate, module, *owner, fn = row.split(".")
        file = f"code/{crate}/src/{module}.rs"
        start = line_of(file, rf"^impl(<.*>)? {owner[0]}\b") if owner else 0
        if (file, line_of(file, rf"\bfn {fn}\b", start), "") not in ran:
            bad.append(f"{row}: no case runs it")
    bad += [f"{n}: in marks.list, but no case" for n in listed.keys() - cases.keys()]
print("\n".join("FAIL  count " + b for b in bad) or f"ok    count ({len(jobs)} runs)")
sys.exit(bool(bad))
