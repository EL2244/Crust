#!/usr/bin/env python3
"""Runs the tests of the crates with unsafe code under a sanitizer or under Miri.

Use: sanitize.py TOOL PROCESSOR [PATTERN]      runs the rows of sanitize.tsv for this tool and processor
     sanitize.py controls PROCESSOR [PATTERN]  plants each fault of sanitize-plants.tsv, which its tool must report
     sanitize.py check                         tests the stored runs, and the table of README.md against them

TOOL is address, thread, miri or miri-long. The tests run on a copy of code/ in target/sanitize (or SANITIZE_DIR), which
sanitize.patch and, for Miri, sanitize-miri.patch change. Rows that passed are kept there, so a run goes on where it
stopped. A run with no PATTERN is stored as ../results/sanitize-TOOL-PROCESSOR.txt. JOBS is the number of cores, and
LIMIT the seconds for a row.
"""
import collections
import difflib
import hashlib
import itertools
import os
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

CODE = Path(__file__).resolve().parents[1]
RESULTS = CODE.parent / "results"
WORK = Path(os.environ.get("SANITIZE_DIR", CODE / "target/sanitize"))
NIGHTLY = "+nightly-2026-11-14"
FOLDERS = [*(f"aggregate/{x}" for x in "buffers circuits flat-prove flat-verify list prove simd verify".split()),
           "common/clmul", "common/harness", "graupel/fhe"]
ARM = {"generic", "cortex-a72"}
# Rayon's queues break the older of Miri's two models of aliasing, and its threads outlive main.
MIRI = ("-Zmiri-tree-borrows -Zmiri-ignore-leaks -Zmiri-disable-isolation -Zmiri-permissive-provenance "
        "-Zmiri-num-cpus=2 -Zmiri-deterministic-floats -Zmiri-provenance-gc=1000")
# Three times faster. It leaves out the test that each value is valid for its type when it is made or copied.
LONG = " -Zmiri-disable-validation"
# ThreadSanitizer passes over accesses wider than 16 bytes. This cuts them into parts of 16 bytes, and runs it again.
SPLIT = " -Cpasses=function(scalarizer<load-store;min-bits=128>,tsan) -Clto=off -Cembed-bitcode=no -Cllvm-args=-tsan-handle-cxx-exceptions=0"
REPORT = r"ERROR: \w+Sanitizer: \S+|WARNING: ThreadSanitizer: data race|error: Undefined Behavior: \w+ \w+"
MARK = """ { use core::sync::atomic::{AtomicBool, Ordering::Relaxed}; static SEEN: AtomicBool = AtomicBool::new(false); \
unsafe extern "C" { fn write(to: i32, text: *const u8, n: usize) -> isize; } if !SEEN.load(Relaxed) { SEEN.store(true, Relaxed); \
let text = "\\nentered PLACE\\n"; write(if cfg!(miri) { 2 } else { 99 }, text.as_ptr(), text.len()); } } """
JOBS = int(os.environ.get("JOBS", os.cpu_count()))


def sources():
    """The files under src that are not tests."""
    found = (p.relative_to(CODE) for f in FOLDERS for p in (CODE / f).rglob("*.rs"))
    return sorted(p for p in found if "src" in p.parts and not re.search(r"tests?(\.rs|/)|listed|testing", str(p)))


def patches(name):
    return ["tools/sanitize.patch", *["tools/sanitize-pools.patch"] * ("thread" not in name),
            *["tools/sanitize-miri.patch"] * ("miri" in name or "controls" in name)]


def hashed(paths, start=""):
    h = hashlib.sha256(start.encode())
    for path in paths:
        h.update(f"{path}\0".encode() + (CODE / path).read_bytes())
    return h.hexdigest()[:16]


def digest(name):
    """What a stored run is tied to: the sources but for tests, the patches, the ignored reports and the options."""
    lists = ["tools/sanitize-leaks.txt", "tools/sanitize-races.txt", "rust-toolchain.toml"]
    return hashed([*sources(), *patches(name), *lists], NIGHTLY + MIRI + LONG + SPLIT)


def table(name):
    return [line.split("\t") for line in (CODE / "tools" / name).read_text().splitlines() if line and line[0] != "#"]


def blocks():
    """Each unsafe block that runs in a program and lies outside tests, as file and line."""
    for path in sources():
        constant = False
        for n, line in enumerate((CODE / path).read_text().split("#[cfg(test)]\nmod tests {")[0].splitlines(), 1):
            constant = "const fn " in line or constant and " fn " not in f" {line}"
            if "unsafe {" in line.split("//")[0] and not constant and not re.match(r" *(pub )?(const|static) ", line):
                yield path, n


def mark(copy):
    """Makes each block that the patches leave write its place when it is first entered."""
    for path, found in itertools.groupby(blocks(), lambda block: block[0]):
        old, new = ((root / path).read_text().split("\n") for root in (CODE, copy))
        moved = {a + i: b + i for a, b, n in difflib.SequenceMatcher(None, old, new, False).get_matching_blocks() for i in range(n)}
        for _, n in found:
            if n - 1 in moved:
                new[moved[n - 1]] = new[moved[n - 1]].replace("unsafe {", "unsafe {" + MARK.replace("PLACE", f"{path} {n}"), 1)
        (copy / path).write_text("\n".join(new))


def lay(name, file=None, old=None, new=None):
    """A changed copy of the crates, beside the pages that their tests read. Files that stay equal keep their times."""
    top = WORK / name
    draft = top / "draft/code"
    draft.mkdir(parents=True, exist_ok=True)
    subprocess.run(["rsync", "-rlc", "--delete", "--exclude=target", CODE, CODE.parent / "specs", draft.parent], check=True)
    for patch in patches(name):
        subprocess.run(["patch", "-s", "-p1", "--fuzz=0", "-i", patch], cwd=draft, check=True)
    if "thread" not in name:
        mark(draft)
    if file:
        text = (draft / file).read_text()
        assert text.count(old) == 1, (file, old)
        (draft / file).write_text(text.replace(old, new))
    subprocess.run(["rsync", "-rlc", "--delete", draft, draft.parent / "specs", top], check=True)
    return top / "code"


def cargo(tool, cpu, copy, row):
    """Runs one row: crate, features, and the test target and name, or - for all. Gives its verdict and output."""
    crate, features, target, name = row
    triple = ("aarch64" if cpu in ARM else "x86_64") + "-unknown-linux-gnu"
    flags = f"-Ctarget-cpu={cpu} -Cdebuginfo=line-tables-only -Awarnings" + f" -Zsanitizer={tool}" * ("miri" not in tool)
    flags += SPLIT * (tool == "thread" and cpu not in ARM)
    call = {"address": ["test"], "thread": [NIGHTLY, "test", "-Zbuild-std"]}.get(tool, [NIGHTLY, "miri", "test"])
    call += ["--locked", "--no-fail-fast", "--target", triple, "-p", crate, "--features", features.strip("-")]
    call += {"-": ["--tests"], "lib": ["--lib"]}.get(target, ["--test", target])
    call += ["--", *([] if name == "-" else name.split())]
    env = {"RUSTFLAGS": flags, "RUSTC_BOOTSTRAP": "1", "MIRIFLAGS": MIRI + LONG * (tool == "miri-long"), "RUST_MIN_STACK": str(1 << 28),
           "CARGO_TARGET_DIR": str(copy.parent / "target"),
           "ASAN_OPTIONS": "detect_stack_use_after_return=1", "TSAN_OPTIONS": f"halt_on_error=1:suppressions={copy}/tools/sanitize-races.txt",
           "LSAN_OPTIONS": f"suppressions={copy}/tools/sanitize-leaks.txt",
           "CC_aarch64_unknown_linux_gnu": "aarch64-linux-gnu-gcc"}
    # Child processes of the tests write their marks to the same place.
    run = subprocess.run(["bash", "-c", 'exec timeout ${LIMIT:-14400} cargo "$@" 99>&1', "-", *call], cwd=copy, env=os.environ | env, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, text=True, errors="replace")
    passed = sum(map(int, re.findall(r"^test result: ok. (\d+) passed", run.stdout, re.M)))
    report = re.search(REPORT, run.stdout)
    verdict = report[0] if report else f"{passed} passed" if run.returncode == 0 and passed else "failed"
    return verdict, run.stdout


def store(name, lines, good):
    versions = [subprocess.check_output(["rustc", *x, "-V"], cwd=CODE, text=True).split(" (")[0] for x in ([], [NIGHTLY])]
    model = re.search(r"^(?:model name|CPU part)\s*: (.*)", Path("/proc/cpuinfo").read_text(), re.M)[1]
    head = [f"files: {digest(name)}", f"machine: {os.uname().machine}, {model}", f"versions: {'; '.join(versions)}", ""]
    (RESULTS / f"sanitize-{name}.txt").write_text("\n".join([*head, *lines, "", "PASS" if good else "FAIL", ""]))


def run(tool, cpu, pattern):
    rows = [r[2:] for r in table("sanitize.tsv") if r[0] == tool and cpu in r[1].split() and re.search(pattern, " ".join(r))]
    copy, entered = lay(f"{tool}-{cpu}"), collections.defaultdict(set)
    rust = sorted(p.relative_to(CODE) for f in ("aggregate", "common", "graupel/fhe") for end in ("*.rs", "Cargo.toml") for p in (CODE / f).rglob(end))
    whole = hashed([*rust, "Cargo.toml", "Cargo.lock", "tools/sanitize.py"], digest(tool))

    def one(row):
        kept = copy.parent / "passed" / hashlib.sha256(repr([whole, row]).encode()).hexdigest()[:16]
        verdict, out = kept.read_text().split("\n", 1) if kept.exists() else cargo(tool, cpu, copy, row)
        if "passed" in verdict:
            kept.parent.mkdir(exist_ok=True)
            kept.write_text(f"{verdict}\n{out}")
        for file, line in re.findall(r"^entered (\S+) (\d+)$", out, re.M):
            entered[file].add(int(line))
        print(*row, verdict, *([] if "passed" in verdict else [out[out.find(verdict):][:6000] if verdict in out else out[-6000:]]), sep="\t", flush=True)
        return "\t".join([*row, verdict])

    # Miri takes one core for a row. Compiled tests take many.
    with ThreadPoolExecutor(JOBS if "miri" in tool else max(1, JOBS // 6)) as pool:
        lines = list(pool.map(one, rows))
    good = bool(rows) and all(x.endswith(" passed") for x in lines)
    return [*lines, "", *(f"entered\t{f}\t{' '.join(map(str, sorted(n)))}" for f, n in sorted(entered.items()))], good


def controls(cpu, pattern):
    lines = []
    for tool, where, file, old, new, *row in table("sanitize-plants.tsv"):
        if where == cpu and re.search(pattern, f"{tool} {file}"):
            copy = lay(f"planted-{tool}-{cpu}", file, old, new)
            verdict, out = cargo(tool, cpu, copy, row)
            lines.append("\t".join([tool, file, new, verdict]))
            print(lines[-1], *[out[-3000:]] * (not re.search(REPORT, verdict)), flush=True)
    return lines, bool(lines) and all(re.search(REPORT, x) for x in lines)


def check():
    wanted = collections.defaultdict(list)
    for tool, cpus, *row in table("sanitize.tsv"):
        for cpu in cpus.split():
            wanted[f"{tool}-{cpu}"].append("\t".join(row))
    for tool, cpu, file, _, new, *_ in table("sanitize-plants.tsv"):
        wanted[f"controls-{cpu}"].append("\t".join([tool, file, new]))
    good, seen = True, {"address": set(), "miri": set()}
    for name in sorted(wanted):
        path = RESULTS / f"sanitize-{name}.txt"
        text = path.read_text() if path.exists() else ""
        holds = text.startswith(f"files: {digest(name)}\n") and text.endswith("\nPASS\n")
        holds &= all(f"\n{row}\t" in text for row in wanted[name])
        print(name, "holds" if holds else "is missing, failed or made from other files")
        good &= holds
        for file, numbers in re.findall(r"^entered\t(.*)\t(.*)", text * holds, re.M):
            seen[name.split("-")[0]] |= {(Path(file), int(n)) for n in numbers.split()}
    every = list(blocks())
    for crate in sorted({str(p).split("/src/")[0] for p, _ in every}):
        own = {b for b in every if str(b[0]).startswith(crate + "/src/")}
        row = f"| {crate} | {len(own)} | {len(own & seen['address'])} | {len(own & seen['miri'])} |"
        good &= row in (CODE / "tools/README.md").read_text()
        print(row)
    print(*(f"not entered: {p}:{n}" for p, n in every if (p, n) not in seen["address"]), sep="\n")
    return good


if __name__ == "__main__":
    if sys.argv[1:] == ["check"]:
        sys.exit(not check())
    if len(sys.argv) not in (3, 4) or sys.argv[1] not in ("address", "thread", "miri", "miri-long", "controls"):
        sys.exit(__doc__)
    tool, cpu, pattern = [*sys.argv[1:], ""][:3]
    lines, good = controls(cpu, pattern) if tool == "controls" else run(tool, cpu, pattern)
    if not pattern:
        RESULTS.mkdir(exist_ok=True)
        store(f"{tool}-{cpu}", lines, good)
    print("PASS" if good else "FAIL")
    sys.exit(not good)
