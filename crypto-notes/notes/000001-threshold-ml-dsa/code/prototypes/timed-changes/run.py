"""run.py clearing | inline | builds [FOLDER]    times one program on builds with and without a change (README.md).
With a folder, a first call builds into it and ends, and a second call times what it finds there.

Each form is linked nine times, with its functions in nine orders, since the order alone moves times. The builds of all forms run in turns,
order by order, five times each, or once where the program is a benchmark that takes the median of five batches itself. A line gives the
median over the orders of these medians, the least and the largest, and the mean ratio to the form as built with its standard error.
The form "other orders" has no change, so its ratio shows what the run cannot resolve.
"""
import json
import os
import platform
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
from pathlib import Path

if platform.machine() != "x86_64":
    print("not run: this script needs x86-64", file=sys.stderr)
    sys.exit(3)

NOTE = Path(__file__).resolve().parents[3]
FLAGS = "-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false"  # those of bench.sh
RING, KECCAK, EXT = "code/common/mldsa/src/ring.rs", "code/common/mldsa/src/keccak.rs", "code/seed-engine/src/ext.rs"
SCRATCH = (RING, r"\n *\w+\.zeroize\(\);", "", 6)  # file, pattern, replacement, number of places
ROUNDS = (KECCAK, r"ct::wiped!\(ROUNDS_STACK, \{", "({", 1)
CALLS = (EXT, r"#\[inline\(never\)\]", "#[inline(always)]", 2)
units = lambda count: [f"--config=profile.release.package.chain-scheme.codegen-units={count}"]
TASKS = {  # workspace, package, target, arguments, cores, unit, and the changes by name: edits of the source, or words for cargo
    "clearing": ("code", "mldsa", ["--example", "times"], [], 1, "ns", {"scratch arrays stay": [SCRATCH], "the stack of rounds stays": [ROUNDS]}),
    "inline": ("code", "seed-engine", ["--bench", "rows"], ["7-of-13", "9-of-17"], 8, "ms", {"calls of AES inlined": [CALLS]}),
    "builds": ("commonware", "chain-sim", ["--example", "check_cost"], [], 1, "ns", {f"{k} units of code": units(k) for k in (1, 4, 64)}),
}
workspace, package, target, arguments, cores, unit, changes = TASKS[sys.argv[1]]
ORDERS, RUNS = 9, 1 if target[0] == "--bench" else 5


def build(root, name, first=1, words=()):
    """Links the target in each order, and gives the programs."""
    programs = []
    for order in range(first, first + ORDERS):
        link = f"-Clink-arg=-Wl,--shuffle-sections=.text*={order}"
        said = subprocess.run(["cargo", "rustc", "--locked", "--quiet", "--release", "-p", package, *target, *words, "--message-format=json", "--", link],
                              cwd=root / workspace, env={**os.environ, "RUSTFLAGS": FLAGS + " -Awarnings"}, stdout=subprocess.PIPE, text=True, check=True).stdout
        made = [x["executable"] for x in map(json.loads, said.splitlines()) if x.get("executable")][-1]
        programs.append(shutil.copy(made, root / f"{name}-{order}".replace(" ", "-")))
    return programs


def figures(program):
    """The named figures of one run. A value that is no number must be equal in all runs."""
    said = subprocess.run([program, *arguments], stdout=subprocess.PIPE, text=True, check=True).stdout.splitlines()
    if not said[0].startswith("{"):
        return dict(x.split() for x in said)
    rows = [x for x in map(json.loads, said) if x["what"] in ("cpu-party-batch", "bytes-batch")]
    return {"{what} {batch} {t}-of-{n}".format(what=x["what"], **x["setting"]): x["value"] if x["unit"] == "ms" else f"{x['value']} B" for x in rows}


def called(program):
    """Whether the load of blocks in the library for AES is a function of its own, by the test of tests/kept_inline.rs."""
    return re.search(rb"\0_R[^\0]*hybrid_array[^\0]*m512i[^\0]*try_from_fn", Path(program).read_bytes()) is not None


def build_all(root):
    """The programs of each form, by name."""
    for part in {"code", workspace}:
        shutil.copytree(NOTE / part, root / part, ignore=shutil.ignore_patterns("target", "calc"))
    manifest = root / workspace / "Cargo.toml"  # a crate of another note stays in its place
    manifest.write_text(manifest.read_text().replace('"../../000002-', f'"{NOTE.parent}/000002-'))
    forms = {"as built": build(root, "as built"), "other orders": build(root, "as built", 1 + ORDERS)}
    for name, change in changes.items():
        edits = [x for x in change if isinstance(x, tuple)]
        for file, old, new, count in edits:
            text, found = re.subn(old, new, (NOTE / file).read_text())
            assert found == count, f"{file} has {found} such places"
            (root / file).write_text(text)
        forms[name] = build(root, name, words=[x for x in change if isinstance(x, str)])
        for file, *_ in edits:
            (root / file).write_text((NOTE / file).read_text())
    assert len({Path(x).read_bytes() for programs in forms.values() for x in programs}) == ORDERS * len(forms), "all builds differ"
    return {name: list(map(str, programs)) for name, programs in forms.items()}


with tempfile.TemporaryDirectory() as folder:
    made = Path(sys.argv[2] if sys.argv[2:] else folder).resolve() / "forms.json"
    if not made.exists():
        made.parent.mkdir(parents=True, exist_ok=True)
        made.write_text(json.dumps(build_all(made.parent)))
        if sys.argv[2:]:
            sys.exit()
    forms = json.loads(made.read_text())
    os.sched_setaffinity(0, sorted(os.sched_getaffinity(0))[:cores])
    os.environ["METER_THREADS"] = str(cores)
    runs = [[{name: figures(programs[k]) for name, programs in forms.items()} for k in range(ORDERS)] for _ in range(RUNS)]
    loads = {name: {called(x) for x in programs} for name, programs in forms.items()}

model = re.search(r"model name\s*: (.*)", open("/proc/cpuinfo").read())[1]
rustc = subprocess.run(["rustc", "-V"], cwd=NOTE / "code", capture_output=True, text=True).stdout.split()[1]
print(f"$ python3 prototypes/timed-changes/run.py {sys.argv[1]}    # {model}, {cores} core{'s' * (cores > 1)}; rustc {rustc}; {unit}")
if package == "seed-engine":
    print("the load of blocks is a call: " + "; ".join(f"{name} {sorted(x)}" for name, x in loads.items()))
    assert loads["as built"] == {False} and loads["calls of AES inlined"] == {True}, "the change must undo the inlining"
for what, first in runs[0][0]["as built"].items():
    if not re.fullmatch(r"[0-9.]+", str(first)):
        assert all(x[what] == first for run in runs for order in run for x in order.values()), what
        print(f"{what}: equal in all runs")
        continue
    of = {name: [statistics.median(float(run[k][name][what]) for run in runs) for k in range(ORDERS)] for name in forms}
    for name, orders in of.items():
        ratios = [x / y for x, y in zip(orders, of["as built"])]
        ratio = f"{statistics.mean(ratios):7.3f} +- {statistics.stdev(ratios) / ORDERS**0.5:.3f}" * (name != "as built")
        print(f"{what:32} {name:26} {statistics.median(orders):10.2f} ({min(orders):.2f} to {max(orders):.2f}) {ratio}".rstrip())
    if package == "chain-sim":
        stored = float(re.search(f"library {what} verify ([0-9.]+)", (NOTE / "commonware/sim/costs.txt").read_text())[1])
        least, most = (pick(x for orders in of.values() for x in orders) for pick in (min, max))
        print(f"{what}: all builds {least:.0f} to {most:.0f}, the largest {most / least:.3f} times the least; costs.txt has {stored:.0f}")
