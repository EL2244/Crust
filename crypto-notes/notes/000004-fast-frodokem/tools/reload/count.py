#!/usr/bin/env python3
"""count.py [RUSTFLAG...]: builds bench/plug, lists with lint.py the loads of the compiled code that break the
rule, and counts how often each runs in an operation, on this processor and, if it has AVX-512, with AVX-512
hidden. Fails if one load runs more than MOST times, or all together more than ALL times. Needs cargo, cc,
objdump, readelf and ptrace.
"""
import collections
import itertools
import os
import pathlib
import re
import subprocess
import sys
import tempfile

MOST, ALL = 32, 1200
HERE = pathlib.Path(__file__).resolve().parent
ENTRIES = {
    "keygen": "Key>::generate$", "encaps": "Key>::encapsulate$", "decaps": "Key>::decapsulate$",
    "import": "EncapsulationKey>::from_bytes$", "load": "DecapsulationKey>::from_bytes$",
}  # fmt: skip
AVX512 = "avx512f,avx512bw,avx512vl"
COLD = r"panic|_failed|_fail\b|handle_alloc_error|handle_error|_Unwind_Resume|error::refuse|_slow|abort|overflow"
OUTSIDE = "__rust_(de|re)?alloc|no_alloc_shim"


def run(*command, **more):
    return subprocess.run(command, capture_output=True, text=True, **more).stdout


if os.uname().machine != "x86_64":
    sys.exit("count.py runs on x86-64")
with tempfile.TemporaryDirectory() as folder:
    flags = " ".join(["-Ctarget-cpu=x86-64-v3 --cfg fastfrodo_bench", *sys.argv[1:]])
    build = os.environ | {"RUSTFLAGS": flags, "CARGO_TARGET_DIR": folder}
    run("cargo", "build", "--locked", "--release", "--manifest-path", HERE / "../../bench/plug/Cargo.toml", env=build, check=True)
    run("cc", "-O2", HERE / "count.c", "-o", f"{folder}/count", "-ldl", check=True)
    library = f"{folder}/release/libplug.so"
    starts = {name: int(at, 16) for at, name in re.findall(r"^(\w+) <(.*)>:$", run("objdump", "-dC", library), re.M)}
    processor = pathlib.Path("/proc/cpuinfo").read_text()
    print(f"# {re.search(r'model name.*: (.*)', processor)[1]}\n# {run('rustc', '--version').strip()}, {flags}")
    listed = {}
    for operation, entry in ENTRIES.items():
        *lines, summary = run(HERE / "lint.py", library, "--entry", entry, "--cold", COLD, "--outside", OUTSIDE).splitlines()
        places = [re.match(r"(.*?)\+(0x\w+): ", line).groups() for line in lines]
        listed[operation] = {starts[name] + int(offset, 16): name for name, offset in places}
        print(f"# {operation}: {summary}")
    print("# hidden features, operation: runs of all listed loads, of the most frequent; by function")
    status, totals, most = 0, [], 0
    for hidden in ("", AVX512)[: 1 + ("avx512vl" in processor)]:
        for n, a, o in itertools.product((640, 976, 1344), ("AES", "SHAKE"), ENTRIES):
            operation, loads = f"{n}-{a} {o}", listed[o]
            out = run(
                f"{folder}/count", library, f"FrodoKEM-{operation}", input=" ".join(f"{at:x}" for at in loads),
                env=os.environ | {"FASTFRODO_CPU_DISABLE": hidden}, cwd=folder, check=True,
            )  # fmt: skip
            hits = {int(at, 16): int(n) for at, n in map(str.split, out.splitlines())}
            by = collections.Counter()
            for at, n in hits.items():
                by[re.sub(r"\[\w+\]|fastfrodo::|frodo::", "", loads[at])] += n
            print(f"{'avx512' if hidden else 'none'}, {operation}: {by.total()}, {max(hits.values())};", *(f"{f} {n}" for f, n in by.most_common(3)))
            status |= by.total() > ALL or max(hits.values()) > MOST
            totals, most = totals + [by.total()], max(most, *hits.values())
print(f"count.py: {len(totals)} operations, {min(totals)} to {max(totals)} runs of listed loads, {most} of one load", file=sys.stderr)
sys.exit(status)
