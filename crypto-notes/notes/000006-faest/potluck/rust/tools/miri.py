#!/usr/bin/env python3
"""Runs tests under Miri and lists the unsafe blocks that they reach.

    tools/miri.py [WORKSPACE]      this workspace by default; JOBS tests at a time
    ENDS=1 tools/miri.py           with the unused ends of blocks from malloc, under Tree Borrows

WORKSPACE/tools/miri.txt names the tests and remarks on each unsafe block that none of them reports.
Because Miri runs neither assembly nor most system calls, the tests run in a copy of the sources in
which CHANGES take their place and each unsafe block reports its first execution.
"""

import concurrent.futures
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

TOOLCHAIN = "+nightly-2026-11-14"
# The allocator keeps addresses as numbers, which strict provenance forbids.
FLAGS = "-Zmiri-disable-isolation -Zmiri-permissive-provenance -Zmiri-symbolic-alignment-check"
# The unused ends of blocks would hide small overruns, and Stacked Borrows refuses to free them.
ENDS = bool(os.environ.get("ENDS"))
FLAGS += " -Zmiri-tree-borrows" * ENDS
AVX2 = "--cfg taint -Ctarget-cpu=x86-64-v3 -Ctarget-feature=+aes,+pclmulqdq"
BUILDS = {"avx2": AVX2, "avx512": AVX2.replace("v3", "v4")}
SHIFT = (
    '#[cfg(target_feature = "avx512bw")] unsafe fn _mm512_{0}_epi64(a: __m512i, bits: __m128i) -> __m512i'
    " {{ _mm512_{0}v_epi64(a, _mm512_broadcastq_epi64(bits)) }}\n"
)
READS = r"""}
unsafe fn setsockopt\1 { unsafe{ std::slice::from_raw_parts(value.cast::<u8>(), length as usize)[0].into() } }"""
CHANGES = [
    ("tf-core/src/ct.rs", r"std::arch::asm!\(.*\)", "black_box(secret.as_ptr())"),
    ("tf-core/src/alloc.rs", r"std::arch::asm!\(.*\)", "std::hint::black_box(block)"),
    ("tf-core/src/alloc.rs", r"fn madvise\(.*\n\}", "}\nunsafe fn madvise(_: *mut u8, _: usize, _: c_int) {}"),
    ("tf-core/src/alloc.rs", r"256 << 20", "1 << 20"),
    ("tf-core/src/guard.rs", r"let _guard = Guard::<WORDS>.*", ""),
    ("tf-core/src/guard.rs", r"let _guard = Guard::<DEEP_WORDS>.*", ""),
    ("tf-core/src/prg.rs", r"fn getentropy\(.*", "fn getrandom(buffer: *mut u8, length: usize, flags: u32) -> isize;"),
    ("tf-core/src/prg.rs", r"getentropy\((.*\))\) \} == 0", r"getrandom(\1, 0) } == chunk.len() as isize"),
    ("tf-core/src/prg.rs", r"use std::ffi::c_int;", ""),
    ("tf-check/src/vector.rs", r"/// One bit from each", SHIFT.format("sll") + SHIFT.format("srl") + "///"),
    ("tf-tcp/src/sys.rs", r"fn setsockopt(.*);\n\}", READS),
    ("tf-net/src/clock.rs", r"(_PROCESS_CPUTIME_ID: c_int =) 2", r"\1 1"),
    ("tf-net/src/clock.rs", r"(_THREAD_CPUTIME_ID: c_int =) 3", r"\1 1"),
]
if not ENDS:
    CHANGES += [("tf-core/src/alloc.rs", r"layout.align\(\).max\(32\)", "0"), ("tf-core/src/alloc.rs", r"head \+ 8", "head")]
# Faults that Miri must report, each with a build and a test. They are planted where miri.txt names the test.
PLANTED = [
    ("tf-core/src/bits.rs", r"words.as_ptr\(\).cast\(\), size_of_val\(words\)", r"\g<0> + 1", "avx2", "bytes"),
    ("tf-core/src/sliced.rs", r"0xff >> \(8 - count\), source", "0xff, source", "avx512", "windows"),
    ("tf-core/src/alloc.rs", r"write_bytes\(0, layout.size\(\)", rf"\g<0> + {1 + 8 * ENDS}", "avx2", "aes"),
    ("tf-core/src/alloc.rs", r"write_bytes\(0, layout.size\(\)", rf"\g<0> + {1 + 8 * ENDS}", "avx2", "opening_of_a_tree"),
    ("tf-check/src/vector.rs", r"Layout::array::<Self>\(capacity", "Layout::array::<[u64; 8]>(capacity", "avx2", "vectors"),
]
MARK = (
    "unsafe {{ {{ use std::sync::atomic::*; static SEEN: AtomicBool = AtomicBool::new(false);"
    " if !SEEN.load(Ordering::Relaxed) && !SEEN.swap(true, Ordering::Relaxed)"
    ' {{ let _ = std::io::Write::write_all(&mut std::io::stderr(), b"\\nreached {}\\n"); }} }}'
)
OURS = Path(__file__).resolve().parents[1]
NOTES = OURS.parents[2]


def mark(crates):
    """Marks the unsafe blocks outside tests and returns their names: file, function and number."""
    names = []
    for path in sorted(crates.glob("*/src/**/*.rs")):
        code, *tests = re.split(r"^(?=#\[test\]|#\[cfg\(test\)\]\n(?!mod \w+;))", path.read_text(), maxsplit=1, flags=re.M)
        if "tests" in path.stem or "tests" in path.parts[-2]:
            continue
        lines, function = [], None
        for line in code.split("\n"):
            function = re.search(r"(const )?fn (\w+)|macro_rules! (\w+)", line) or function
            if "unsafe {" in line:
                prefix = f"{path.relative_to(crates)}:{function[2] or function[3]}"
                names.append(f"{prefix}:{1 + sum(name.startswith(prefix + ':') for name in names)}")
                # A constant function cannot write, so miri.txt says where it runs.
                line = line if function[1] else line.replace("unsafe {", MARK.format(names[-1]))
            lines.append(line)
        path.write_text("\n".join(lines) + "".join(tests))
    return names


def change(crates, file, pattern, replacement):
    """Makes one change and returns the text before it."""
    before = (crates / file).read_text()
    text, count = re.subn(pattern, replacement, before)
    assert count == 1, (file, pattern)
    (crates / file).write_text(text)
    return before


def run(workspace, build, test, planted=False):
    """The blocks that a test reaches. A test is written DIRECTORY ARGUMENTS... NAME."""
    directory, *arguments, name = test.split()
    flags = f"{FLAGS} {os.environ.get('MIRIFLAGS', '')}"
    environment = dict(os.environ, RUSTFLAGS=BUILDS[build], MIRIFLAGS=flags, CARGO_TARGET_DIR=f"{workspace}/{build}")
    command = ["cargo", TOOLCHAIN, "miri", "test", "--locked", *arguments, "--", "--exact", name]
    result = subprocess.run(command, cwd=workspace / directory, env=environment, capture_output=True, text=True)
    if planted and "Undefined Behavior" in result.stderr:
        return re.search(r"Undefined Behavior: (\w+ \w+ \w+)", result.stderr)[1]
    if planted or result.returncode or " 1 passed" not in result.stdout:
        sys.exit(f"{result.stdout}{result.stderr}\nFAIL {build} {test}")
    print("ok", build, test, file=sys.stderr, flush=True)
    return re.findall(r"^reached (\S+)$", result.stderr, re.M)


def main():
    workspace = Path(sys.argv[1] if len(sys.argv) > 1 else OURS).absolute()
    lines = [line for line in (workspace / "tools/miri.txt").read_text().splitlines() if line and line[0] != "#"]
    tests = [line.split(" ", 1) for line in lines if line.split()[0] in (*BUILDS, "both")]
    tests = [(build, test) for builds, test in tests for build in BUILDS if builds in (build, "both")]
    tests = [job for job in tests if not (ENDS and job[1].endswith("_transpose"))]  # hours under Tree Borrows
    reasons = dict(line.split(" ", 1) for line in lines if ".rs:" in line.split()[0])
    with tempfile.TemporaryDirectory() as copy:
        skip = shutil.ignore_patterns("target", "results", "corpus", "artifacts")
        places = {OURS: OURS.relative_to(NOTES), workspace: Path(*workspace.parts[workspace.parts.index("notes") + 1 :])}
        for source, place in places.items():
            shutil.copytree(source, copy / place, ignore=skip)
        if (workspace.parent / "vectors").is_dir():
            shutil.copytree(workspace.parent / "vectors", copy / places[workspace].parent / "vectors")
        crates = copy / places[OURS] / "crates"
        for entry in CHANGES:
            change(crates, *entry)
        for *entry, build, test in PLANTED:
            if (build, test := f"fuzz --test miri {test}") in tests:
                before = change(crates, *entry)
                print(f"planted in {entry[0]}:", run(copy / places[workspace], build, test, planted=True))
                (crates / entry[0]).write_text(before)
        # The blocks of WORKSPACE come last, and only they must be reached.
        *others, names = [mark(copy / place / "crates") for place in places.values()]
        with concurrent.futures.ThreadPoolExecutor(int(os.environ.get("JOBS", os.cpu_count()))) as pool:
            results = pool.map(lambda job: (job[0], run(copy / places[workspace], *job)), tests)
            reached = {(name, build) for build, found in results for name in found}
    print(f"test result: ok. {len(tests)} passed")
    for name in names + sum(others, []):
        builds = [build for build in BUILDS if (name, build) in reached]
        if builds or name in names:
            print(name, ", ".join(builds) or reasons.get(name, "not reached"))
    missing = {name for name in names if not any((name, build) in reached for build in BUILDS)}
    if missing != set(reasons) and not ENDS:
        sys.exit(f"tools/miri.txt differs in {sorted(missing ^ set(reasons))}")


if __name__ == "__main__":
    main()
