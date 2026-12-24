"""The kind guards of tools/mutants.py: one protection of secrets is removed from the library's Rust.

    tools/mutants.py guards COUNT [--target TRIPLE] [--only REGEX] [--again LOG]

A protection is a value barrier, a fence, a wipe of memory, a clearing of stack or registers, or a setting of
MXCSR or DIT. The change frame permits a function to be inlined; order clears the registers before the stack.
The changes barriers and wipes remove all value barriers of a function, and all that keeps the stores of a
wipe. The change none does nothing and must survive. Files compiled only by tests are skipped. The tests give
the verdict. With --again, tools/ct judges the survivors of a log on CASES, in the four builds and one target
configuration; EMULATORS is as for check.sh.
"""
import collections, os, re, shutil, sys
import mutants
from mutants import NOTE, close, files, run, rust_text

STATEMENTS = {
    "wipe": r"wipe|zeroize|optimization_barrier|write_volatile|bytes\.fill\(0\)",
    "clear": r"below_stack_pointer|(vector|scratch)_registers\(|clear_after_keccak|PendingScrub|(zero|probe)_below_sp|Operation::begin\(",
    "mode": r"SteadyMultiply::begin|begin_dit\(|dit::disable",
}
LINES = {"fence": r"lfence|dsb nsh|isb", "mode": r"vldmxcsr .*|msr DIT.*"}
CASES = [f"{kem}-{operation}" for kem in ("frodo640aes", "frodo976shake", "efrodo1344shake")
         for operation in ("generate", "import", "import-public", "encapsulate", "decapsulate")] + ["frodo640aes-seed"]
CT = "--again" in sys.argv
CONFIGURATION = {"x86_64": "icx", "aarch64": "v1"}


def sites(raw, arch):
    text, found = rust_text(raw, arch), []
    for kind, pattern in STATEMENTS.items():
        found += [(m.start(1), m.end(1), kind, "") for m in re.finditer(rf"^ +([^\n]*(?:{pattern})[^\n]*;)$", text, re.M)]
    for m in re.finditer(r"(?<!fn )(?<![\w:])(?:\w+::)*(value_barrier_\w+|fenced_u64)(?=\()", text):
        found.append((m.start(), m.end(), "barrier", "core::convert::identity"))
        if m[1] == "fenced_u64":
            found.append((m.start(), m.end(), "fence", "crate::ct::value_barrier_u64"))
    for m in re.finditer(r'"( *)"', text):
        said = raw[m.start(1):m.end(1)]
        for kind, pattern in LINES.items():
            if word := re.match(rf"({pattern})( (?=/\*)|$)", said):  # an operand stays named, in a comment
                left = said[word.end():] or "".join(f"/* {x} */" for x in re.findall(r"\{\w+\}", said))
                found.append((m.start(1), m.end(1), kind, left if arch == "x86_64" or kind == "fence" else ""))
        if said == "/* {x} */":  # the barrier itself
            a = text.rfind("unsafe {", 0, m.start())
            found.append((a, close(text, a), "barrier", "\n" * text.count("\n", a, close(text, a))))
            found.append((a, a, "none", "/* the control */ "))
    for pattern, kind, new in ((r"write_volatile", "wipe", "write"), (r"begin_dit(?=\(\);)", "mode", "begin"),
                               (r"aarch64::dit::enable\(\)", "mode", "false"), (r"crate::cpu::DitGuard::new(?=\))", "mode", "|| ()"),
                               (r"(?<=unsafe \{ )clear\(\)", "mode", "")):
        found += [(m.start(), m.end(), kind, new) for m in re.finditer(pattern, text)]
    # Frames have to lie below the entry point, whose registers are cleared after its stack.
    found += [(m.start(1), m.end(1), "frame", "always") for m in re.finditer(r"#\[inline\((never)\)\]\n(?!pub\S* fn refuse)", raw)
              if "fn " in text[m.end():text.index("\n", m.end())]]
    found += [(m.start(), m.end(), "order", m[3] + m[2] + m[1])
              for m in re.finditer(r"(let _op = [^\n]*)(\n +)(let _scrub = [^\n]*)", text)]
    groups = collections.defaultdict(list)  # what works together in one function
    for a, b, _, new in sorted(set(found)):
        op = "barriers" if new.endswith("identity") else "wipes" if new == "write" or "optimization" in text[a:b] else None
        groups[op, text.count("fn ", 0, a)].append((a, b, new))
    for (op, _), some in groups.items():
        if op and len(some) > 1:
            ends = [a for a, *_ in some[1:]] + [some[-1][1]]
            found.append((some[0][0], ends[-1], op, "".join(new + raw[b:end] for (_, b, new), end in zip(some, ends))))
    return found


def prepare(folder):
    shutil.copytree(NOTE / "code", folder / "code", ignore=shutil.ignore_patterns("target"))
    shutil.copytree(NOTE / "tools/ct", folder / "tools/ct", ignore=shutil.ignore_patterns("out"))
    (folder / "lean").symlink_to(NOTE / "lean")
    assert CT or mutants.judge(folder, os.environ["MUTANTS_TARGET"], [None, None])[0] == "survived", "a test fails"


def judge(folder, _):
    target = os.environ["MUTANTS_TARGET"]
    if not CT:
        return mutants.judge(folder, target, [600, 1800])[:2]
    arch = target.split("-")[0]
    command = ["env", "-u", "CARGO_PROFILE_RELEASE_INCREMENTAL", sys.executable, "tools/ct/check.py",
               "--tools", os.environ["EMULATORS"], "--jobs", "2", "--arch", arch]
    code, out = run(command + ["--configuration", CONFIGURATION[arch]] + [f"--case={c}" for c in CASES], folder, None)
    if not code:
        return "survived", ""
    label, problem = re.search(r"^FAILED: (.*)\n +(.*)", out, re.M).groups()
    assert re.match("memcheck|trace|values", problem) and not re.search(r"exit \d|tracer compared", problem), problem  # else a tool has failed
    return "ct", f"{label}: {problem}"[:200]


SPECS = {"guards": (lambda arch: [p for p in files("", arch) if p.stem not in ("portable", "sponge")], sites, prepare, judge)}
