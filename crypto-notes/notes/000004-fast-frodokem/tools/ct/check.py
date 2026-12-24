#!/usr/bin/env python3
"""Checks the compiled library for branches, addresses and instructions that depend on a secret.

The library is built as cargo builds it for a release, and harness.rs is linked with it.
expected.toml lists the cases and what they may do. A configuration is one processor's choice of
routines. Each case runs in each build and configuration in three ways, but for vaes, which
valgrind cannot run. The tracer runs a static build from the same library, on the processor for
x86-64 and under qemu for aarch64.

memcheck  The secrets are marked undefined. Every branch on them and every address made of them
          is reported, and the file lists each one that is allowed by source line, with its count.
trace     Under the tracer, trace.c, the instructions executed and the addresses accessed are the same for
          every secret of a list. No assembly routine runs and no function of the C library is
          called that is not listed, and no instruction of the program that runs is a division or
          a prefetch.
values    Under the tracer, each instruction outside the assembly routines that reads or writes a value
          which differs between secrets, or reads flags set from one, only moves data, unless the
          file allows it there. No shift has a count that differs. Where the file allows
          instructions everywhere, a register computed from a differing value counts as differing.
          On v1, nosha3 and sha3, the routines and the allowed instructions run with the DIT mode set.
          On x86-64 the routines that the file lists as multiplying run with MXCSR at 0x1FBF.

The listed routines are compared with their records, and each has to run in some case. Each way
also runs on copies of the binary with a leak planted at the entry of a routine, and has to
report it.

A run on whole builds leaves a file part.json in the folder of each, and --join takes such files
from other machines in the place of a run. A run that is not narrowed ends by writing RESULTS.txt to the folder of --out: the counts, the
tools, the processor time and the instructions that were seen to work on differing values.
"""

import argparse
import bisect
import hashlib
import json
import os
import re
import resource
import shutil
import struct
import subprocess
import sys
import textwrap
import threading
import tomllib
import xml.etree.ElementTree as ET
from collections import Counter
from collections.abc import Callable, Iterable, Iterator
from concurrent.futures import Future, ThreadPoolExecutor, wait
from dataclasses import dataclass, field
from fnmatch import fnmatchcase
from functools import cache, cached_property
from itertools import chain, zip_longest
from pathlib import Path

HERE = Path(__file__).resolve().parent
KIT = (HERE.parents[1] / "lean").resolve().parents[2] / "tools/ct"  # also from a copy that links lean

# The cargo settings of each build, beside debug information.
BUILDS = {
    "release": {},
    "thin-lto": {"lto": "thin"},
    "thin-lto-one-unit": {"lto": "thin", "codegen-units": "1"},
    "fat-lto": {"lto": "fat", "codegen-units": "1"},
}
# The configurations, with the processor that qemu emulates for each of aarch64.
CONFIGURATIONS = {
    "x86_64": dict.fromkeys(("aesni", "vaes", "clx", "icx", "spr", "gnr", "zen4"), ""),
    "aarch64": {"n1": "neoverse-n1", "v1": "neoverse-v1", "nosha3": "neoverse-v1", "sha3": "neoverse-v1"},
}
# The configurations whose routines valgrind cannot run.
NO_MEMCHECK = {"vaes"}
# The configurations in which the DIT mode is checked. The control runs on the first.
DIT_CONFIGURATIONS = ("v1", "nosha3", "sha3")
# The kinds of planted leak, with the ways that have to find each.
LEAKS = {
    "branch": ("memcheck", "trace"),
    "flags": ("memcheck", "trace"),
    "joined": ("memcheck", "trace"),
    "address": ("memcheck", "trace"),
    "test": ("values",),
    "prefetch": ("trace",),
    "division": ("trace",),
    "count": ("trace",),
    "masked": ("trace",),
    "select": ("values",),
    "shift": ("values",),
    "mask": ("values",),
    "upper": ("values",),
}
# What the report of a leak has to name. Other instructions of the leak may be reported too: with
# brief-values, its last jump always is.
SIGNS = {
    "test": "^i?mul ",
    "prefetch": "^executes (prefetch|prfm)",
    "division": "^executes u?div",
    "select": "^(cmov|csel)",
    "shift": "by a differing count",
    "mask": "^(cmov|csel)",
    "upper": "by a differing count",
}
# What the routines of all x86-64 configurations need, as /proc/cpuinfo names it.
FEATURES = {"avx512f", "avx512bw", "avx512vl", "avx512_vnni", "vaes"}
# How many runs the harness gives the tracer to compare with the reference.
COMPARED = {"trace": 22, "values": 6}
# How many registers the tracer has to watch: general, flags (MXCSR too) and vector.
REGISTERS = {"x86_64": 16 + 2 + 16, "aarch64": 32 + 1 + 32}
# Without its caches of freed blocks, the allocator is in one state at the start of each run.
ALLOCATOR = {"GLIBC_TUNABLES": "glibc.malloc.tcache_count=0:glibc.malloc.mxfast=0"}
# The library wipes the stack below its stack pointer, which memcheck reports as invalid writes.
SUPPRESSIONS = (
    "{\n wipe\n Memcheck:Addr8\n fun:zero_below_sp\n}\n"
    "{\n wipe\n Memcheck:Addr1\n fun:probe_below_sp\n}\n"
)
# Instructions whose time may depend on an operand, or whose address neither tool sees.
REFUSED = re.compile(r"^(f?i?div\w*|[su]divr?|v?(div|sqrt)[sp][sd]|fsqrt|prefetch\w*|prf\w*)$")
# Instructions that copy bytes and compute nothing from them.
MOVES = {
    "x86_64": re.compile(
        r"^(mov[bwlq]?|movz[bw][wlq]|v?mov(dq[au]|[au]p[sd]|[dq])|push|pop|rep movs[bq])$"
    ),
    "aarch64": re.compile(r"^(mov|ext|(ld|st)(u?r[bh]?|p|1))$"),
}
# Instructions whose result does not depend on the register when their two sources are one.
X86_CONSTANT = re.compile(r"^(xor|sub|sbb|v?pxor|v?xorp[sd]|v?pcmpeq[bwdq])$")
# Instructions that do not read their destination.
X86_OVERWRITES = re.compile(
    r"^(lea|mulx|set\w+|movabs|movs[bwl][wlq]|movbe|vp?broadcast\w+|vpmov[sz]x\w+|[lt]zcnt)$"
)
# The same, where they have three operands or more.
X86_OVERWRITES_OF_THREE = re.compile(
    r"^(imul|andn|bzhi|bextr|pdep|pext|rorx|s[ah][lr]x|pshuf[dlh]w?|pextr\w"
    r"|v(?!fn?m|pternlog|p?gather|pdp|pmadd52|pcmp[ei]str)\w+)$"
)
# Instructions that read rax, or all of rax to rdx, without naming them.
X86_READS_RAX = re.compile(r"^(cqto|cltq|cltd|cwtl|cwtd|cbtw|cmpxchg|stos[bwlq]?|scas[bwlq]?)$")
X86_READS_FOUR = re.compile(r"^(cmpxchg(8|16)b|cpuid|v?pcmpestr\w)$")
ARM_OVERWRITES = re.compile(
    r"^(adds?|subs?|ands?|orr|eor|bics?|mvn|negs?|ls[lr]|ushl|asr|ror|[su]bf[xi]z?|[su]xt[bhw]"
    r"|cs\w+|cinc|madd|umaddl|msub|mul|umul[hl]|adrp?|movi|mrs|dup|fmov|rev\w*"
    r"|ld(u?rs[bhw]|1r|ar[bh]?|apr[bh]?)|extr?|xtn|[us]shr|shl|(uzp|zip|trn)[12]|cm\w\w|umov"
    r"|[us](xt|shl)l2?)$"
)
# Shifts, rotations and bit tests that may take their count from a register.
SHIFTS = {
    "x86_64": re.compile(
        r"^(s[ah][lr][bwlqx]?|ro[lr][bwlq]?|sh[lr]d|bt[crs]?[wlq]?|bzhi|bextr|v?ps[lr][la]v?[wdq])$"
    ),
    "aarch64": re.compile(r"^(ls[lr]|asr|ror|[su]q?r?shl)$"),
}
# The bits that these read of the register that holds the count.
X86_COUNT_BITS = {"sarx": 0x3F, "shlx": 0x3F, "shrx": 0x3F, "bzhi": 0xFF}
# Instructions that write every flag that FLAG_READERS read, those that write some, and those that
# compute from the flags. Conditional branches are left to memcheck.
FLAG_SETTERS = {
    "x86_64": re.compile(r"^(add|adc|sub|sbb|andn?|x?or|neg|cmp|test|bzhi|v?ptest)[bwlq]?$"),
    "aarch64": re.compile(r"^(cmp|cmn|tst|(add|adc|sub|sbc|and|bic|neg)s|ccm[pn])$"),
}
X86_PARTIAL_SETTERS = re.compile(r"^(inc|dec|s[ah][lr]d?|ro[lr]|i?mul|bt[crs]?)[bwlq]?$")
FLAG_READERS = {
    "x86_64": re.compile(r"^(cmov|set|adc|adox|sbb|rc[lr]|cmc|lahf|pushf)"),
    "aarch64": re.compile(r"^(f?cs|cinc|cinv|cneg|ccm|adc|sbc|ngc|mrs)"),
}
# The registers that a call leaves as they are.
KEPT_BY_CALLS = re.compile(r"^(rbx|rbp|r1[2-5]|x19|x2\d)$")
# Instructions that write none of the registers that they name.
WRITE_NO_REGISTER = {
    "x86_64": re.compile(r"^((cmp|test|bt|push)[bwlq]?|v?ptest|j\w+|nop\w?)$"),
    "aarch64": re.compile(r"^(cmp|cmn|tst|ccm[pn]|st\w+|[ct]bn?z|br|msr)$"),
}
# The keys of an entry of each table of expected.toml. A misspelt key would widen the entry.
PLACE = {"file", "function", "line"}
KEYS = {
    "branch": PLACE | {"places", "cases", "why"},
    "address": PLACE | {"places", "cases", "why"},
    "computes": PLACE | {"places", "everywhere", "instructions", "cases", "public", "why"},
    "plant": {"case", "argument", "every-build", "kinds", "routine"},
}
# The other keys of the file.
SETTINGS = {
    "brief-values",
    "cases",
    "hash-routines",
    "hashes-a-message",
    "intel-listed",
    "library-calls",
    "multiplying-routines",
    "routines",
    "stepper",
    "uncached-allocator",
    "under-valgrind",
    "without-dit",
}
# Frames that a verdict passes through on its way out. A report is placed at their caller.
DOORS = re.compile(
    r"^(ct/(mod|audit|barrier)\.rs|kernels/.*|keccak/.*|frodo/kernel\.rs|.*:(declassify\w*|differ))$"
)
BRANCH = "UninitCondition"
ADDRESS = "UninitValue"
# The routines that traces have run: folder of the binary, configuration, routine.
REACHED: set[tuple[Path, str, str]] = set()
# The instructions outside the routines that moved or computed on a differing value in a binary
# without a fault: folder of the binary, "moves" or "computes", instruction.
TOUCHED: set[tuple[Path, str, str]] = set()
# Of each test of the stepper: steps, those compared with the kernel's, accesses tried.
STEPPED: list[tuple[int, ...]] = []
# Where those of x86-64 stand that intel-listed lacks: instruction, place.
UNLISTED: set[tuple[str, str]] = set()


class Failure(Exception):
    pass


def run(*command: str | Path, cwd: Path | None = None, env: dict[str, str] | None = None) -> str:
    done = subprocess.run(
        [str(c) for c in command],
        cwd=cwd,
        env={**os.environ, **(env or {})},
        capture_output=True,
        text=True,
    )
    if done.returncode != 0:
        words = " ".join(str(c) for c in command)
        raise Failure(
            f"{words}: exit {done.returncode}\n{done.stdout[-2000:]}{done.stderr[-2000:]}"
        )
    return done.stdout


@dataclass(frozen=True)
class Site:
    """A place in the library's source, or a symbol where there is no source line."""

    file: str
    text: str
    function: str = ""

    def __str__(self) -> str:
        return f"{self.file}: {self.text}" + (f" (in {self.function})" if self.function else "")


@dataclass(frozen=True)
class Frame:
    function: str
    path: str
    line: int


def library_file(path: str) -> str | None:
    """The path below the crate's src/, which rustc records whole or from the crate's root."""
    found = re.search(r"/code/(?:\./)?src/(.*)$", path)
    return found.group(1) if found else None


def site_of(frames: list[Frame], source: Callable[[str, int], str]) -> Site:
    """The place of a report whose frames are given innermost first, inlined ones included."""
    if not frames[0].path:
        return Site("(no source)", frames[0].function)
    for frame in frames:
        file = library_file(frame.path)
        if frame.path.endswith(("ct/harness.rs", "ct/frodo.rs")):
            break
        if file and not DOORS.match(file) and not DOORS.match(f"{file}:{frame.function}"):
            name, brackets = frame.function, 1
            while brackets:
                name, brackets = re.subn(r"(::)?<[^<>]*>", "", name)
            return Site(file, source(file, frame.line), name.rsplit("::", 1)[-1])
    return Site("(no library line)", frames[0].function)


def parse_memcheck(xml: str) -> list[tuple[str, int, list[Frame]]]:
    """Each distinct report of a memcheck run: its kind, how often it occurred, its frames."""
    root = ET.fromstring(xml)
    if [s.findtext("state") for s in root.iter("status")] != ["RUNNING", "FINISHED"]:
        raise Failure("valgrind did not run the program to its end")
    counts = {p.findtext("unique"): int(p.findtext("count", "0")) for p in root.iter("pair")}
    reports = []
    for error in root.iter("error"):
        stack = error.find("stack")
        assert stack is not None
        frames = [
            Frame(
                f.findtext("fn", "?"),
                f"{f.findtext('dir', '')}/{f.findtext('file')}" if f.findtext("file") else "",
                int(f.findtext("line", "0")),
            )
            for f in stack.iter("frame")
        ]
        reports.append((error.findtext("kind", "?"), counts[error.findtext("unique")], frames))
    return reports


def matches(site: Site, entry: dict) -> bool:
    """Whether the site is one of those of an entry of expected.toml."""
    return entry.get("everywhere", False) or any(
        place["file"] == site.file
        and place.get("line", site.text) == site.text
        and place.get("function", site.function) == site.function
        for place in entry.get("places", [entry])
    )


def unexpected_reports(case: str, seen: Counter[tuple[str, Site]], expected: dict) -> list[str]:
    """How memcheck's reports differ from the listed branches and addresses.

    An entry names its cases by shell patterns, each with the count of reports.
    """
    problems = []
    left = dict(seen)
    for kind, table in ((BRANCH, "branch"), (ADDRESS, "address")):
        for entry in expected.get(table, []):
            listed = [n for p, n in entry["cases"].items() if fnmatchcase(case, p)]
            if not listed:
                continue
            found = [(k, s) for k, s in left if k == kind and matches(s, entry)]
            count = sum(left.pop(report) for report in found)
            if [count] != listed:
                place = entry.get("places", [entry])[0]
                problems.append(
                    f"{kind} x{count}, listed x{listed[0]}, at {place['file']}: "
                    + place.get("line", place.get("function", ""))
                )
    for (kind, site), count in sorted(left.items(), key=str):
        problems.append(f"{kind} x{count}, not listed, at {site}")
    return problems


@dataclass
class Trace:
    registers: list[str] = field(default_factory=list)
    same: int = 0
    differs: list[str] = field(default_factory=list)
    executed: set[int] = field(default_factory=set)
    values: set[int] = field(default_factory=set)
    before: dict[int, dict[str, int]] = field(default_factory=dict)
    plain: set[int] = field(default_factory=set)
    called: set[int] = field(default_factory=set)
    followed: tuple[int, ...] = (0, 0, 0)


def parse_trace(text: str) -> Trace:
    trace = Trace()
    lines = text.splitlines()
    if lines[-1:] != ["end"]:
        raise Failure("the tracer's output has no last line")
    for line in lines[:-1]:
        head, *words = line.split()
        if head == "registers":
            trace.registers = words
        elif head == "run" and words[1] == "same":
            trace.same += 1
        elif head == "run" and words[1] == "differs":
            trace.differs.append(words[2])
        elif head == "before":
            masks = trace.before.setdefault(int(words[0], 16), {})
            for name, mask in (w.split("=") for w in words[1:]):
                name, _, lane = name.partition(".")
                masks[name] = masks.get(name, 0) | int(mask, 16) << 64 * int(lane or 0)
        elif head == "followed":
            trace.followed = tuple(map(int, words))
        elif head in ("executed", "value", "plain", "called"):
            sets = {
                "executed": trace.executed,
                "value": trace.values,
                "plain": trace.plain,
                "called": trace.called,
            }
            sets[head].add(int(words[0], 16))
        else:
            raise Failure(f"the tracer wrote a line that check.py does not know: {line}")
    return trace


def x86_register(name: str) -> tuple[str, int] | None:
    """The tracer's name for the register of an operand, and the bits that the operand names."""
    if found := re.fullmatch(r"([xyz])mm(\d+)", name):
        return f"xmm{found[2]}", (1 << (128 if found[1] == "x" else 256)) - 1
    if found := re.fullmatch(r"(r\d+)([dwb]?)", name):
        return found[1], (1 << {"": 64, "d": 32, "w": 16, "b": 8}[found[2]]) - 1
    if found := re.fullmatch(r"([abcd])([lh])", name):
        return f"r{found[1]}x", 0xFF if found[2] == "l" else 0xFF00
    if found := re.fullmatch(r"([re]?)([abcd]x|[sd]i|[bs]p)(l?)", name):
        bits = 8 if found[3] else {"r": 64, "e": 32, "": 16}[found[1]]
        return f"r{found[2]}", (1 << bits) - 1
    return None


def arm_register(name: str) -> tuple[str, int] | None:
    if found := re.fullmatch(r"([xw])(\d+)", name):
        return f"x{found[2]}", (1 << {"x": 64, "w": 32}[found[1]]) - 1
    if found := re.fullmatch(r"([vzqdshb])(\d+)(\..*)?", name):
        bits = {"v": 128, "z": 128, "q": 128, "d": 64, "s": 32, "h": 16, "b": 8}[found[1]]
        return f"v{found[2]}", (1 << bits) - 1
    return None


def sources(arch: str, text: str) -> list[tuple[str, int]]:
    """The registers that an instruction, as objdump prints it, computes its result from.

    Every register operand counts, the destination too, unless the instruction is known to
    overwrite its destination or to ignore its operands. The flags do not count here:
    Binary.flag_readers follows them.
    """
    text = re.sub(r"\s*(#\s|//|<).*", "", text).replace("\t", " ")
    if arch == "x86_64":
        text = re.sub(r"^((lock|rep\w*|notrack|data16|cs|addr32) +)+", "", text)
        mnemonic, _, rest = text.partition(" ")
        operands = re.split(r",(?![^(]*\))", rest.strip())
        if X86_CONSTANT.match(mnemonic) and operands[0] == operands[1]:
            return []
        if re.fullmatch(r"nop[wl]?", mnemonic):
            return []
        implied = []
        if X86_READS_RAX.match(mnemonic) or (
            len(operands) == 1 and re.fullmatch(r"i?mul[bwlq]?", mnemonic)
        ):
            implied = ["rax"]
        elif X86_READS_FOUR.match(mnemonic):
            implied = ["rax", "rbx", "rcx", "rdx"]
        elif mnemonic == "mulx":
            implied, operands = ["rdx"], operands[:1] + operands[2:]
        if X86_OVERWRITES.match(mnemonic) or (
            len(operands) > 2 and X86_OVERWRITES_OF_THREE.match(mnemonic)
        ):
            operands = operands[:-1]
        names = re.findall(r"%(\w+)", ",".join(operands)) + implied
        found = [x86_register(name) for name in names]
        if mnemonic in X86_COUNT_BITS:
            found[0] = shift_count(arch, text)
    else:
        mnemonic, _, rest = text.partition(" ")
        names = re.findall(r"[\w.]+", rest)
        for first, last in re.findall(r"\{[vz](\d+)\.\w+-[vz](\d+)", rest):
            count = (int(last) - int(first)) % 32
            names += [f"v{(int(first) + i) % 32}" for i in range(1, count)]
        # The vector forms of orr and bic with an immediate change their one register.
        if ARM_OVERWRITES.match(mnemonic) and not re.match(r"(orr|bic) v[\w.]+, #", text):
            names = names[1:]
        found = map(arm_register, names)
    return [register for register in found if register]


def shift_count(arch: str, text: str) -> tuple[str, int] | None:
    """The register that holds the count of a shift, if the instruction is one and has one."""
    mnemonic, _, rest = text.replace("\t", " ").partition(" ")
    operands = [o.strip() for o in re.split(r",(?![^(]*\))", rest)]
    if not SHIFTS[arch].match(mnemonic) or len(operands) < 2:
        return None
    if arch == "aarch64":
        return arm_register(operands[-1])
    count = x86_register(operands[0][1:]) if operands[0].startswith("%") else None
    if count and mnemonic in X86_COUNT_BITS:
        return count[0], X86_COUNT_BITS[mnemonic]
    return count


def flow(arch: str, text: str) -> tuple[set[str], set[str]]:
    """The registers that an instruction reads and those that it writes, as far as it names them.

    A move reads neither its destination nor the registers of an address.
    """
    read = {name for name, _ in sources(arch, text)}
    text = re.sub(r"\s*(#\s|//|<).*", "", text).replace("\t", " ")
    mnemonic, _, rest = text.partition(" ")
    if arch == "x86_64":
        operands = re.split(r",(?![^(]*\))", rest.strip())
        found = [x86_register(o[1:]) if o[:1] == "%" else None for o in operands]
        count = 2 if mnemonic in ("mulx", "xchg") else 1
        written, others = found[-count:], found[:-count]
        if mnemonic in ("mul", "imul") and len(operands) == 1:
            written = [("rax", 0), ("rdx", 0)]
    else:
        named = re.sub(r", \[.*", "", rest)
        found = [arm_register(name) for name in re.findall(r"[\w.]+", named)]
        for first, last in re.findall(r"\{v(\d+)\.\w+-v(\d+)", named):
            found += [(f"v{i}", 0) for i in range(int(first), int(last))]
        count = len(found) if mnemonic.startswith("ld") else 1
        written, others = found[:count], found[count:]
    if WRITE_NO_REGISTER[arch].match(mnemonic):
        written = []
    # A move to one lane keeps the others.
    if MOVES[arch].match(mnemonic) and not re.match(r"[^,]*\]", rest):
        read = {register[0] for register in others if register}
    return read, {register[0] for register in written if register}


class Tools:
    """Each tool is taken from a folder of its name under --tools, or else from the system."""

    def __init__(self, directory: Path | None, out: Path) -> None:
        self.directory = directory
        self.out = out
        self.building = threading.Lock()
        self.built: dict[str, Path] = {}
        self.suppressions = out / "wipe.supp"
        self.suppressions.write_text(SUPPRESSIONS)

    def tracer(self, arch: str) -> Path:
        with self.building:
            if arch not in self.built:
                gcc, path = self.tool(arch, "gcc"), self.out / f"trace-{arch}"
                flags = KIT / {"x86_64": "x86step", "aarch64": "armstep"}[arch] / "flags.mk"
                words = run("make", "-s", "-f", flags, "--eval=show:;@echo $(STEP)", f"CC={gcc}", "show")
                run(gcc, *words.split(), "-Werror", f"-I{KIT}", HERE / "trace.c", "-o", path)
                self.built[arch] = path
        return self.built[arch]

    def table(self) -> Path:
        """The program that decodes an x86-64 binary for the tracer."""
        with self.building:
            if "table" not in self.built:
                folder = self.out / "target" / "table"
                manifest = f"--manifest-path={KIT / 'x86step/Cargo.toml'}"
                run("cargo", "build", "--locked", "--release", manifest, f"--target-dir={folder}")
                self.built["table"] = folder / "release/x86step-table"
        return self.built["table"]

    @cache
    def library(self, arch: str) -> set[str]:
        """The names that the static C library and the compiler's library define."""
        names = set()
        for archive in ("libc.a", "libgcc_eh.a", "libgcc.a"):
            path = run(self.tool(arch, "gcc"), f"-print-file-name={archive}").strip()
            listing = run(self.tool(arch, "nm"), "--defined-only", path)
            rows = (line.split() for line in listing.splitlines())
            names |= {r[2] for r in rows if len(r) == 3 and r[1] in "tTwWi"}
        return names

    def prefix(self, package: str) -> Path | None:
        if self.directory and (self.directory / package).is_dir():
            return self.directory / package
        return None

    def find(self, package: str, *names: str) -> str:
        prefix = self.prefix(package)
        for name in names:
            if found := shutil.which(name, path=str(prefix / "bin") if prefix else None):
                return found
        raise Failure(f"{names[0]} is neither under --tools as {package}/bin nor on PATH")

    def tool(self, arch: str, name: str) -> str:
        package = f"{'gcc' if name == 'gcc' else 'binutils'}-{arch}"
        if arch == "x86_64":
            return self.find(package, name)
        return self.find(package, f"aarch64-unknown-linux-gnu-{name}", f"aarch64-linux-gnu-{name}")

    def emulator(self, arch: str) -> str:
        return self.find("qemu", f"qemu-{arch}")

    def qemu(self, arch: str, configuration: str) -> list[str | Path]:
        if arch == "x86_64":
            return []
        cpu = CONFIGURATIONS[arch][configuration]
        return [self.emulator(arch), "-cpu", cpu, "-L", self.aarch64_root]

    @cached_property
    def aarch64_root(self) -> Path:
        """Where qemu looks first for the C library, and valgrind for its detached symbols."""
        library = run(self.tool("aarch64", "gcc"), "-print-file-name=libc.so.6").strip()
        folder, root = Path(library).resolve().parent, self.out / "aarch64-root"
        shutil.rmtree(root, ignore_errors=True)
        (root / "usr/lib").mkdir(parents=True)
        (root / "lib").symlink_to(folder)
        (root / "usr/lib/debug").symlink_to(folder / "debug")
        return root


class Binary:
    """The harness linked with one build of the library for one architecture."""

    def __init__(
        self, tools: Tools, arch: str, path: Path, source: Path, faulty: bool = False
    ) -> None:
        self.tools, self.arch, self.path, self.source = tools, arch, path, source
        self.faulty = faulty
        self.copies: dict[str, Binary] = {}
        self.copying = threading.Lock()
        self.static = self  # build sets the static link

    @cached_property
    def symbols(self) -> dict[str, tuple[int, int]]:
        listing = run(self.tools.tool(self.arch, "nm"), "-S", "--defined-only", self.path)
        rows = (line.split() for line in listing.splitlines())
        return {r[3]: (int(r[0], 16), int(r[1], 16)) for r in rows if len(r) == 4}

    @cached_property
    def library(self) -> dict[int, tuple[int, set[str]]]:
        """The functions of the C library in a static link: start, end and names."""
        own = self.tools.library(self.arch)
        names: dict[int, set[str]] = {}
        for line in run(self.tools.tool(self.arch, "nm"), "--defined-only", self.path).splitlines():
            address, kind, name = line.split()
            if kind in "tTwWi" and not name.startswith("$"):
                names.setdefault(int(address, 16), set()).add(name)
        starts = sorted(names)
        return {a: (b, names[a]) for a, b in zip(starts, starts[1:]) if names[a] <= own}

    @cached_property
    def options(self) -> list[str]:
        """What the tracer is told of the binary."""
        ranges = {
            "routines": [(a, b) for a, b, _ in self.routines],
            "library": [(a, b) for a, (b, _) in self.library.items()],
        }
        words = [f"{n}=0x{self.symbols[f'ct_{n}'][0]:x}" for n in ("begin", "end")]
        for name, pairs in ranges.items():
            file = self.path.with_name(f"{self.path.name}.{name}")
            file.write_bytes(b"".join(struct.pack("<QQ", *p) for p in pairs))
            words.append(f"{name}={file}")
        if self.arch == "x86_64":
            file = self.path.with_name(f"{self.path.name}.table")
            run(self.tools.table(), self.path, file)
            words.append(f"table={file}")
        return words

    @cached_property
    def segments(self) -> list[tuple[int, int, int, int]]:
        """Flags, file offset, address and size in the file of each loaded segment."""
        data = self.path.read_bytes()
        (start,) = struct.unpack_from("<Q", data, 32)
        size, count = struct.unpack_from("<HH", data, 54)
        headers = (struct.unpack_from("<IIQQQQ", data, start + i * size) for i in range(count))
        return [(h[1], h[2], h[3], h[5]) for h in headers if h[0] == 1]

    @cached_property
    def text(self) -> int:
        (address,) = [s[2] for s in self.segments if s[0] & 1]
        return address

    def offset(self, address: int) -> int:
        (found,) = [o + address - a for _, o, a, n in self.segments if a <= address < a + n]
        return found

    @cached_property
    def routines(self) -> list[tuple[int, int, str]]:
        """Start, end and name of each assembly routine, by address."""
        end = self.text + max(s[3] for s in self.segments if s[0] & 1)
        return sorted(
            (a, a + n, name.removeprefix("fastfrodo_"))
            for name, (a, n) in self.symbols.items()
            if name.startswith("fastfrodo_") and not name.endswith("_entry") and self.text <= a < end
        )

    def routine_at(self, address: int) -> str | None:
        """The routine that holds the address. Of several names for one code, the first."""
        i = bisect.bisect_right(self.routines, (address, 1 << 64, "")) - 1
        if i < 0 or address >= self.routines[i][1]:
            return None
        return self.routines[bisect.bisect_left(self.routines, (self.routines[i][0],))][2]

    def disassemble(self, *options: str) -> dict[int, tuple[int, str]]:
        listing = run(self.tools.tool(self.arch, "objdump"), "-d", "-w", *options, self.path)
        found = re.finditer(r"^ *([0-9a-f]+):\t([0-9a-f ]+?) *\t(.*)$", listing, re.M)
        return {int(m[1], 16): (len(m[2].replace(" ", "")) // 2, m[3]) for m in found}

    @cached_property
    def instructions(self) -> dict[int, tuple[int, str]]:
        return self.disassemble()

    def mnemonic(self, address: int) -> str:
        if address not in self.instructions:
            # Data among the code can put the whole listing out of step for a while.
            bounds = f"--start-address={address}", f"--stop-address={address + 16}"
            self.instructions[address] = self.disassemble(*bounds)[address]
        words = self.instructions[address][1].split()
        return " ".join(words[:2]) if words[0] == "rep" else words[0]

    def form(self, address: int) -> str:
        """The mnemonic, with the kind of source for a broadcast."""
        name = self.mnemonic(address)
        if "broadcast" not in name:
            return name
        source = self.instructions[address][1].split()[1]
        return name + ("(register)" if source.startswith("%") else "(load)")

    def source_line(self, file: str, line: int) -> str:
        lines = (self.source / file).read_text().splitlines()
        return lines[line - 1].strip() if 0 < line <= len(lines) else "(no line)"

    def frames(self, addresses: Iterable[int]) -> dict[int, list[Frame]]:
        addresses = sorted(addresses)
        if not addresses:
            return {}
        tool = self.tools.tool(self.arch, "addr2line")
        listing = run(tool, "-afiC", "-e", self.path, *map(hex, addresses)).splitlines()
        frames: dict[int, list[Frame]] = {}
        current: list[Frame] = []
        i = 0
        while i < len(listing):
            if re.fullmatch(r"0x[0-9a-f]{16}", listing[i]):
                current = frames[int(listing[i], 16)] = []
                i += 1
                continue
            place = re.match(r"(.*):(\d+|\?)", listing[i + 1])
            assert place
            line = int(place[2]) if place[2] != "?" else 0
            current.append(Frame(listing[i], place[1] if place[1] != "??" else "", line))
            i += 2
        return frames

    def planted(self, kind: str, routine: str, argument: int | str, label: str) -> "Binary":
        """A copy in which the routine first runs the planted leak on one of its arguments.

        The routine's first instructions move to the room at the end of the leak's code, a jump
        to the leak takes their place, and the leak's last jump goes to what follows them.
        """
        entry, _ = self.symbols[f"fastfrodo_{routine}"]
        leak, size = self.symbols[f"ct_plant_{kind}_{argument}"]
        jump, room = (5, 16) if self.arch == "x86_64" else (4, 4)
        moved = 0
        while moved < jump:
            length, text = self.instructions[entry + moved]
            if re.search(r"%rip|<|^(j|call|ret|b\b|bl|cb|tb|adr)", text):
                raise Failure(f"the first instructions of {routine} cannot be moved: {text}")
            moved += length
        assert moved <= room

        def jump_code(source: int, target: int) -> bytes:
            if self.arch == "x86_64":
                return b"\xe9" + struct.pack("<i", target - source - 5)
            return struct.pack("<I", 0x1400_0000 | (target - source) // 4 & 0x03FF_FFFF)

        data = bytearray(self.path.read_bytes())
        at, last = self.offset(entry), leak + size - jump
        slot = self.offset(last - room)
        data[slot : slot + moved] = data[at : at + moved]
        data[slot + room : slot + room + jump] = jump_code(last, entry + moved)
        data[at : at + jump] = jump_code(entry, leak)
        path = self.path.with_name(f"{self.path.name}.{label}.{kind}.{routine}.{argument}")
        path.write_bytes(data)
        path.chmod(0o755)
        return Binary(self.tools, self.arch, path, self.source, True)

    def redirected(self, instead: dict[str, str], label: str) -> "Binary":
        """A copy in which each named routine jumps to another at its entry, made once a label."""
        with self.copying:
            if label not in self.copies:
                copy = self.copies[label] = self.redirect(instead, label)
                _ = copy.routines, copy.instructions
        return self.copies[label]

    def redirect(self, instead: dict[str, str], label: str) -> "Binary":
        data = bytearray(self.path.read_bytes())
        for routine, other in instead.items():
            entry = self.symbols[f"fastfrodo_{routine}"][0]
            distance = self.symbols[f"fastfrodo_{other}"][0] - entry
            if self.arch == "x86_64":
                struct.pack_into("<Bi", data, self.offset(entry), 0xE9, distance - 5)
            else:
                code = 0x1400_0000 | distance // 4 & 0x03FF_FFFF
                struct.pack_into("<I", data, self.offset(entry), code)
        path = self.path.with_name(f"{self.path.name}.{label}")
        path.write_bytes(data)
        path.chmod(0o755)
        return Binary(self.tools, self.arch, path, self.source)

    def without_dit(self) -> "Binary":
        """A copy in which no instruction sets the DIT mode."""
        data = bytearray(self.path.read_bytes())
        for address, (_, text) in self.instructions.items():
            if text.split() == ["msr", "dit,", "#0x1"]:
                struct.pack_into("<I", data, self.offset(address), 0xD503_201F)
        path = self.path.with_name(f"{self.path.name}.no-dit")
        path.write_bytes(data)
        path.chmod(0o755)
        return Binary(self.tools, self.arch, path, self.source, True)

    def without_mxcsr(self) -> "Binary":
        """A copy in which no instruction loads MXCSR."""
        data = bytearray(self.path.read_bytes())
        for address, (length, text) in self.instructions.items():
            if text.startswith("vldmxcsr"):
                at = self.offset(address)
                data[at : at + length] = b"\x90" * length
        path = self.path.with_name(f"{self.path.name}.no-mxcsr")
        path.write_bytes(data)
        path.chmod(0o755)
        return Binary(self.tools, self.arch, path, self.source, True)

    @cached_property
    def records(self) -> list[str]:
        """How far from the harness's table the library records the features, the core and registers."""
        if self.arch != "x86_64":
            return []
        (features,) = [s for n, s in self.symbols.items() if n.endswith("x86_648DETECTED")]
        (core,) = [s for n, s in self.symbols.items() if "x86_649MICROARCH" in n]
        (wide,) = [s for n, s in self.symbols.items() if "20EXTENDED_VECTOR_FILE" in n]
        assert features[1] == 20 and features[0] % 4 == 0 and core[1] == wide[1] == 1
        table = self.symbols["CT_TABLE"][0]
        return [str(s[0] - table) for s in (features, core, wide)]

    def memcheck(self, configuration: str, case: str) -> Counter[tuple[str, Site]]:
        xml = self.path.with_name(f"{self.path.name}.{configuration}.{case}.xml")
        # Without the first option valgrind drops a load whose value is overwritten unused, and
        # its address goes unchecked.
        options = [
            "--command-line-only=yes",
            "--px-default=allregs-at-each-insn",
            "--error-limit=no",
            "--leak-check=no",
            "--read-inline-info=yes",
            "--num-callers=12",
            "--default-suppressions=no",
            f"--suppressions={self.tools.suppressions}",
            "--xml=yes",
            f"--xml-file={xml}",
        ]
        program = [self.path, "memcheck", configuration, case, *self.records]
        if self.arch == "x86_64":
            run(self.tools.find("valgrind-x86_64", "valgrind"), *options, *program)
        else:
            # The launcher would start the tool with execve, which leaves qemu.
            valgrind = self.tools.prefix("valgrind-aarch64")
            if not valgrind:
                raise Failure("--tools has no valgrind-aarch64, a valgrind built for aarch64")
            lib = valgrind / "libexec/valgrind"
            env = {
                "VALGRIND_LAUNCHER": str(valgrind / "bin/valgrind"),
                "VALGRIND_LIB": str(lib),
            }
            tool = [lib / "memcheck-arm64-linux", "--tool=memcheck"]
            run(*self.tools.qemu(self.arch, configuration), *tool, *options, *program, env=env)
        seen: Counter[tuple[str, Site]] = Counter()
        for kind, count, frames in parse_memcheck(xml.read_text()):
            seen[kind, site_of(frames, self.source_line)] += count
        return seen

    def trace(
        self, configuration: str, case: str, expected: dict, values: bool = False, *more: str
    ) -> Trace:
        out = self.path.with_name(
            f"{self.path.name}.{configuration}.{case}.{'values' if values else 'trace'}{len(more)}"
        )
        mode = "values" if values else "trace"
        options = [*self.options, f"out={out}", f"runs={COMPARED[mode] + 2}", *more]
        if values:
            options += ["values=1"] + ["brief=1"] * bool(expected.get("brief-values"))
        run(
            *self.tools.qemu(self.arch, configuration),
            self.tools.tracer(self.arch),
            *options,
            "--",
            self.path,
            mode,
            configuration,
            case,
            *self.records,
            env=ALLOCATOR if expected.get("uncached-allocator") else None,
        )
        trace = parse_trace(out.read_text())
        compared = trace.same + len(trace.differs)
        if compared != COMPARED[mode] or not trace.executed:
            raise Failure(f"the tracer compared {compared} runs in {out}")
        if len(trace.registers) != REGISTERS[self.arch]:
            raise Failure(f"the tracer watched other registers: {trace.registers}")
        return trace

    def flag_readers(self, start: int, executed: set[int]) -> set[int]:
        """The executed instructions that may read flags that the one at start sets."""
        setters = FLAG_SETTERS[self.arch]
        name = self.mnemonic(start)
        if not setters.match(name) and not X86_PARTIAL_SETTERS.match(name):
            return set()
        found, seen, left = set(), set(), [start + self.instructions[start][0]]
        while left:
            address = left.pop()
            if address in seen or address not in executed:
                continue
            seen.add(address)
            name = self.mnemonic(address)
            length, text = self.instructions[address]
            if FLAG_READERS[self.arch].match(name):
                found.add(address)
            if setters.match(name) or re.match(r"(call|ret|blr?$)", name):
                continue
            left.append(address + length)
            if target := re.match(r"(j|b|cb|tb)\S*\s.*?\b([0-9a-f]+) <", text):
                left.append(int(target[2], 16))
        return found

    def derived(self, starts: set[int], executed: set[int]) -> dict[int, set[str]]:
        """The registers that hold, before each executed instruction, what those at starts wrote
        or a value computed from it. Values are not followed through memory, into a call or
        past a return."""
        held: dict[int, set[str]] = {}
        left = list(starts)
        while left:
            address = left.pop()
            name = self.mnemonic(address)
            length, text = self.instructions[address]
            before = held.get(address, set())
            read, written = flow(self.arch, text)
            following = [] if name in ("jmp", "b", "br", "ret") else [address + length]
            target = re.match(r"(j|b|cb|tb)\S*\s.*?\b([0-9a-f]+) <", text)
            if name in ("call", "bl", "blr"):
                after, target = set(filter(KEPT_BY_CALLS.match, before)), None
            elif address in starts or before & read:
                after = before | written
            else:
                after = before - written
            if target:
                following.append(int(target[2], 16))
            for other in following:
                if other not in executed or self.routine_at(other):
                    continue
                if after - held.setdefault(other, set()):
                    held[other] |= after
                    left.append(other)
        return held

    def computing(self, trace: Trace, follow: bool = False) -> dict[int, tuple[str, Site]]:
        """The instructions that touch a differing value and do more than move it. With follow,
        also those that read their results, which may be the same in every run."""

        def differs(masks: dict[str, int], name: str, bits: int) -> bool:
            return bool(masks.get(name, 0) & bits)

        addresses, counts = set(trace.values), set()
        for address, masks in trace.before.items():
            self.mnemonic(address)
            text = self.instructions[address][1]
            if any(differs(masks, *register) for register in sources(self.arch, text)):
                addresses.add(address)
            count = shift_count(self.arch, text)
            if count and differs(masks, *count):
                counts.add(address)
        for address in trace.values:
            # A vector shift may read its count from memory.
            shift = SHIFTS[self.arch].match(self.mnemonic(address))
            if shift and re.match(r"v\S+\s+[^$%]", self.instructions[address][1]):
                counts.add(address)
        if follow:
            moves = MOVES[self.arch]
            starts = {a for a in addresses if not moves.match(self.mnemonic(a))}
            for address, held in self.derived(starts, trace.executed).items():
                name, text = self.mnemonic(address), self.instructions[address][1]
                # Memcheck reports the branches.
                if held & flow(self.arch, text)[0] and not re.match("[ct]bn?z", name):
                    addresses.add(address)
                count = shift_count(self.arch, text)
                if count and count[0] in held:
                    counts.add(address)
        for address in list(addresses):
            addresses |= self.flag_readers(address, trace.executed)
        addresses = {a for a in addresses if not MOVES[self.arch].match(self.mnemonic(a))}
        return {
            a: (
                self.mnemonic(a) + " by a differing count" * (a in counts),
                site_of(frames, self.source_line),
            )
            for a, frames in self.frames(addresses).items()
        }


def build(tools: Tools, workspace: Path, out: Path, arch: str, name: str, locked: bool) -> Binary:
    target = f"{arch}-unknown-linux-gnu"
    config = tomllib.loads((workspace / ".cargo/config.toml").read_text())
    profile = {"debug": "limited"} | BUILDS[name]
    env = {f"CARGO_PROFILE_RELEASE_{k.upper().replace('-', '_')}": v for k, v in profile.items()}
    env["CARGO_TARGET_DIR"] = env["CARGO_BUILD_BUILD_DIR"] = str(out / "target" / f"{arch}-{name}")
    command = ["cargo", "build", "--release", "-p", "fastfrodo", "--target", target]
    command += ["--message-format=json"] + (["--locked"] if locked else [])
    messages = [json.loads(m) for m in run(*command, cwd=workspace, env=env).splitlines()]
    files = [Path(f) for m in messages for f in m.get("filenames", [])]
    (library,) = [f for f in files if re.fullmatch(r"libfastfrodo(-\w+)?\.rlib", f.name)]
    path = out / f"{arch}-{name}" / "harness"
    shutil.rmtree(path.parent, ignore_errors=True)
    path.parent.mkdir(parents=True)
    flags = ["--edition=2024", f"--target={target}", "-Copt-level=3"]
    flags += config["target"][target]["rustflags"]
    flags += [f"-C{'debuginfo' if k == 'debug' else k}={v}" for k, v in profile.items()]
    flags += [f"-Clinker={tools.tool(arch, 'gcc')}", f"--extern=fastfrodo={library}"]
    flags += sorted({f"-Ldependency={f.parent}" for f in files if f.suffix in (".rlib", ".so")})
    run("rustc", *flags, HERE / "harness.rs", "-o", path, cwd=workspace)
    binary = Binary(tools, arch, path, workspace / "src")
    # A second build, linked statically at fixed addresses.
    flags += ["-Ctarget-feature=+crt-static", "-Clink-args=-static -no-pie"]
    run("rustc", *flags, HERE / "harness.rs", "-o", path.with_name("static"), cwd=workspace)
    binary.static = Binary(tools, arch, path.with_name("static"), workspace / "src")
    # Read once, before several threads ask.
    _ = binary.routines, binary.instructions, binary.static.instructions, binary.static.options
    return binary


def configurations(arch: str, expected: dict) -> list[str]:
    return [
        configuration
        for configuration in CONFIGURATIONS[arch]
        if configuration in expected["routines"]
    ]


def validate(expected: dict) -> None:
    if set(expected["routines"]) != {t for names in CONFIGURATIONS.values() for t in names}:
        raise Failure("routines has to name each configuration of CONFIGURATIONS and no other")
    if unknown := set(expected) - set(KEYS) - SETTINGS:
        raise Failure(f"the file has the unknown keys {unknown}")
    by_configuration = [expected["under-valgrind"]]
    by_configuration += [plant["routine"] for plant in expected["plant"]]
    if unknown := {t for names in by_configuration for t in names} - set(expected["routines"]):
        raise Failure(f"routines has no list for the configurations {unknown}")
    for table, keys in KEYS.items():
        for entry in expected.get(table, []):
            unknown = set(entry) - keys
            unknown |= {k for p in entry.get("places", []) for k in p} - PLACE
            if unknown:
                raise Failure(f"an entry of {table} has the unknown keys {unknown}")


def check_memcheck(binary: Binary, configuration: str, case: str, expected: dict) -> list[str]:
    if instead := expected["under-valgrind"].get(configuration):
        binary = binary.redirected(instead, f"{configuration}-valgrind")
    return unexpected_reports(case, binary.memcheck(configuration, case), expected)


def check_trace(binary: Binary, configuration: str, case: str, expected: dict) -> list[str]:
    problems, binary = [], binary.static
    trace = binary.trace(configuration, case, expected)
    places = {int(a, 16) for a in trace.differs}
    for address, frames in binary.frames(places).items():
        where = binary.routine_at(address) or site_of(frames, binary.source_line)
        problems.append(f"the runs part at {address:x}, in {where}")
    routines = {r for a in trace.executed if (r := binary.routine_at(a))}
    REACHED.update((binary.path.parent, configuration, r) for r in routines)
    routines -= set(expected["routines"][configuration]) | set(expected["hash-routines"])
    for routine in sorted(routines):
        problems.append(f"runs {routine}, which is not listed for the configuration")
    # The library has versions of a function for several processors, as __memcpy_generic.
    listed = re.compile(rf"({(n := '|'.join(expected['library-calls']))})$|__({n})_(?!chk)")
    for address in sorted(trace.called):
        _, names = binary.library.get(address, (0, {hex(address)}))
        if not any(map(listed.match, names)):
            problems.append(f"calls {min(names)} of the C library, which is not listed")
    refused = [a for a in trace.executed if REFUSED.match(binary.mnemonic(a))]
    for address, frames in binary.frames(refused).items():
        where = binary.routine_at(address) or site_of(frames, binary.source_line)
        problems.append(f"executes {binary.mnemonic(address)} in {where}")
    return problems


def check_values(binary: Binary, configuration: str, case: str, expected: dict) -> list[str]:
    binary = binary.static
    trace = binary.trace(configuration, case, expected, True)
    if trace.differs:
        return ["the runs part, so their values cannot be compared"]
    problems = set()
    follow = any(e.get("everywhere") for e in expected["computes"])
    computing = binary.computing(trace, follow)
    if not binary.faulty:
        folder = binary.path.parent
        TOUCHED.update((folder, "computes", binary.form(a)) for a in computing)
        TOUCHED.update((folder, "moves", binary.form(a)) for a in trace.values - set(computing))
        if binary.arch == "x86_64":
            listed = expected["intel-listed"]
            moves = {a for a in trace.values - set(computing) if binary.mnemonic(a) not in listed}
            sites = {a: site_of(f, binary.source_line) for a, f in binary.frames(moves).items()}
            sites |= {a: site for a, (_, site) in computing.items()}
            UNLISTED.update(
                (binary.form(a), f"{site.file}:{site.function}" if site.function else "(other)")
                for a, site in sites.items()
                if binary.mnemonic(a) not in listed
            )
    for address, (mnemonic, site) in computing.items():
        entries = [
            e
            for e in expected["computes"]
            if (e["cases"] == "all" or case in e["cases"])
            and mnemonic in e["instructions"]
            and matches(site, e)
        ]
        if not entries:
            problems.add(f"{mnemonic} computes on a differing value at {site}")
        elif (
            configuration in DIT_CONFIGURATIONS
            and address in trace.plain
            and not any(fnmatchcase(case, p) for p in entries[0].get("public", []))
        ):
            problems.add(f"{mnemonic} runs without the DIT mode at {site}")
    if configuration in DIT_CONFIGURATIONS:
        routines = {r for a in trace.plain if (r := binary.routine_at(a))}
        if case in expected["hashes-a-message"]:
            routines -= set(expected["hash-routines"])
        problems |= {f"{r} is entered without the DIT mode" for r in routines}
    if binary.arch == "x86_64":
        routines = {r for a in trace.plain if (r := binary.routine_at(a))}
        patterns = expected.get("multiplying-routines", [])
        routines = {r for r in routines if any(fnmatchcase(r, p) for p in patterns)}
        problems |= {f"{r} is entered with another MXCSR than 0x1FBF" for r in routines}
    return sorted(problems)


WAYS = {"memcheck": check_memcheck, "trace": check_trace, "values": check_values}


def check_case(binary: Binary, configuration: str, case: str, expected: dict) -> list[str]:
    return [
        f"{way}: {problem}"
        for way in WAYS
        if way != "memcheck" or configuration not in NO_MEMCHECK
        for problem in WAYS[way](binary, configuration, case, expected)
    ]


def check_reached(
    binary: Binary, configuration: str, expected: dict, jobs: list[Future]
) -> list[str]:
    """The cases between them run each routine listed, so the library chose as the list has it."""
    wait(jobs)
    return [
        f"no case runs {routine}"
        for routine in expected["routines"][configuration]
        if (binary.path.parent, configuration, routine) not in REACHED
    ]


def check_without_dit(binary: Binary, case: str, expected: dict) -> list[str]:
    problems = check_values(binary.static.without_dit(), DIT_CONFIGURATIONS[0], case, expected)
    wanted = ("is entered without the DIT mode", "runs without the DIT mode")
    if all(any(words in p for p in problems) for words in wanted):
        return []
    return ["values missed that the DIT mode is never set"]


def check_without_mxcsr(binary: Binary, configuration: str, expected: dict) -> list[str]:
    problems = check_values(
        binary.static.without_mxcsr(), configuration, expected["without-dit"], expected
    )
    if any("with another MXCSR" in p for p in problems):
        return []
    return ["values missed that MXCSR is never loaded"]


def check_stepper(binary: Binary, configuration: str, case: str, expected: dict) -> list[str]:
    """The x86-64 stepper agrees with the kernel's single steps, and its accesses with the pages."""
    trace = binary.static.trace(configuration, case, expected, True, "kernel=1", "tries=1")
    steps, followed, tried = trace.followed
    STEPPED.append(trace.followed)
    return [] if steps - followed < 100 < tried else [f"{followed} of {steps} steps, {tried} tried"]


def check_bytes(binary: Binary, expected: dict) -> list[str]:
    """The listed routines are in both links with the bytes that their records have, and so is
    each routine of lean/kernels.toml that the binary holds."""
    names = {
        r
        for configuration in configurations(binary.arch, expected)
        for r in expected["routines"][configuration]
    }
    lean = HERE.parents[1] / "lean"
    problems = []
    for link in (binary, binary.static):
        symbols, data = {f"fastfrodo_{n}" for n in names}, link.path.read_bytes()
        for own in tomllib.loads((lean / "kernels.toml").read_text())["kernel"]:
            if own["arch"] == link.arch and own["symbol"] in link.symbols:
                symbols.discard(own["symbol"])
                address, size = link.symbols[own["symbol"]]
                code = data[link.offset(address) :][:size]
                if hashlib.sha256(code).hexdigest() != own["sha256"]:
                    problems.append(f"{own['symbol']} is not as lean/kernels.toml has it")
        problems += [f"{s} has no record, or is not in the binary" for s in sorted(symbols)]
    return problems


def check_plant(
    binary: Binary, configuration: str, plant: dict, kind: str, expected: dict
) -> list[str]:
    routine, argument, case = plant["routine"][configuration], plant["argument"], plant["case"]
    name = f"ct_plant_{kind}_{argument}"
    problems = []
    for way in LEAKS[kind]:
        if way == "memcheck" and configuration in NO_MEMCHECK:
            continue
        instead = expected["under-valgrind"].get(configuration, {}) if way == "memcheck" else {}
        # Two plants may share a routine and an argument, so each has its own copy.
        label = f"{configuration}.{case}.{way}"
        link = binary if way == "memcheck" else binary.static
        if instead:
            link = link.redirected(instead, f"{configuration}-valgrind")
        planted = link.planted(kind, instead.get(routine, routine), argument, label)
        found = WAYS[way](planted, configuration, case, expected)
        if not any(name in p and re.search(SIGNS.get(kind, ""), p) for p in found):
            problems.append(f"{way} missed the leak, planted at argument {argument}")
    return problems


def plan(
    arch: str, name: str, expected: dict, only: list[str] | None, cases: list[str] | None
) -> Iterator[tuple[str, str, Callable[..., list[str]], tuple]]:
    """The checks of one build: kind, label, function and its arguments after the binary."""
    yield "routines", "linked bytes", check_bytes, (expected,)
    if DIT_CONFIGURATIONS[0] in CONFIGURATIONS[arch] and not cases:
        case = expected["without-dit"]
        label = f"{DIT_CONFIGURATIONS[0]} {case}, DIT mode removed"
        yield "planted", label, check_without_dit, (case, expected)
    if arch == "x86_64" and "multiplying-routines" in expected and not cases:
        configuration = configurations(arch, expected)[0]
        label = f"{configuration}, loads of MXCSR removed"
        yield "planted", label, check_without_mxcsr, (configuration, expected)
    for configuration in configurations(arch, expected):
        if configuration not in (only or [configuration]):
            continue
        for case in cases or expected["cases"]:
            yield "cases", f"{configuration} {case}", check_case, (configuration, case, expected)
        if cases:
            continue
        for case in expected["stepper"] if (arch, name) == ("x86_64", "release") else []:
            label = f"{configuration} {case} steps as the kernel does"
            yield "stepper", label, check_stepper, (configuration, case, expected)
        label = f"{configuration} runs each listed routine"
        yield "routines", label, check_reached, (configuration, expected)
        for plant in expected["plant"]:
            if name != "release" and not plant.get("every-build"):
                continue
            if configuration not in plant["routine"]:
                continue
            for kind in plant["kinds"]:
                label = f"{plant['case']}, {kind} leak planted in {plant['routine'][configuration]}"
                arguments = (configuration, plant, kind, expected)
                yield "planted", f"{configuration} {label}", check_plant, arguments


def verdict(kinds: Iterable[str], failed: int) -> str:
    count = Counter(kinds)
    return (
        f"check.py: {count.total() - failed} of {count.total()} checks passed "
        f"({count['cases']} cases, {count['planted']} planted faults, "
        f"{count['routines']} of the routines linked and run, {count['stepper']} of the stepper)"
    )


def scope(expected: dict) -> str:
    count = sum(map(len, CONFIGURATIONS.values()))
    return (
        f"{len(expected['cases'])} cases in {count} configurations and {len(BUILDS)} builds; "
        f"trace on {COMPARED['trace'] + 1} secrets, values on {COMPARED['values'] + 1}; "
        f"{len(expected['branch'])} branches allowed"
    )


def seconds() -> float:
    used = (resource.getrusage(w) for w in (resource.RUSAGE_SELF, resource.RUSAGE_CHILDREN))
    return sum(u.ru_utime + u.ru_stime for u in used)


def versions(tools: Tools) -> str:
    def version(command: str) -> str:
        found = re.search(r"\d+\.\d+(\.\d+)?", run(command, "--version"))
        return found[0] if found else "?"

    found = {
        "rustc": version("rustc"),
        "qemu": version(tools.emulator("aarch64")),
        "valgrind": version(tools.find("valgrind-x86_64", "valgrind")),
        "gcc": version(tools.tool("x86_64", "gcc")),
        "binutils": version(tools.tool("x86_64", "objdump")),
    }
    return ", ".join(f"{k} {v}" for k, v in found.items())


def fingerprint(binary: Binary, expected: Path) -> str:
    """What a part was made from: binaries, tracer, decoder, lists and the versions of the tools."""
    tools = binary.tools
    files = [binary.path, binary.static.path, tools.tracer(binary.arch), Path(__file__), expected]
    files.append(HERE.parents[1] / "lean/kernels.toml")
    used = versions(tools)
    if binary.arch == "x86_64":
        files.append(tools.table())
    elif valgrind := tools.prefix("valgrind-aarch64"):
        used += re.findall(r"define VERSION (.*)", (valgrind / "include/valgrind/config.h").read_text())[0]
    return hashlib.sha256(b"".join(f.read_bytes() for f in files) + used.encode()).hexdigest()


def join(binaries: list[Binary], expected: Path, files: list[Path]) -> tuple[list[str], int, float]:
    """The kinds of checks, failures and processor time of the parts, one for each build."""
    parts = {part["of"]: part for part in (json.loads(f.read_text()) for f in files)}
    kinds, failed, time = [], 0, 0.0
    for binary in binaries:
        part = parts.get(fingerprint(binary, expected))
        if not part:
            raise Failure(f"no part was made from {binary.path.parent.name} as it is built here")
        kinds, failed, time = kinds + part["kinds"], failed + part["failed"], time + part["seconds"]
        TOUCHED.update((binary.path.parent, *t) for t in part["touched"])
        UNLISTED.update(map(tuple, part["unlisted"]))
        STEPPED.extend(part["stepped"])
    return kinds, failed, time


def results(tools: Tools, binaries: list[Binary], expected: dict, last: str, time: float) -> str:
    def listing(head: str, names: Iterable[str]) -> str:
        words = f"{head}: {' '.join(sorted(names))}"
        return textwrap.fill(words, 100, subsequent_indent="    ", break_on_hyphens=False)

    model = re.search(r"model name\s*: (.*)", Path("/proc/cpuinfo").read_text())
    lines = [last, scope(expected), versions(tools)]
    lines += [f"{time / 3600:.1f} processor-hours on {model[1] if model else '?'}"]
    steps, followed, tried = map(sum, zip(*STEPPED))
    lines += [f"x86step: {followed} of {steps} steps as the kernel's, {tried} accesses tried"]
    for arch in CONFIGURATIONS:
        own = [b for b in binaries if b.arch == arch]
        routines = [r for r in own[0].routines if not r[2].endswith("_stub")]
        inside = {
            own[0].form(a) for a in own[0].instructions if any(s <= a < e for s, e, _ in routines)
        }
        lines += ["", listing(f"{arch}, all instructions of the {len(routines)} routines", inside)]
        for use in ("moves", "computes"):
            seen = [{n for f, u, n in TOUCHED if (f, u) == (b.path.parent, use)} for b in own]
            common = set.intersection(*seen)
            head = f"{arch}, outside the routines, {use} a differing value"
            lines.append(listing(f"{head.replace('computes', 'computes on')}, every build", common))
            for binary, names in zip(own, seen):
                if names - common:
                    lines.append(listing(f"  also in {binary.path.parent.name}", names - common))
        if arch == "x86_64":
            off = {n for n in inside if n.split("(")[0] not in expected["intel-listed"]}
            lines.append(listing("x86_64, not on Intel's list, in the routines", off))
            lines.append("x86_64, not on Intel's list, on a differing value outside the routines:")
            for name in sorted({n for n, _ in UNLISTED}):
                lines.append(listing(f"  {name}", (p for n, p in UNLISTED if n == name)))
    return "\n".join(lines) + "\n"


def main() -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "").splitlines()[0])
    parser.add_argument("--tools", type=Path, help="folders named as README.md says")
    parser.add_argument("--workspace", type=Path, default=HERE.parents[1] / "code")
    parser.add_argument("--out", type=Path, default=HERE / "out")
    parser.add_argument("--expected", type=Path, default=HERE / "expected.toml")
    parser.add_argument("--arch", action="append", choices=CONFIGURATIONS)
    parser.add_argument("--build", action="append", choices=BUILDS)
    parser.add_argument(
        "--configuration", action="append", choices=[t for a in CONFIGURATIONS.values() for t in a]
    )
    parser.add_argument("--case", action="append", help="these cases alone, and no planted leak")
    parser.add_argument("--join", type=Path, nargs="+", help="a part.json for each build")
    parser.add_argument("--jobs", type=int, default=len(os.sched_getaffinity(0)))
    parser.add_argument("--unlocked", action="store_true", help="let cargo write its lock file")
    args = parser.parse_args()
    if os.uname().machine != "x86_64":
        print("check.py: runs on x86-64, and emulates aarch64")
        return 2
    flags = set(Path("/proc/cpuinfo").read_text().split())
    if "x86_64" in (args.arch or CONFIGURATIONS) and not FEATURES <= flags:
        print(f"check.py: the processor lacks {' '.join(sorted(FEATURES - flags))}")
        return 2
    expected = tomllib.loads(args.expected.read_text())
    validate(expected)
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    tools = Tools(args.tools and args.tools.resolve(), out)
    if "aarch64" in (args.arch or CONFIGURATIONS):
        _ = tools.aarch64_root  # made once, before several threads ask

    def attempt(check: Callable[..., list[str]], *arguments: object) -> list[str]:
        try:
            return check(*arguments)
        except Failure as failure:
            return [str(failure)]

    jobs = []
    with ThreadPoolExecutor(args.jobs) as pool:
        workspace = args.workspace.resolve()
        builds = [
            (a, n, pool.submit(build, tools, workspace, out, a, n, not args.unlocked))
            for a in args.arch or CONFIGURATIONS
            for n in args.build or BUILDS
        ]
        binaries = [built.result() for _, _, built in builds]
        plans = [
            [(binary, *step) for step in plan(arch, name, expected, args.configuration, args.case)]
            for (arch, name, _), binary in zip(builds, binaries)
            if not args.join
        ]
        clean: dict[Binary, list[Future]] = {}
        # The builds take turns, so that short runs and long ones overlap.
        for binary, kind, label, check, more in filter(None, chain(*zip_longest(*plans))):
            if check is check_reached:
                # The pool starts jobs in order, so those that this one waits for have begun.
                more = (*more, clean.pop(binary))
            job = pool.submit(attempt, check, binary, *more)
            jobs.append((binary, kind, f"{binary.path.parent.name.replace('-', ' ', 1)} {label}", job))
            if check is check_case:
                clean.setdefault(binary, []).append(job)
        failed = 0
        for _, _, label, job in jobs:
            problems = job.result()
            print(f"{'FAILED' if problems else 'ok'}: {label}", flush=True)
            for problem in problems:
                print(f"    {problem}")
            failed += bool(problems)
    kinds, time = [kind for _, kind, _, _ in jobs], seconds()
    if not args.join and "cases" not in kinds:
        print("check.py: the options select no case")
        return 2
    if args.join:
        kinds, failed, time = join(binaries, args.expected, args.join)
    for binary in [] if args.join or args.configuration or args.case else binaries:
        own, folder = [job for job in jobs if job[0] is binary], binary.path.parent
        part = {
            "of": fingerprint(binary, args.expected),
            "kinds": [job[1] for job in own],
            "failed": sum(bool(job[3].result()) for job in own),
            "seconds": time / len(binaries),
            "touched": [t[1:] for t in TOUCHED if t[0] == folder],
            "unlisted": list(UNLISTED),
            "stepped": STEPPED if folder.name == "x86_64-release" else [],
        }
        (folder / "part.json").write_text(json.dumps(part))
    last = verdict(kinds, failed)
    print(last)
    if not (args.arch or args.build or args.configuration or args.case):
        (out / "RESULTS.txt").write_text(results(tools, binaries, expected, last, time))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
