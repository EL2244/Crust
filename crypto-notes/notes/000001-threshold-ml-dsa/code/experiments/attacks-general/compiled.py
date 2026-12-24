#!/usr/bin/env python3
"""compiled.py [PATTERN] [--write] [--keep FOLDER]  shows what the pinned compiler makes of selections on secrets.

Each case changes a copy of the source or a setting of the build, builds examples/compiled.rs in the release profile,
and watches one call on secrets. A case takes the flags of .cargo/config.toml unless its title says otherwise. The kinds of cases are these.
    check    ct.sh lists each branch, address and division that depends on a secret
    whole    the same on the example that a crate holds for ct.sh
    guided   the same on a build that is guided by a profile of the call
    trace    Valgrind's tool lackey shows the instructions and the addresses of the call on three secrets; the observer
             of addresses knows the program and sees the line of 64 bytes of each access, in order
    time     Welch's t between the times on a fixed input and on other inputs
    values   the changed code gives the same results
    jumps    the conditional jumps in the assembly of a short function for AArch64
The printed lines are compared with compiled.out, or stored there under --write. Lines that begin with "time" depend
on the machine and are not compared, and the verdict on a fixed key can move with the machine too. It needs the Valgrind that tools/ct/valgrind/build.sh builds, a processor that runs
x86-64-v3, and from rustup the target aarch64-unknown-linux-gnu and the component llvm-tools. LACKEY names another
Valgrind for the traces, and CALLS the number of timed calls (200,000 unless set). All cases take about half an hour on four cores."""
import argparse
import atexit
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

given = argparse.ArgumentParser()
given.add_argument("pattern", nargs="?", default="")
given.add_argument("--write", action="store_true")
given.add_argument("--keep")
args = given.parse_args()
home = Path(__file__).resolve().parent
code = home.parents[1]
(FLAG,), (FIRST, SECOND) = (part["rustflags"] for part in tomllib.loads((code / ".cargo/config.toml").read_text())["target"].values())
HOST = "x86_64-unknown-linux-gnu"

EMBED = "((point as u64 >> c) & 1).wrapping_neg()"
CHANGES = {
    "as built": [],
    "no barrier on the mask of a point": [("serac/src/deposits.rs", "core::hint::black_box(%s)" % EMBED, EMBED)],
    "no barrier in mldsa": [("common/mldsa/build.rs", 'println!("cargo::rustc-cfg=barrier");', "")],
    "selections by comparisons": [("moulin/core/src/pick.rs", "let past = (past.wrapping_add(absolute(past)) >> 1) as u32;", "let past = if (past as i16) < 0 { 0 } else { past as u32 };")],
    "mldsa at level 3": [("Cargo.toml", "[profile.release]\n", "[profile.release.package.mldsa]\nopt-level = 3\n\n[profile.release]\n")],
}


def run(line, where, env=None, check=True):
    done = subprocess.run(line, cwd=where, env=dict(os.environ, **(env or {})), stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if check and done.returncode:
        raise SystemExit("%s failed\n%s" % (" ".join(map(str, line)), done.stdout[-3000:]))
    return done.stdout


class Copy:
    """The workspace with one change, and its builds."""

    def __init__(self, change, lane):
        self.top = work / re.sub(r"\W+", "-", change + " " + lane)
        self.code = self.top / "code"
        changed = {}
        for file, old, new in CHANGES[change]:
            text = changed.get(file) or (code / file).read_text()
            if text.count(old) != 1:
                raise SystemExit("the change does not apply to " + file)
            changed[file] = text.replace(old, new)
        for folder, _, _ in os.walk(self.code, topdown=False):
            if not (code / Path(folder).relative_to(self.code)).is_dir():
                shutil.rmtree(folder)
        for folder, below, names in os.walk(code):
            below[:] = [b for b in below if b not in ("target", "calc", "__pycache__")]
            for path in (Path(folder, name).relative_to(code) for name in names):
                data = changed[str(path)].encode() if str(path) in changed else (code / path).read_bytes()
                # Files that stand already keep their times, so that cargo builds again only what has changed.
                if not (self.code / path).is_file() or (self.code / path).read_bytes() != data:
                    (self.code / path).parent.mkdir(parents=True, exist_ok=True)
                    (self.code / path).write_bytes(data)

    def build(self, cpu, flags, crate="attacks-general", example="compiled", features="compiled"):
        target = str(self.top / "plain")
        # The setting on lines is that of ct.sh, so that both builds give functions the names that a profile holds.
        env = {"RUSTFLAGS": "-Ctarget-cpu=%s %s" % (cpu, flags), "CARGO_TARGET_DIR": target, "CARGO_BUILD_BUILD_DIR": target, "CARGO_PROFILE_RELEASE_DEBUG": "line-tables-only"}
        run(["cargo", "rustc", "--locked", "--release", "-p", crate, "--example", example, "--features", features,
             "--target", HOST, "--", "-Crelocation-model=static"], self.code, env)
        return Path(target, HOST, "release/examples", example)

    def check(self, call, cpu, flags, level="3", lto="false", crate="attacks-general"):
        """The places that ct.sh lists: kind, file and the text of the line."""
        env = {"CALL": call, "CT_CPUS": cpu, "CT_FLAGS": flags, "CT_EXAMPLE": "compiled", "CT_FEATURES": "compiled", "CT_TARGET_DIR": str(self.top / "ct"),
               "CARGO_PROFILE_RELEASE_OPT_LEVEL": level, "CARGO_PROFILE_RELEASE_LTO": lto}
        if crate != "attacks-general":
            env.update(CT_EXAMPLE="", CT_FEATURES="")
        text = run(["bash", "ct.sh", crate], self.code, env, check=False)
        verdict = re.search(r"^%s +\S+ +(pass|FAIL)" % crate, text, re.M)
        if not re.search(r"^control on .* dead frame were seen", text, re.M) or not verdict:
            raise SystemExit("ct.sh did not run, or not under the Valgrind of common/ct\n" + text[-1500:])
        found = {(kind, os.path.normpath(path), line) for kind, path, line in re.findall(r"^    (branch|index|division|float|output)  code/(\S+):(\d+) ", text, re.M)}
        if bool(found) != (verdict[1] == "FAIL"):
            raise SystemExit("the verdict and the places disagree\n" + text[-1500:])
        read = lambda path, line: (self.code / path).read_text().splitlines()[int(line) - 1].strip() if int(line) else "(no line)"
        return sorted({"%s in %s: %s" % (kind, path, read(path, line)) for kind, path, line in found}) or ["no place"]

    def whole(self, crate, cpu, flags, level="3", lto="false"):
        """The check on the example that the crate holds for ct.sh."""
        return self.check("", cpu, flags, level, lto, crate)

    def guided(self, call, cpu):
        """The check on a build that is guided by a profile of the same call."""
        counts = self.top / "counts"
        shutil.rmtree(counts, ignore_errors=True)
        crate = (call, "ct", "") if call == "serac" else ()
        program = self.build(cpu, "--cfg valgrind %s -Cprofile-generate=%s" % (FLAG, counts), *crate)
        for key in range(1 if crate else 20):
            run([program], self.code, {"CALL": call, "KEY": str(key)})
        tool = Path(run(["rustc", "--print", "target-libdir"], self.code).strip()).parent / "bin/llvm-profdata"
        run([tool, "merge", "-o", counts / "all", counts], self.code)
        # Cargo knows the profile by its name alone.
        merged = (counts / "all").rename(self.top / (hashlib.sha256((counts / "all").read_bytes()).hexdigest()[:16] + ".profdata"))
        return (self.whole if crate else self.check)(call, cpu, "%s -Cprofile-use=%s" % (FLAG, merged))

    def trace(self, call, cpu, flags):
        program = self.build(cpu, flags)
        names = {m[2]: int(m[1], 16) for m in re.finditer(r"^(\w+) \w compiled::(\w+)$", run(["nm", "-C", program], self.code), re.M)}
        runs = [traced(program, call, key, names[call], names["done"]) for key in (1, 2, 3)]
        same = all(r[0] == runs[0][0] for r in runs)
        lines = ["instructions: " + ("one sequence on three secrets" if same else "differ")]
        if same:
            moved = [sum(a >> 6 != b >> 6 for a, b in zip(r[1], runs[0][1])) for r in runs[1:]]
            lines.append("addresses: %d and %d accesses lie in another line than on the first secret" % tuple(moved))
        if call.startswith("bound"):
            seen = [signs(data, names) for _, data in runs]
            right = [sum(a == b for a, b in zip(s, run([program], self.code, {"CALL": "signs", "KEY": str(key)}))) for key, s in zip((1, 2, 3), seen)]
            lines.append("signs of a_1 to a_127: " + ("%d, %d and %d read right from the lines" % tuple(right) if all(seen) else "no run of accesses picks one table a step"))
        return lines

    def time(self, call, cpu, flags):
        calls = os.environ.get("CALLS", "200000")
        times = run([self.build(cpu, flags)], self.code, {"CALL": call, "TIMED": calls}).split()
        lines = ["time: over %s calls the largest t against other keys is %s for a fixed key and %s for the vector 0" % (calls, *times)]
        fixed, zero = ("goes over" if float(t) > 4.5 else "stays under" for t in times)
        if call == "bound_branch" and "stays under" in (fixed, zero):
            raise SystemExit("a test misses the branch, so it is too weak on this machine: " + lines[0])
        return lines + ["time: on the vector 0 it %s the bound of 4.5" % zero, "on a fixed key it %s the bound of 4.5" % fixed]

    def values(self, call, cpu, flags):
        count = run([self.build(cpu, flags)], self.code, {"CALL": call}).strip()
        if count != {"norms": "10000", "bounds": "1000"}[call]:
            raise SystemExit("the forms agree on %s inputs alone" % count)
        return [{"norms": "the three forms give the norm on 10000 pairs of vectors", "bounds": "the four forms give the same sums on 1000 keys"}[call]]

    def jumps(self, call, cpu, flags):
        """The conditional jumps, but for those with a way that goes straight to the panic for overflow."""
        source = self.top / "short.rs"
        source.write_text("#![no_std]\n#[unsafe(no_mangle)]\npub fn short%s\n" % SHORT[call])
        text = run(["rustc", "--edition=2024", "--crate-type=lib", "-Copt-level=3", "-Coverflow-checks=on", "--target", cpu, *flags.split(), "--emit=asm=-", source], self.code)
        lines = [x for x in text.splitlines() if re.match(r"\t[a-z]|\.LBB", x)]
        panics = lambda at: "overflow" in next((x for x in lines[at:] if re.match(r"\t(b|bl|b\.\w+|[ct]bn?z|ret)\b", x)), "")
        found = [(at, m) for at, x in enumerate(lines) if (m := re.match(r"\t(b\.\w+|[ct]bn?z)\t(.*?),? ?(\.LBB\w+)$", x))]
        kept = [(m[1] + " " + m[2]).strip() for at, m in found if not panics(at + 1) and not panics(lines.index(m[3] + ":"))]
        return ["jumps, with ends of loops: %s; instructions csel: %d" % ("; ".join(kept) or "none", sum(x.startswith("\tcsel") for x in lines))]


def signs(data, names):
    """What the observer of addresses reads. The sum U_100 takes entry 201 k mod 512 for a_k, in the order of k.
    The signs past a_127 follow, since a_(256 - k) = -a_k."""
    steps = [{names[table] + 8 * (201 * k % 512) >> 6: sign for sign, table in (("+", "UP"), ("-", "DOWN"))} for k in range(1, 128)]
    seen = [a >> 6 for a in data if any(0 <= (a | 63) - names[table] < 4096 + 63 for table in ("UP", "DOWN"))]
    for at in range(len(seen) - 126):
        if all(seen[at + k] in steps[k] for k in range(127)):
            return "".join(steps[k][seen[at + k]] for k in range(127))
    return ""


def traced(program, call, key, start, end):
    """The addresses of the instructions and of the data from the start of the call to the function done."""
    line = [os.environ.get("LACKEY", "valgrind"), "--tool=lackey", "--trace-mem=yes", "--log-fd=2", str(program)]
    steps, data, on, ended = [], [], False, False
    first, last = b"I  %08x," % start, b"I  %08x," % end
    with subprocess.Popen(line, env=dict(os.environ, CALL=call, KEY=str(key)), stdout=subprocess.DEVNULL, stderr=subprocess.PIPE) as tool:
        for text in tool.stderr:
            on = on or text.startswith(first)
            if ended := text.startswith(last):
                break
            if on and text[:1] == b"I":
                steps.append(text)
            elif on and text[:2] in (b" L", b" S", b" M"):
                data.append(int(text[3:text.index(b",")], 16))
        tool.kill()
    if not (steps and ended):
        raise SystemExit("no whole trace of " + call)
    return steps, data


V1, V3, ARM = "x86-64", "x86-64-v3", "aarch64-unknown-linux-gnu"
FIXED = "(out: &mut [u32; 256], a: &[u32; 256], bit: u32) { let m = %s; for j in 0..256 { out[j] = (a[j] & m) | (out[j] & !m); } }"
SHORT = {
    "checked product": "(a: i128, b: i128) -> i128 { a * b }",
    "wrapping product": "(a: i128, b: i128) -> i128 { a.wrapping_mul(b) }",
    "mask from a chain of products": """(x: u64, e: &[u64; 64]) -> u64 { let mut r = 1u64; for j in 0..64 {
        let m = (r.wrapping_mul(e[j]).wrapping_mul(x).wrapping_mul(r).wrapping_mul(e[j]) >> 63).wrapping_neg(); r = (e[j] & m) | (x & !m); } r }""",
    "mask fixed over a loop": FIXED % "(bit & 1).wrapping_neg()",
    "mask fixed over a loop, with a barrier": FIXED % "core::hint::black_box((bit & 1).wrapping_neg())",
}
BOUNDS = ["bound_one", "bound_mask", "bound_barrier", "bound_branch"]
CASES = [("as built", "values", "bounds", V1, FLAG)]
CASES += [("as built", kind, call, cpu, FLAG) for call in BOUNDS for cpu in (V1, V3) for kind in ("trace", "check", "time")]
CASES += [("as built", "values", "norms", V3, "")]
CASES += [("as built", kind, "norm_" + form, V3, flags) for flags in ("", FLAG) for form in ("iterator", "index", "barrier") for kind in ("trace", "check")]
CASES += [("as built", kind, call, cpu, FLAG) for call in ("take_mask", "take_barrier") for cpu in (V1, V3) for kind in ("trace", "check")]
CASES += [("as built", "whole", "serac", V3, flags) for flags in (FLAG, "")]
CASES += [("no barrier on the mask of a point", "whole", "serac", V3, FLAG), ("as built", "whole", "serac", V3, FLAG, "3", "fat")]
CASES += [("as built", "check", "scores", V1, flags, level) for level in "3s1z0" for flags in (FLAG, "")]
CASES += [("selections by comparisons", "check", "scores", V1, flags, level) for level in "10" for flags in (FLAG, "")]
CASES += [("as built", "check", "stock", V1, flags, level) for level in "32s1z" for flags in (FLAG, "")]
CASES += [("no barrier in mldsa", "check", "stock", V1, flags, level) for level in "s1z" for flags in (FLAG, "")]
CASES += [("as built", "check", "remainder", V1, FLAG, level) for level in "321sz0"]
CASES += [("mldsa at level 3", "check", "stock", V1, flags, "z", lto) for lto in ("false", "fat") for flags in (FLAG, "")]
CASES += [("as built", "check", call, V3, FLAG, "3", "fat") for call in ("norm_index", "scores", "stock")]
CASES += [("as built", "guided", call, V3) for call in ("norm_index", "norm_barrier", "scores", "stock", "serac")]
CASES += [("no barrier in mldsa", "guided", "stock", V3)]
CASES += [("as built", "jumps", form, ARM, flags) for form in SHORT for flags in (FIRST + " " + SECOND, FIRST, SECOND, "")]


def title(case):
    change, kind, call, cpu, *rest = case
    flags, level, lto = (rest + [FLAG, "3", "false"][len(rest):])[:3]
    named = {"": ", no flag", FIRST: ", the first flag of the file alone", SECOND: ", the second flag of the file alone"}.get(flags, "")
    return "%s, %s: %s on %s%s%s%s" % (call, change, kind, cpu, named, "" if level == "3" else ", level " + level, "" if lto == "false" else ", optimized at link time")


def lane(case):
    return case[0], " ".join(case[1:]) if case[2] == "serac" else case[5] if len(case) > 5 else case[1]


def group(name):
    copy, printed = Copy(*name), {}
    for case in (c for c in chosen if lane(c) == name):
        try:
            printed[title(case)] = getattr(copy, case[1])(*case[2:])
        except SystemExit as reason:
            printed[title(case)] = ["NOT RUN: " + " ".join(str(reason).split())]
        print("ran", title(case), file=sys.stderr, flush=True)
    return printed


chosen = [c for c in CASES if re.search(args.pattern, title(c))]
if not chosen:
    sys.exit("no case to run")
# Cargo obeys .cargo/config.toml in each folder above a build, so the work lies where no other user can write.
cache = Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache") / "threshold-ml-dsa"
cache.mkdir(parents=True, exist_ok=True)
work = Path(args.keep).resolve() if args.keep else Path(tempfile.mkdtemp(prefix="compiled-", dir=cache))
if work.is_relative_to(code.parent) or code.parent.is_relative_to(work):
    sys.exit("%s lies inside the note or holds it" % work)
if not args.keep:
    atexit.register(shutil.rmtree, work, ignore_errors=True)
lanes = sorted(dict.fromkeys(map(lane, chosen)), key=lambda x: "serac" not in x[1])
with ThreadPoolExecutor(4) as pool:
    parts = list(pool.map(group, [x for x in lanes if x[1] != "time"]))
# Times are taken last and alone.
printed = {k: v for part in parts + [group(x) for x in lanes if x[1] == "time"] for k, v in part.items()}
stored = home / "compiled.out"
old = {m[1]: re.findall(r"^    (.*)$", m[2], re.M) for m in re.finditer(r"^(\S.*)\n((?:    .*\n)*)", stored.read_text() if stored.is_file() else "", re.M)}
fixed = lambda lines: [x for x in lines if not x.startswith("time")]
differ = [name for name in printed if fixed(printed[name]) != fixed(old.get(name, ["none"]))]
for name in map(title, chosen):
    print(name + (" (differs from compiled.out)" if name in differ and not args.write else ""), *printed[name], sep="\n    ")
ran = {name: lines for name, lines in printed.items() if not lines[0].startswith("NOT RUN")}
if args.write:
    kept = {**old, **ran}
    stored.write_text("".join("\n    ".join([name, *kept[name]]) + "\n" for name in map(title, CASES) if name in kept))
sys.exit(len(ran) < len(printed) or bool(differ and not args.write))
