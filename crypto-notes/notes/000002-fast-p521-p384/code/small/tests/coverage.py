#!/usr/bin/env python3
"""coverage.py DIR: runs make check on a copy of the tree in DIR, and fails if code is left that it does not reach and
that tests/uncovered*.txt do not list. In c/ each condition has to come out both ways and to decide its branch alone
(MC/DC, by clang 18); in asm/ each label has to be reached and each branch to go both ways (see cover.c)."""
import array, collections, glob, json, os, platform, re, shutil, subprocess, sys, zlib

out, arch = sys.argv[1], platform.machine()
shutil.rmtree(out, ignore_errors=True)
shutil.copytree(".", out, ignore=shutil.ignore_patterns(".git", "build", "target", os.path.basename(out)))
allowed = {l.split(" # ")[0].strip() for f in glob.glob("tests/uncovered*.txt") for l in open(f) if l.split()[0] in ("all", arch)}
allowed = {l.split(" ", 1)[1] for l in allowed}
os.chdir(out)

# A mark is a number from 8 on in a trap.
trap, jump = {"x86_64": (".byte 0xcc; .short %d", "jmp"), "aarch64": ("brk #%d", "b")}[arch]
sources = [f"asm/machine_{arch}.S"]
marks, plain = {}, {source: open(source).read().split("\n") for source in sources}
def mark(what):
    marks[len(marks) + 8] = f"{source} {label}: {what}"
    return trap % (len(marks) + 7)
for source in sources:
    text, label, code = [], "", True
    for line, after in zip(plain[source], plain[source][1:] + [""]):
        code = line.strip() in (".text", "late") or code and line.strip() != "rodata"
        branch = re.fullmatch(r"\s+((?:j(?!mp)\w+|b\.\w+|[ct]bn?z) (?:.*, )?)(\w+)", line)
        if branch:
            taken, not_taken = mark(f"{line.strip()}: taken"), mark(f"{line.strip()}: not taken")
            line = f"{branch[1]}91f; {not_taken}; {jump} 92f; 91: {taken}; {jump} {branch[2]}; 92:"
        elif code and re.fullmatch(r"(?!Lpart|\w+_(?:from|to):)\w+:|\s+function \w+", line):
            label = line.split()[-1].rstrip(":")
            if after.split()[:1] not in ([], [".cfi_endproc"], [".cfi_startproc"], [".skip"]):  # a place, padding, or a landing pad follows
                line += "; " + mark("reached")
        text.append(line)
    open(source, "w").write("\n".join(text))
# residue_test would find the counters in the registers, unwind_test lose the caller in them, pace_test count them,
# and carry_test miss the bytes that it looks for.
# The example blocks the signal of the traps.
open("run", "w").write('case $1 in *residue_test | *unwind_test | *pace_test | *carry_test | */sign | */sign_const) exit;; esac; LLVM_PROFILE_FILE=$1.%p.profraw exec "$@"')
check = subprocess.run("make -s -j4 -o check-layout -o check-reach check CC=clang 'RUN=sh run' OUT=build EXTRA=tests/cover.c CFLAGS='-O2 -fprofile-instr-generate "
                       "-fcoverage-mapping -fcoverage-mcdc' 2>&1", shell=True, text=True, stdout=subprocess.PIPE)
if check.returncode: sys.exit(check.stdout)
met = set(array.array("H", open("marks", "rb").read()))
seen = collections.Counter()
missed = {what for mark, what in marks.items() if mark not in met}

for source in sources: open(source, "w").write("\n".join(plain[source]))
lines = {f: open(f).read().split("\n") for f in glob.glob("c/*")}
def words(f, l0, c0, l1, c1):
    t = lines[f][l0 - 1:l1]
    t[-1] = t[-1].encode()[:c1 - 1].decode()
    t[0] = t[0].encode()[c0 - 1:].decode()
    return " ".join(" ".join(t).split())
for program in {p.split(".")[0] for p in glob.glob("build/*.profraw")}:
    subprocess.run(f"llvm-profdata merge -o {program}.profdata {program}.*.profraw", shell=True, check=True)
    export = subprocess.check_output(["llvm-cov", "export", program, f"-instr-profile={program}.profdata"])
    for f in json.loads(export)["data"][0]["functions"]:
        files = [os.path.relpath(n) for n in f["filenames"]]
        unit, _, name = f["name"].rpartition(":")
        if files[0] not in lines or unit == "direct.c": continue  # the example takes a part of words.h
        name = re.sub("^(macos|openbsd)_", "fastp_", name)  # detect_test has cpu.c once for each system
        name = f"{files[0]} {name}" + (f" in {unit}" if files[0] == "c/words.h" else "")
        for l0, c0, l1, c1, count, file, _, kind in f["regions"]:
            if kind == 0 and files[file] in lines:
                seen[f"{name}: {words(files[file], l0, c0, l1, c1)[:50]}: reached", file, l0, c0] += count
        for l0, c0, l1, c1, true, false, file, _, kind in f["branches"]:
            where = name, words(files[file], l0, c0, l1, c1)
            seen["%s: %s: true" % where, file, l0, c0] += true
            seen["%s: %s: false" % where, file, l0, c0] += false
        for l0, c0, l1, c1, file, _, alone in f["mcdc_records"]:
            for i, shown in enumerate(alone):
                seen[f"{name}: {words(files[file], l0, c0, l1, c1)}: condition {i + 1} alone", file, l0, c0] += shown
missed |= {k[0] for k, n in seen.items() if n == 0}
other = {"x86_64": {"c/neon.c"}, "aarch64": {"c/avx2.c", "c/ifma.c"}}[arch]
missed |= {f"{f}: no records" for f in set(glob.glob("c/*.c")) - {k[0].split()[0] for k in seen} - other}

# Arms of #if that clang leaves out on both targets are named with a sum of their text.
arms = {}
for f in [*lines, *glob.glob("asm/*.[hS]")]:
    text, open_arms = open(f).read().replace("\\\n", "").split("\n"), []
    for i, line in enumerate(text):
        if re.match(r"\s*#\s*(el|endif)", line):
            start = open_arms.pop()
            arms[f"@{f}@{start}@"] = f"{f} {text[start]}: left out, {zlib.crc32(' '.join(text[start:i]).encode()):x}"
        if re.match(r"\s*#\s*(if|el)", line): open_arms.append(i)
    text = [re.sub("#include <.*", "", l) for l in text]  # the other target's headers may be missing
    open(f, "w").write("\n".join(l + f"\n@{f}@{i}@" * (f"@{f}@{i}@" in arms) for i, l in enumerate(text)))
kept = "".join(subprocess.check_output(f"clang -E -O2 -std=c99 --target={t}-linux-gnu c/*.c asm/*.S", shell=True, text=True)
               for t in ("x86_64", "aarch64"))
missed |= {arm for mark, arm in arms.items() if mark not in kept}

print(f"{len(marks)} places in asm/, {len(seen)} outcomes in c/, {len(arms)} arms of #if;",
      f"{len(missed & allowed)} not reached and listed")
for m in sorted(allowed - missed): print("listed, but reached or gone:", m)
for m in sorted(missed - allowed): print("NOT REACHED:", m)
sys.exit(missed != allowed)
