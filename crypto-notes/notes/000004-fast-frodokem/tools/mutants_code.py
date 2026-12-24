"""Changes to the machine code of the routines, against the Lean proofs: kinds of tools/mutants.py.

    tools/mutants.py code COUNT       an opcode, operand or number changed or a line deleted, invalid unless the length stays
    tools/mutants.py planted COUNT    planted leaks and accesses out of bounds, COUNT of each kind

The files that lean/tools/bytes.py and programs.py write are written again for the changed code, and
a change in a list that several x86-64 routines share is made in all of them. The verdict is proof
where _CORRECT or _SAFE has lost its proof. Then come the theorems, the first lemma lost and the reason:

    model    the proof cannot read an instruction or the shape of the code
    public   x86-64: an address or a jump is not decided by the arguments
    address  aarch64: an access is not at a place that the proof knows inside a region
    terms    aarch64: a value or a flag is not the one that the proof expects
    run      another step of the proof

    address  a load whose address has a bit of a loaded word
    jump     a new jump on a bit of data, over an instruction without effect
    flags    the jump of a loop or a case, taken on data
    slot     data stored in the word of the frame from which a pointer or a count is then read
    load     a load far outside the regions
    store    a store repeated far outside the regions
    none     nothing that matters, which has to survive

Most planted changes have a control, with one instruction changed so that it is harmless. The proofs
of x86-64 spell out each access and jump, so there a control that adds one passes the check of
addresses and jumps and fails later, with the reason run. With MUTANTS_TESTS set, the tests of the crate
judge the changed code too (for aarch64 alone, set FASTFRODO_TEST_RUNNER and cargo's linker and runner
as check.sh does). Build lean/ first.
"""
import hashlib, json, os, re, shutil, subprocess, sys, tomllib

from mutants import NOTE, asm_sites, judge, lean_imports, link_built, run

sys.path.insert(0, str(NOTE / "lean/tools"))
import common, programs

ROWS = {row["file"]: row for row in tomllib.loads((NOTE / "lean/kernels.toml").read_text())["kernel"]}
APART = "sha3_keccak_f1600_x1_avx512"  # its decoding is written out
SLOT = re.compile(r"mov %\w+, \d+\(%rsp\)|vpbroadcastq \d+\(%rsp\), %xmm\d+")
# The two scripts, which assemble again only what has changed.
WRITE = """import common, hashlib, pathlib, pickle
plain = common.assemble
def assemble(source, arch):
    kept = common.NOTE / ("kept-" + hashlib.sha256(pathlib.Path(source).read_bytes()).hexdigest())
    kept.exists() or kept.write_bytes(pickle.dumps(plain(source, arch)))
    return pickle.loads(kept.read_bytes())
common.assemble = assemble
import bytes, programs
bytes.main(), common.write(programs.generated())
"""


def row_of(text):
    symbol = re.search(r"\.globl (\w+)", text)[1]
    arch = "x86_64" if "endbr64" in text else "aarch64"
    return next(r for r in ROWS.values() if (r["symbol"], r["arch"]) == (symbol, arch))


def code_sites(text, _):
    arch = row_of(text)["arch"]
    return [(a, b, op, new or "        nop") for a, b, op, new in asm_sites(text, arch) if new or arch == "aarch64"]


def effects(line, arch):
    """The general registers that an instruction reads and writes. f is the zero flag."""
    op, _, rest = line.partition(" ")
    parts = [p.strip() for p in re.findall(r"(?:\([^)]*\)|\[[^\]]*\]|[^,])+", rest)]
    if arch == "aarch64":
        names = lambda ps: {"x" + n for p in ps for n in re.findall(r"\b[xw](\d+)\b", p)}
        count = 0 if op[:2] == "st" or op in ("cmp", "cbz") else 2 if op == "ldp" else 1
        kept = {f"x{i}" for i in range(18, 31)} if op == "ret" else set()
        return (names(parts[count:]) | kept | ({"f"} if op == "b.ne" else set()),
                names(parts[:count]) | ({"f"} if op in ("cmp", "subs") else set()))
    wide = lambda r: "r" + r[1:] if r[0] == "e" else r.rstrip("d") if r[1].isdigit() else r
    names = lambda ps: {wide(n) for p in ps for n in re.findall(r"%([re]\w+)", p)}
    if op == "ret":
        return set("rbx rbp rsp r12 r13 r14 r15".split()), set()
    if op[0] == "j":
        return {"f"}, set()
    out = names(parts[-1:]) if parts and parts[-1][0] == "%" and op != "cmp" else set()
    plain = op[0] == "v" or op[:3] in ("mov", "lea", "ror") or op == "andn"
    used = names(parts[:-1] if out and plain else parts)
    flag = set() if op[0] == "v" or op[:3] in ("mov", "lea", "ror") else {"f"}
    return (set() if op == "xor" and parts[0] == parts[1] else used), out | flag


def liveness(lines, arch):
    """For each line, what may be read before it is written from there."""
    marks = {l[:-1]: i for i, l in enumerate(lines) if l.endswith(":")}
    steps = [effects(l, arch) if re.match(r"[a-z][\w.]*( |$)", l) else (set(), set()) for l in lines]
    live = [set() for _ in range(len(lines) + 1)]
    for _ in range(6):
        for i in reversed(range(len(lines))):
            after = set() if lines[i] == "ret" else set(live[i + 1])
            if (m := re.search(r" (\.L\w+)$", lines[i])) and lines[i][0] != ".":
                after |= live[marks[m[1]]]
            live[i] = steps[i][0] | (after - steps[i][1])
    return live


def planted_sites(text, _):
    row = row_of(text)
    arch, raw = row["arch"], text.splitlines(keepends=True)
    lines = [" ".join(l.split()) for l in raw]
    live, x86, found = liveness(lines, arch), arch == "x86_64", []
    pool = "rax r10 r11 rcx rdx rsi rdi r8 r9 rbx rbp r12 r13 r15".split() if x86 else [f"x{i}" for i in range(17, -1, -1)]
    first, last, vector = lines.index(".cfi_startproc") + 1 + x86, lines.index("ret"), "0"
    saved = next((i for i in range(last, first, -1) if ".cfi_rel_offset" in lines[i]), first - 1)

    def plant(i, kind, harmful, harmless, cut=0):
        at, new = sum(map(len, raw[:i])), "".join(f"\t{l}\n" for l in harmful)
        found.append((at, at + cut, f"{kind}@{kind}", new + "//! " + json.dumps([len(new), cut, harmless]) + "\n"))

    if APART in text:  # changes of one instruction, of the same length
        for kind, old, new in (("flags", "movl $24, %eax", "vmovq %xmm0, %rax"), ("flags", "subl $1, %eax", "subl $1, %ecx"),
                               ("address", "vmovq 8(%rdi), %xmm1", "vmovq 8(%rdx), %xmm1"),
                               ("load", "vmovq 192(%rdi), %xmm15", "vmovq 200(%rdi), %xmm15"),
                               ("store", "vmovq %xmm15, 192(%rdi)", "vmovq %xmm15, 200(%rdi)"),
                               ("none", "vpxorq %xmm16, %xmm16, %xmm16", "vpxorq %xmm17, %xmm17, %xmm16")):
            plant(lines.index(old), kind, [new], None, len(raw[lines.index(old)]))
        return found
    plant(lines.index(".cfi_startproc"), "none", ["// none"], None)
    for i in range(saved + 1, last):
        line = lines[i]
        if m := re.search(r"%[xyz]mm(\d+)$" if x86 else r"^\w+ [vq](\d+)", line):
            vector = m[1] if line[:2] != "st" and (int(m[1]) < 16 or not x86) else vector
        free = [r for r in pool if r not in live[i] and not re.search(rf"\b{r}\b", line)]
        if x86 and (at := re.search(r"[ ,](\d*)\(%(?!rsp).*\)$", line)):
            plant(i, "store", [line[:at.start(1)] + "1048576" + line[at.end(1):]], None)
        if not x86 and (at := re.fullmatch(r"st[rp] ([xq]\d+).*, \[(x\d+)(, #\d+)?\](, #\d+)?", line)):
            plant(i, "store", [f"str {at[1]}, [{at[2]}, #32752]"], [f"str {at[1]}, [{at[2]}{at[3] or ''}]"])
        if (at := re.fullmatch(r"vpbroadcastq (\d+\(%rsp\)), %xmm\d+", line)) and int(at[1][:-6]) >= 48:
            plant(i, "slot", [f"vmovq %xmm{vector}, {at[1]}"], None)
        if not free or x86 and re.match(r"vmovq %xmm\d+, %r", line):
            continue
        t, half = free[0], free[0].replace("r", "e") if free[0][1].isalpha() else free[0] + "d"
        if x86:
            at = re.search(r"(\d*)\(%(\w+)\)", line)
            if i == first and "/rows_" in row["file"]:  # no register is free at the loads, so at the entry
                line, at = "vmovdqu", re.search(r"(\d*)\(%(\w+)\)", "(%rsi)")
            load = at and not line.endswith(")") and line[:3] != "lea" and at[2] != "rsp"
            wide = load and (re.match(r"vmovdqu|vbroadcasti", line) or f"{int(at[1] or 0) + 8}(%{at[2]})" in text)
            if wide and "f" not in live[i]:
                plant(i, "address", [f"mov {at[0]}, %{t}", f"and $8, %{t}", f"mov {at[1]}(%{at[2]},%{t}), %{t}"],
                      [f"mov {at[0]}, %{t}", f"mov $8, %{half}", f"mov {at[1]}(%{at[2]},%{t}), %{t}"])
            if wide:
                plant(i, "load", [f"mov 1048576(%{at[2]}), %{t}"], None)
            if line[0] == "j":
                plant(i, "flags", [f"vmovq %xmm{vector}, %{t}", f"cmp $1, %{t}"], [f"vmovq %xmm{vector}, %{t}", f"rorx $1, %{t}, %{t}"])
            if line.startswith(("// part", ".L")) and "f" not in live[i] and i > first + 8:
                rest = [f"and $1, %{t}", "je .Lplanted", f"mov $1, %{half}", ".Lplanted:"]
                plant(i, "jump", ["// planted", f"vmovq %xmm{vector}, %{t}"] + rest, ["// planted", f"mov $1, %{half}"] + rest)
            continue
        if (at := re.fullmatch(r"(ldr q\d+|ldp \w+, \w+), \[(x\d+)(?:, #(\d+))?\](, #\d+)?", line)) and free[1:]:
            ends = [f"ldr {t}, [{at[2]}, #{at[3] or 0}]", f"lsl {t}, {t}, #63", f"ror {t}, {t}, #60"], [f"ldr {free[1]}, [{t}, #{at[3] or 0}]"]
            plant(i, "address", ends[0] + [f"add {t}, {at[2]}, {t}"] + ends[1], ends[0] + [f"add {t}, {at[2]}, #8"] + ends[1])
            plant(i, "load", [f"ldr {t}, [{at[2]}, #32760]"], ends[0][:1])
        data = f"umov {t}, v{vector}.d[0]" if "v0." in text or "q0" in text else f"ror {t}, x5, #1"
        if at := re.fullmatch(r"ldr x\d+, (\[sp, #(8|16|32|48)\])", line):
            plant(i, "slot", [data, f"str {t}, {at[1]}"], None)
        if lines[i + 1].startswith("b.ne"):
            plant(i, "flags", [data, f"subs {t}, {t}, #1"], [data, f"add {t}, {t}, #1"])
            plant(i, "jump", [data, f"lsl {t}, {t}, #63", f"cbz {t}, 1f", f"mov {t}, #1", "1:"], None)
    return found


def spread(folder, name, text):
    """Writes the changed file, and the same change at each place of a shared list. Gives the files."""
    old, new = (NOTE / name).read_text().split("\n"), text.split("\n")
    i = next(k for k, (a, b) in enumerate(zip(old, new)) if a != b)
    cut = int(len(new) == len(old))
    put, k, at = new[i:i + cut + len(new) - len(old)], 0, i - 1
    ends = lambda l: l.split()[0][0] in "/.j" or SLOT.fullmatch(" ".join(l.split()))
    while "x86_64" in name and (".cfi" in old[at] or not ends(old[at])):
        k, at = k + (".cfi" not in old[at]), at - 1
    if "// part " not in old[at] or ends(put[0]) or cut and ends(old[i]):
        (folder / name).write_text(text)
        return [name]
    changed = []
    for other in (n for n in ROWS if "x86_64" in n):
        lines = (NOTE / other).read_text().split("\n")
        for start in [j for j, l in enumerate(lines) if l == old[at]][::-1]:
            j = [j for j in range(start + 1, len(lines)) if ".cfi" not in lines[j]][k - 1] + 1 if k else start + 1
            while cut and ".cfi" in lines[j]:
                j += 1
            lines[j:j + cut] = put
            changed.append(other)
        (folder / other).write_text("\n".join(lines))
    return sorted(set(changed))


def written_out(folder, name):
    """The same for the routine whose decoding is written out: one instruction of the same length."""
    code, starts = common.assemble(folder / name, "x86_64")
    old = common.assemble(NOTE / name, "x86_64")[0]
    k = max(k for k, s in enumerate(starts) if code[:s] == old[:s])
    a, b = starts[k], starts[k + 1]
    line = [" ".join(l.split()) for l in (folder / name).read_text().split("\n") if re.match(r"\s+[a-z]", l)][k]
    line = re.sub(r"^(mov|add|sub)[lq] ", r"\1 ", line)
    term = re.sub(r"\(A (\d+) (\d+)\)", r"(Ea \1 none \2)", programs.lean(line, b - a))
    term = re.sub(r"\(X (\d+)\)", r"(VecReg \1 V128)", term)
    term = re.sub(r"\(R (\d+)\)", r"(GenReg \1 G64)", re.sub(r"\(E (\d+)\)", r"(GenReg \1 G32)", term))
    path = folder / "lean/Proof/X86/Decoded/Sha3KeccakF1600X1Avx512.lean"
    show = lambda c: "[" + ", ".join(f"0x{x:02x}" for x in c[a:b]) + "]"
    text = re.sub(rf"(theorem decode_{a} :\s+decodes_to )\[.*?\].*? :=", lambda m: f"{m[1]}{show(code)} ({term}) :=", path.read_text(), 1, re.S)
    path.write_text(re.sub(rf"(theorem after_pad_{a} :.*?= )\[.*?\]", lambda m: m[1] + show(code), text, 1, re.S))
    path = folder / "lean/Proof/X86/Routines/Sha3KeccakF1600X1Avx512Laid.lean"
    text = path.read_text()
    for m in re.finditer(r"Offsets (\d+) to (\d+)\. -/\ndef \w+ : List instruction := \[\n(.*?)\]\n", text, re.S):
        if int(m[1]) <= a - 4 < int(m[2]):
            items = m[3].split(",\n")
            items[k - starts.index(int(m[1]) + 4)] = "  " + term
            path.write_text(text[:m.start(3)] + ",\n".join(items) + text[m.end(3):])


def proofs(folder, name):
    """The theorems of the routine that have lost their proofs, the first lemma lost and the reason."""
    lean, table = folder / "lean", (NOTE / "lean/kernels.toml").read_text()
    for file, row in ROWS.items():
        if (folder / file).read_text() != (NOTE / file).read_text():
            code = common.assemble(folder / file, row["arch"])[0]
            table = table.replace(f'len = {row["len"]}\nsha256 = "{row["sha256"]}"',
                                  f'len = {len(code)}\nsha256 = "{hashlib.sha256(code).hexdigest()}"')
            length = len(code) if file == name else None
            for path in lean.glob("Proof/X86/Routines/*.lean") if length else ():  # the offset of the return
                path.write_text(path.read_text().replace(f"_prog {row['len'] - 5} ", f"_prog {length - 5} "))
    (lean / "kernels.toml").write_text(table)
    routine, arch = ROWS[name]["symbol"][10:], {"x86_64": "X86", "aarch64": "Arm"}[ROWS[name]["arch"]]
    try:
        if run([sys.executable, "-c", WRITE], lean / "tools", None)[0]:
            return "CORRECT SAFE tools/programs.py model"
        if routine == APART and arch == "X86":
            written_out(folder, name)
    except (common.Failure, KeyError, IndexError):
        return "CORRECT SAFE tools/programs.py model"
    top, seen = f"Proof.{arch}.Routines.{routine.title().replace('_', '')}", {}
    lean_imports(lean, top, seen)
    path = lambda m, end: m.replace(".", "/") + end
    new = {m for m in seen if m == top.replace("Proof", "Gen").replace("Routines.", "") or (lean / path(m, ".lean")).read_text() != (NOTE / "lean" / path(m, ".lean")).read_text()}
    theorems = [f"FrodoAsm.{arch}.{routine.upper()}_SUBROUTINE_{kind}" for kind in ("CORRECT", "SAFE")]
    lost, needs = {}, {}
    for m in sorted((m for m in seen if m in new or new & seen[m]), key=lambda m: (len(seen[m]), m)):
        olean = folder / "lib" / path(m, ".olean")
        olean.unlink()
        code, out = run(["env", f"LEAN_PATH={folder}/lib", "lean", "--tstack=200000", "--run", "tools/Lost.lean", path(m, ".lean"),
                         m, olean] + theorems * (m == top), lean, 900)
        if code:
            return f"CORRECT SAFE {m} {'timeout' if 'timeout' in out else 'crash'}"
        lost |= dict(re.findall(r"^lost (\S+) (\w+)", out, re.M))
        needs |= {t.split("_")[-1]: rest.split() for t, rest in re.findall(r"^needs (\S+) (.*)", out, re.M)}
    under = sorted(lost, key=lambda n: lost[n] == "run")
    kinds = [kind for kind, names in needs.items() if names]
    bridge = top.replace("Proof.", "Proof.Bridge.")  # the two models read the code alike
    if not kinds and run(["env", f"LEAN_PATH={folder}/lib", "lean", path(bridge, ".lean")], lean, 900)[0]:
        return f"CORRECT SAFE {bridge} model"
    return kinds and " ".join(kinds + [under[0].split(".", 2)[2], lost[under[0]]] if under else kinds + ["statement", "run"])


def restore(folder):
    subprocess.run(["rsync", "-rc", "--exclude=.lake", f"{NOTE}/lean/", f"{folder}/lean"], check=True)
    subprocess.run(["rsync", "-rc", f"{NOTE}/code/src/", f"{folder}/code/src"], check=True)
    shutil.rmtree(folder / "lib", ignore_errors=True)
    link_built(folder / "lib")


def prepare(folder):
    shutil.copytree(NOTE / "code", folder / "code", ignore=shutil.ignore_patterns("target"))
    restore(folder)


def code_judge(folder, name):
    text, control = (folder / name).read_text(), None
    if m := re.search(r"//! (.*)\n", text):
        size, cut, control = json.loads(m[1])
        before, after = text[:m.start() - size], text[m.end():]
        text = text[:m.start()] + after
    try:
        spread(folder, name, text)
        code = common.assemble(folder / name, ROWS[name]["arch"])[0]
        if not m and (len(code) != ROWS[name]["len"] or code == common.assemble(NOTE / name, ROWS[name]["arch"])[0]):
            return "invalid", "another length, or the same bytes"
        said = proofs(folder, name)
        verdict = "proof" if said else "survived"
        if os.environ.get("MUTANTS_TESTS"):
            found, test = judge(folder, ROWS[name]["arch"] + "-unknown-linux-gnu", [90, 900])
            said = f"{said or ''}; tests: {test or found}"
        if control:
            restore(folder)
            spread(folder, name, before + "".join(f"\t{l}\n" for l in control) + after)
            said = f"{said or ''}; control: {proofs(folder, name) or 'proved'}"
        return verdict, said or ""
    except Exception as error:
        return "invalid", type(error).__name__
    finally:
        restore(folder)


SPECS = {"code": (["code/src/*/asm/*/*.s"], code_sites, prepare, code_judge),
         "planted": (["code/src/*/asm/*/*.s"], planted_sites, prepare, code_judge)}
