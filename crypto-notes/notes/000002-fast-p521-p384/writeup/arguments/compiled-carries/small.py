#!/usr/bin/env python3
"""Compiles the C implementation's portable C for both fields to assembly at -O2 and counts, in the multiplication with the functions that it calls: instructions,
additions and subtractions with a carry in, those on the second flag of x86-64 (adox), carries copied to a register, and instructions that read or write the stack,
through any register, with push and pop but without call and ret.
Further rows: P-384 with plain 128-bit sums in place of the compilers' carry intrinsics, and with its chains of carries in asm statements (chains.c, which is also run).
The last rows count the same in the assembly of the mulx backend for P-384 (its scratch memory as stack): the whole multiplication, and its reduction.
usage: python3 small.py > out/small.csv, with clang, x86_64-linux-gnu-gcc, aarch64-linux-gnu-gcc and, on x86-64, qemu-aarch64."""
import glob, os, platform, re, subprocess, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
C = HERE + "/../../../code/small/c"
run = lambda *a: subprocess.run(a, check=True, capture_output=True, text=True).stdout
KINDS = r"\w", r"(adc|adox|sbb|sbc|ngc)", r"adox", r"(set[a-z]+|cset|cinc|csetm)\b"


def executed(text, name):
    """The instructions of a function without branches, and after each call those of the function called."""
    body = [l.strip() for l in text.split(f"\n{name}:")[1].split(f".size\t{name},")[0].split("\n")]
    body = [re.split(r"\s+(#|//) ", l)[0] for l in body if re.match(r"[a-z]\S*(\s|$)", l) and not l.endswith(":")]
    assert not any(re.match(r"(j(?!mp)|b\.|cbn?z|tbn?z)", l) for l in body), name
    return [x for l in body for m in [re.match(r"(callq?|jmp|bl|b)\s+([\w.]+)", l)] for x in [l] + (executed(text, m[2]) if m else [])]


def on_stack(body, arm):
    """The number of instructions that reach the stack.  Follows the stack pointer and the three arguments, as a region and an offset, through registers and the
    stack, and fails on an address that comes from none of them."""
    sp = "sp" if arm else "%rsp"
    held, saved, count = {r: (r, 0) for r in [sp] + ("x0 x1 x2" if arm else "%rdi %rsi %rdx").split()}, {}, 0
    moved = lambda r, by: r in held and (held[r][0], held[r][1] + int(by.lstrip("#$") or "0", 0))
    wide = lambda r: re.sub(r"^w", "x", r) if arm else re.sub(r"^%e(..)$|^%(r\d+)d$", lambda m: "%" + (m[2] or "r" + m[1]), r)
    for line in body:
        op, *args = re.findall(r"[^\s,(\[]*[(\[].*?[)\]]!?|[^\s,]+", line)
        at = next((a for a in args if re.search(r"[(\[]", a)), None)
        new, place = {}, None
        if at and "%rip" not in at:
            base, by = re.match(r"\[(\w+)(?:, *)?([^\],]*)\]", at).groups() if arm else re.match(r"(-?\w*)\((%\w+)?", at).groups()[::-1]
            place = moved(base, by)
            assert place or op.startswith("lea"), line
            if at.endswith("!") or arm and args[-1] != at:
                new[base] = place if at.endswith("!") else moved(base, args[-1])
        if re.match("push|call", op):
            place = new[sp] = moved(sp, "-8")
        if re.match("pop|ret", op) and not arm:
            place, new[sp] = held[sp], moved(sp, "8")
        count += bool(place) and place[0] == sp and not re.match("lea|call|ret", op)
        words = args[:args.index(at)] if arm and at else args[:1] if at and args[-1] == at or op.startswith("push") else args[-1:]
        if re.match("st[pru]|push", op) or op.startswith("mov") and not arm and args[-1] == at:
            saved.update({(place[0], place[1] + 8 * i): held.get(r) for i, r in enumerate(words)})
        elif re.match("ld[pru]|pop", op) or op == "movq" and at:
            new.update({wide(r): place and saved.get((place[0], place[1] + 8 * i)) for i, r in enumerate(words)})
        elif op.startswith("lea"):
            new[wide(args[-1])] = "," not in at and place
        elif re.match(r"movq?$", op):
            new[wide(args[0 if arm else 1])] = held.get(args[1 if arm else 0])
        elif re.match(r"(add|sub)q?$", op) and re.match(r"[#$]?-?\d+$", by := args[-1 if arm else 0]):
            new[wide(args[0 if arm else 1])] = moved(args[1], str(int(by.lstrip("#$")) * (1 if op[0] == "a" else -1)))
        elif args and not re.match("call|jmp|bl?$", op):
            new.update(dict.fromkeys(map(wide, args[:1] if arm else args[-2:] if op.startswith("mulx") else ["%rax", "%rdx"] if op == "mulq" else args[-1:])))
        held = {r: v for r, v in {**held, **new}.items() if v}
    assert held[sp] == (sp, 0 if arm else 8)
    return count


def row(cc, target, flags, field, source, name="mul", form=""):
    cmd = ["clang", f"--target={target}-linux-gnu"] if cc == "clang" else [target + "-linux-gnu-gcc"]
    version = re.search(r"\d+\.\d+\.\d+", run(cmd[0], "--version"))[0]
    body = executed(run(*cmd, "-O2", "-std=c99", "-ffreestanding", "-I" + C, *flags.split(), "-S", "-o", "-", source), name)
    print(f"{cc} {version},{target},{flags},{field}{form}," + ",".join(str(sum(bool(re.match(k, l)) for l in body)) for k in KINDS) + f",{on_stack(body, target == 'aarch64')}")


print("compiler,target,flags,field,instructions,with carry,adox,carries to registers,stack accesses")
TARGETS = ("x86_64", ""), ("x86_64", "-mbmi2 -madx"), ("aarch64", "")
for target, flags in TARGETS:
    for cc in "gcc", "clang":
        for field in "p384", "p521":
            row(cc, target, flags, field, f"{C}/{field}.c")
with tempfile.TemporaryDirectory() as t:
    plain, n = re.subn(r"#if __has_builtin.*|#elif defined\(__x86_64__\)", lambda m: m[0].split()[0] + " 0", open(C + "/p384.c").read())
    assert n == 4
    open(t + "/plain.c", "w").write(plain)
    for target, flags in TARGETS[1:]:
        for cc in "gcc", "clang":
            row(cc, target, flags, "p384", t + "/plain.c", form=" in plain sums")
    row("gcc", "aarch64", "", "p384", HERE + "/chains.c", "chained", " in chains")
    run("aarch64-linux-gnu-gcc", "-O2", "-static", "-DFASTP_NO_ASM", "-I" + C, "-o", t + "/chains", HERE + "/chains.c", *(f for f in glob.glob(C + "/*.c") if not f.endswith("p384.c")))
    run(*["qemu-aarch64"] * (platform.machine() != "aarch64"), t + "/chains")
text = open(C + "/../asm/machine_x86_64.S").read()
for start in "product384x", "folds384x":
    lines = re.sub(r"/\*.*?\*/", "", text.split(f"\nL{start}:")[1].split("\tret\n")[0] + "\tret", flags=re.S).split("\n")
    body = [l.strip() for l in lines if re.match(r"\t[a-z]", l) and not re.match(r"\t(gap|nop)", l)]
    print(f"assembly,x86_64,{start},p384," + ",".join(str(sum(bool(re.match(k, l)) for l in body)) for k in KINDS + (r"push|pop|.*(%r14|%rsp)",)))
