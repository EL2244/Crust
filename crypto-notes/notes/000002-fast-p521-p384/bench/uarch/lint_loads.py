#!/usr/bin/env python3
"""lint_loads.py: reads the machine code of a linked x86-64 object (objdump) and lists

  load     plain loads (mov r64/r32/r8, movzx r,byte, push at [base+disp] or an absolute address, with any prefix),
           pop outside a function's last pops, popf, leave, lods, movs, cmps, scas
  mxcsr    vector multiplications and floating point reachable from an entry while MXCSR isn't 0x1fbf,
           entries that return without the caller's word, indirect or external calls outside the frame
  mask     masked instructions with a memory operand
  banned   divisions, square roots, bsf/bsr, gathers, scatters, compress/expand, x87, rep cmps/scas/stos, pdep/pext,
           xlat, bt [memory],register, string comparisons, jumps into an instruction, bytes that don't decode

usage: lint_loads.py OBJECT [--only REGEX] [--entry REGEX] [--allow FILE]   |   lint_loads.py --selftest
--only: symbols to check (default all); --entry: functions that take secrets (for mxcsr).
FILE has lines "RULE SYMBOL-REGEX INSTRUCTION-REGEX  # why this word is public"; unused lines are errors.
The check is syntactic: it doesn't know which words are secret, so every exception is a line of FILE.
It reads the encoding, not the source: [r*1+d] (index, no base) passes, [r+riz*1+d] (no index) doesn't.
Exit status 1 if anything is listed."""
import argparse, re, subprocess, sys, tempfile

SEG = r"(?:(?:cs|ds|es|ss|fs|gs|rex\S*|data16|addr32|repn?z|lock|bnd|notrack|xacquire|xrelease) +)*"
PLAIN = r"PTR (?:(?:[c-gs]s:)?\[[er](?!ip)\w+(?:\+[er]iz\*\d)?(?:[-+]0x[0-9a-f]+)?\]|[c-gs]s:0x)"
LOAD = re.compile(SEG + r"(mov +\w+,([QD]WORD|BYTE) %s|movzx +\w+,BYTE %s|push \w+ %s|movabs +\w+,[c-gs]s:|leave|popf|"
                  r"(rep\w* )?(lods|movs|cmps|scas) )" % (PLAIN, PLAIN, PLAIN))
MULT = re.compile(SEG + r"(\{\w+\} )?v?(pmul\w*|pmadd\w*|pdp\w+|plzcnt[dq]|dpbf16ps|fc?(mul|madd)c[ps]h|fpclass\w+|fn?m(add|sub)\w+|(add|sub|mul|div|sqrt|min|max|round|rndscale|hadd|hsub|addsub|"
                  r"scalef|getexp|getmant|range|reduce|rcp\w*|rsqrt\w*|dp|cmp\w*|u?comi|fixupimm)[ps][sdh]|cvt\w+) ")
BANNED = re.compile(SEG + r"(i?div|v?(div|sqrt)[ps][sdh]|bs[fr]|vp?gather\w+|vp?scatter\w+|vp?compress\w+|vp?expand\w+|"
                    r"f[a-z0-9]+|(?<=z )(cmps|scas)|rep stos|pdep|pext|xlatb?|v?pcmp[ei]str[im]|bt[src]? \w+ PTR \S+,[a-z]\w*|\(bad\))( |$)")


def run(*cmd):
    return subprocess.run(cmd, check=True, capture_output=True, text=True).stdout


def disassemble(path):
    code, symbols, name = {}, {}, None  # address -> (symbol, text, next address)
    rows = []
    for line in run("objdump", "-d", "-w", "-M", "intel", path).split("\n"):
        if m := re.match(r"([0-9a-f]+) <(.+)>:$", line):
            name = m[2]
            symbols.setdefault(name, int(m[1], 16))
        elif m := re.match(r" *([0-9a-f]+):\t([0-9a-f ]+)\t(.*)", line):
            rows.append((int(m[1], 16), name, re.sub(r"\s+", " ", m[3]).strip(), len(m[2].split())))
    for a, s, t, n in rows:
        code[a] = (s, t, a + n)
    return code, symbols


def word_at(path, address):
    """the four bytes at an address, if its section is read-only"""
    for size, start, flags in re.findall(r"^ *\d+ \S+ +([0-9a-f]+) +([0-9a-f]+) .*2\*\*\d+ +(.*)$", run("objdump", "-h", "-w", path), re.M):
        if 0 <= address - int(start, 16) < int(size, 16) and "READONLY" not in flags:
            return None
    dump = run("objdump", "-s", "--start-address=%d" % address, "--stop-address=%d" % (address + 4), path)
    return "".join(re.findall(r"^ [0-9a-f]+ ((?:[0-9a-f]+ ?)+) ", dump, re.M)).replace(" ", "")


def local_rules(code, only):
    for a, (s, t, n) in code.items():
        if not only.search(s) or s.endswith("@plt") or s.startswith(".plt"):
            continue
        if LOAD.match(t + " "):
            yield "load", a
        if BANNED.match(t):
            yield "banned", a
        if (m := re.match(SEG + r"(?:call|j\w+|loop\w*|xbegin) ([0-9a-f]+) <", t)) and int(m[1], 16) not in code:
            yield "banned", a  # what runs there isn't what was disassembled
        t = re.sub("^" + SEG, "", t)
        if t.startswith("pop "):  # restoring the caller's registers just before ret is taken as public
            while n in code and re.match(r"pop |vzeroupper", code[n][1]):
                n = code[n][2]
            if not (re.match(r"pop (rbx|rbp|r1[2-5])$", t) and n in code and code[n][1].startswith("ret")):
                yield "load", a
        if "PTR" in t or "BCST" in t:
            if re.search(r"\{k[1-7]\}", t):
                yield "mask", a
        if re.match(r"v?p?maskmov", t):
            yield "mask", a


def place(operand):
    """-> base register, first byte, last byte + 1 of an operand [base+disp]; None for other operands"""
    if m := re.fullmatch(r"(\w+) PTR \[(\w+)([-+]0x\w+)?\]", operand):
        at = int(m[3] or "0", 16)
        return m[2], at, at + {"BYTE": 1, "WORD": 2, "DWORD": 4, "QWORD": 8, "XMMWORD": 16, "YMMWORD": 32}.get(m[1], 64)


def may_change(t, saved):
    """May this instruction write the place, or its base register?  (Not seen: writes through another register.)"""
    base, low, high = place(saved)
    name, _, rest = t.partition(" ")
    operands = re.sub(r"\{\w+\}", "", rest).split(",")
    for o in operands[:2 if re.match("xchg|xadd|mulx|cmpxchg", name) else 1]:
        p = place(o)
        if p and p[0] == base and p[1] < high and low < p[2] or "[" + base + "+r" in o:
            return not re.match("cmp$|test|push|prefetch|v?ldmxcsr", name)
        if re.fullmatch(r"\w+", o) and (o[-len(base) + 1:] == base[1:] or o.rstrip("dwbl") in (base, base[1:]) or base[2:] == "x" and o in (base[1] + "l", base[1] + "h")):
            return not re.match("cmp$|test|push", name) or base == "rsp"
    if base == "rsp":
        return name in ("push", "pop", "pushf", "popf", "leave", "enter") or name == "call" and low < 0
    if base == "rbp":
        return name in ("leave", "enter")
    return base not in ("rbx", "r12", "r13", "r14", "r15") or name == "cpuid"  # other registers have implicit writers


def frame_rule(path, code, symbols, entry):
    """Follows jumps and calls with the state of MXCSR: the caller's word, 0x1fbf, or something else."""
    CALLER, SAFE, OTHER = range(3)
    found, summary = set(), {}
    before = {n: a for a, (_, _, n) in code.items()}
    targets = set(symbols.values()) | {int(m[1], 16) for _, t, _ in code.values() if (m := re.search(r" ([0-9a-f]+) <", t))}

    def sets_safe_word(a):
        operand = code[a][1].split(" ", 1)[1]
        if m := re.search(r"\[rip.*# ([0-9a-f]+)", operand):
            return word_at(path, int(m[1], 16)) == "bf1f0000"
        for _ in range(8):  # mov DWORD PTR [x],0x1fbf just before, with nothing between that moves or writes x
            if a in targets:  # a jump may land after the mov
                return False
            a = before.get(a)
            t = code[a][1] if a else ""
            if t == "mov %s,0x1fbf" % operand:
                return True
            if (m := re.fullmatch(r"lea (\w+),(\[rsp\+\w+\])", t)) and operand == "DWORD PTR [%s]" % m[1]:
                operand = "DWORD PTR " + m[2]  # as compilers write it: lea rax,[rsp+4]; ldmxcsr [rax]
            elif m := re.fullmatch(r"(?:lea|mov) (r\w+),(?:rsp|\[rsp\+\w+\])", t):
                if m[1] in operand or t.endswith(operand[10:]):
                    return False
            elif not t.startswith(("stmxcsr", "vstmxcsr")) or t.endswith(" " + operand):
                return False
        return False

    def walk(start, word):
        """-> the set of states at ret"""
        if (start, word) in summary:
            return summary[start, word]
        out = summary[start, word] = set()
        todo, seen = [(start, word, ())], set()  # third: (place, state) of the words this function saved
        while todo:
            a, s, saved = state = todo.pop()
            if state in seen or a not in code:
                continue
            seen.add(state)
            t, n = code[a][1], code[a][2]
            t = re.sub("^" + SEG, "", t)
            if s != SAFE and MULT.match(t + " "):
                found.add(a)
            if re.match(r"v?ldmxcsr|fxrstor|xrstor", t):
                loaded = dict(saved).get(t.split(" ", 1)[1], OTHER) if "ldmxcsr" in t else OTHER
                todo.append((n, SAFE if "ldmxcsr" in t and sets_safe_word(a) else loaded, saved))
                continue
            saved = tuple(x for x in saved if not may_change(t, x[0]))
            if re.match(r"v?stmxcsr", t):
                operand = t.split(" ", 1)[1]
                todo.append((n, s, saved + ((operand, s),) if place(operand) else saved))
            elif t.startswith("ret"):
                out.add(s)
            elif m := re.match(r"(call|j\w+|loop\w*|xbegin) (?:([0-9a-f]+) <([^>+]+))?", t):
                target = int(m[2], 16) if m[2] else None
                if target is not None and m[3].endswith("@plt"):
                    target = symbols.get(m[3][:-4])
                if target is None:  # by pointer, or into another object: trusted to keep the word
                    if s != SAFE:
                        found.add(a)
                    todo += [(n, s, saved)] if m[1] == "call" else []
                    out.update([s] if m[1] != "call" else [])
                elif m[1] == "call":
                    todo += [(n, r, saved) for r in walk(target, s) or [s]]
                else:
                    todo += [(target, s, saved)] + ([(n, s, saved)] if m[1] != "jmp" else [])
            elif not re.match(r"ud2|hlt|int3", t):
                todo.append((n, s, saved))
        return out

    for name, a in symbols.items():
        if entry.search(name) and not name.endswith("@plt") and walk(a, CALLER) - {CALLER}:
            found.add(a)  # returns without restoring the caller's word
    return found


def lint(path, only=".", entry=None, allow=None):
    code, symbols = disassemble(path)
    assert code, "no code found"
    found = list(local_rules(code, re.compile(only)))
    if entry:
        assert any(re.search(entry, s) for s in symbols), "no entry matches"
        found += [("mxcsr", a) for a in sorted(frame_rule(path, code, symbols, re.compile(entry)))]
    rules = [l.split("#")[0].split(None, 2) + [0] for l in open(allow) if l.split("#")[0].strip()] if allow else []
    left = []
    for rule, a in found:
        for r in rules:
            if r[0] == rule and re.fullmatch(r[1], code[a][0]) and re.search(r[2].strip(), code[a][1]):
                r[3] += 1
                break
        else:
            left.append("%-6s %x %s: %s" % (rule, a, code[a][0], code[a][1]))
    return left + ["unused line of the allow-list: %s %s %s" % tuple(r[:3]) for r in rules if not r[3]], len(code)


ENTER, EXIT = "stmxcsr [rsp+4]; mov dword ptr [rsp+8],0x1fbf; ldmxcsr [rsp+8]; ", "; ldmxcsr [rsp+4]"
MUL = "vpmuludq ymm0,ymm1,ymm2"
REFUSED = {
    "load": ["mov rax,[rsp+8]", "mov rax,[rsi]", "mov r9d,[r13+4]", "movzx eax,byte ptr [rdi+3]", "mov rax,[rsi+0x1000]",
             ".byte 0x48,0x8b,0x44,0x26,8", ".byte 0x3e; mov rax,[rsi+8]", "mov rax,gs:[rsi+8]", "mov rax,[rsi*1+8]; mov rdx,[rbp-8]",
             "push rax; nop; pop rax", "push rax; pop rbx; add rax,rbx", "lodsq", "rep movsq", "leave", "mov eax,[esi+8]",
             ".byte 0x48; pop rax; nop", ".byte 0x3e; pop rax; nop", ".byte 0xf3; mov rax,[rsi]", "mov al,[rsi]", "push qword ptr [rsi]",
             "popfq", "mov rax,ds:[0x1000]", "movabs rax,[0x123456789]", "cmpsq", "scasq"],
    "mxcsr": [MUL, "vpmadd52luq zmm0,zmm1,zmm2", "vfmadd231pd ymm0,ymm1,ymm2", "pmuludq xmm0,xmm1", "vpmullq zmm0,zmm1,[rsi]",
              "vaddpd ymm0,ymm1,ymm2", "vcvtsi2sd xmm0,xmm0,rax", ENTER + "nop" + EXIT + "; " + MUL, MUL + "; " + ENTER + "nop" + EXIT,
              ENTER.replace("1fbf", "1f80") + MUL + EXIT, ENTER + MUL, "call g; ret; g: " + MUL, "jmp 1f; ret; 1: " + MUL,
              "jz 1f; " + ENTER + "1: " + MUL + EXIT, "call rax", "jmp rax", "call elsewhere@PLT",
              ENTER + "call g; " + MUL + EXIT + "; ret; g: ldmxcsr [rsp+4]", "ldmxcsr [rip+wrong]; " + MUL + EXIT,
              "mov dword ptr [rsp-8],0x1fbf; sub rsp,8; ldmxcsr [rsp-8]; " + MUL + EXIT,
              "mov dword ptr [rsp+8],0x1fbf; lea rbx,[rsp+8]; stmxcsr [rbx]; lea rax,[rsp+8]; ldmxcsr [rax]; " + MUL + "; ldmxcsr [rbx]",
              "call g; " + MUL + "; ret; g: " + ENTER + MUL + EXIT,
              ENTER + "stmxcsr [rbx]; mov dword ptr [rbx],0x1f80; ldmxcsr [rbx]; " + MUL + EXIT,
              ENTER + "stmxcsr [rbx]; add rbx,4; ldmxcsr [rbx]; " + MUL + EXIT,
              ENTER + "stmxcsr [rbx]; mov bl,al; ldmxcsr [rbx]; " + MUL + EXIT, ENTER + "stmxcsr [rbx]; mov bh,al; ldmxcsr [rbx]; " + MUL + EXIT,
              ENTER + "stmxcsr [r12]; mov r12d,eax; ldmxcsr [r12]; " + MUL + EXIT,
              "vplzcntq zmm0,zmm1", "vdpbf16ps zmm0,zmm1,zmm2", "xbegin 1f; ret; 1: " + MUL, "ldmxcsr [rip+writable]; " + MUL + EXIT,
              ENTER + MUL + "; ldmxcsr [rsp+12]", ENTER + MUL + "; ldmxcsr [rip+wrong]", ENTER + MUL + "; mov byte ptr [rsp+5],0" + EXIT,
              ENTER.split("; ", 1)[1] + MUL + EXIT, ENTER + MUL + "; push rax" + EXIT + "; add rsp,8",
              "stmxcsr [rsp+4]; mov dword ptr [rsp+8],0x1f80; jz 1f; mov dword ptr [rsp+8],0x1fbf; 1: ldmxcsr [rsp+8]; " + MUL + EXIT,
              ENTER + "stmxcsr [rbx+4]; mov [rbx],rax; ldmxcsr [rbx+4]; " + MUL + EXIT,
              ENTER + "stmxcsr [rdx]; mul rcx; ldmxcsr [rdx]; " + MUL + EXIT, ENTER + "stmxcsr [rbx]; xchg rax,rbx; ldmxcsr [rbx]; " + MUL + EXIT,
              (ENTER + "call g" + EXIT).replace("rsp+4", "rsp-4") + "; ret; g: nop"],
    "mask": ["vmovdqa64 zmm0{k1},[rsi]", "vmovdqu64 zmm0{k1}{z},[rsi]", "vpaddq zmm0{k2},zmm1,[rsi]", "vmovdqu64 [rdi]{k1},zmm0",
             "vpbroadcastq zmm0{k1},[rsi]", "vporq zmm0{k1},zmm1,[rsi]{1to8}", "vpmaskmovq ymm0,ymm1,[rsi]",
             "vpblendmq zmm0{k1},zmm1,[rsi]", "vpcmpeqq k2{k1},zmm1,[rsi]", "vpermi2q zmm0{k1},zmm1,[rsi]", "vpermq ymm0{k1}{z},ymm1,[rsi]",
             "vpshufb ymm0{k1},ymm1,[rsi]"],
    "banned": ["div rcx", "idiv ecx", "div qword ptr [rsi]", "bsf rax,rcx", "bsr rax,rcx", "vpgatherqq ymm0,[rsi+ymm1*8],ymm2", "pext rax,rbx,rcx",
               "vpcompressq zmm0{k1},zmm1", "fld1", "repe cmpsb", ENTER + "vsqrtpd ymm0,ymm1" + EXIT, ENTER + "vdivsd xmm0,xmm1,xmm2" + EXIT,
               "xlatb", "bt [rsi],rax", "bts [rsi],eax", "vpcmpestri xmm0,xmm1,0", "rep stosq", "repne scasb",
               "jmp 1f; .byte 0xb8; 1: mov rax,[rsi]; nop; nop", ".byte 0x06"]}
PASSED = ["mov rax,[rsp+rbp*1+8]", ".byte 0x48,0x8b,0x04,0x35,8,0,0,0", "mov rax,[rip+right]", "add rax,[rsp+8]", "mulx rax,rcx,[rsi]",
          "cmovz rax,[rsi]", "vmovdqu ymm0,[rsi]", "mov [rsp+8],rax", "push rbx; push r12; nop; pop r12; pop rbx", "vpermi2q zmm0{k1},zmm1,zmm2", "vpermi2q zmm0,zmm1,[rsi]",
          "vpblendmq zmm0{k1},zmm1,zmm2", ENTER + MUL + EXIT, ENTER + "call g" + EXIT + "; ret; g: " + MUL, ENTER + "call rax" + EXIT,
          "stmxcsr [rsp+4]; ldmxcsr [rip+right]; " + MUL + EXIT, "lea rax,[rsi+8]", ENTER + "call g; " + MUL + EXIT + "; ret; g: " + ENTER + MUL + EXIT,
          "mov dword ptr [rsp+8],0x1fbf; lea rbx,[rsp+4]; stmxcsr [rbx]; lea rax,[rsp+8]; ldmxcsr [rax]; " + MUL + "; ldmxcsr [rbx]", "tzcnt rax,rcx", "vpaddq ymm0,ymm1,[rsi]",
          "bt qword ptr [rsi],5", "bt rax,rcx", "movabs rax,0x123456789", "movsx eax,byte ptr [rsi]", ENTER + "mov [rsp+8],rax; cmp dword ptr [rsp+4],0" + EXIT]


def selftest():
    bad = 0
    with tempfile.TemporaryDirectory() as d:
        for rule, text in [(r, t) for r, ts in REFUSED.items() for t in ts] + [(None, t) for t in PASSED]:
            with open(d + "/t.s", "w") as f:
                f.write(".intel_syntax noprefix\n.globl f\nf: %s; ret\n.section .rodata\nright: .long 0x1fbf\nwrong: .long 0x1fa0\n.data\nwritable: .long 0x1fbf\n" % text)
            run("cc", "-shared", "-nostdlib", "-o", d + "/t.so", d + "/t.s")
            got = {l.split()[0] for l in lint(d + "/t.so", entry="^f$")[0]}
            if (rule not in got) if rule else got:
                bad += 1
                print("WRONG: %s: expected %s, got %s" % (text, rule, got))
    print("%d deliberate violations, %d clean snippets, %d wrong answers" % (sum(map(len, REFUSED.values())), len(PASSED), bad))
    return bad


if __name__ == "__main__":
    if sys.argv[1:] == ["--selftest"]:
        sys.exit(1 if selftest() else 0)
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("object"), ap.add_argument("--only", default="."), ap.add_argument("--entry"), ap.add_argument("--allow")
    args = ap.parse_args()
    sys.setrecursionlimit(100000)
    lines, n = lint(args.object, args.only, args.entry, args.allow)
    print("\n".join(lines + ["%d instructions read, %d listed" % (n, len(lines))]))
    sys.exit(1 if lines else 0)
