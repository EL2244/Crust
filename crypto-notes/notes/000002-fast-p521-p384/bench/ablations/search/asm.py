"""The text of x86-64 assembly as data: parsing, printing, and what an instruction reads and writes.

Syntax is AT&T as LLVM prints it: size suffixes, destination last.
"""
import re

GPR = "rax rcx rdx rbx rsp rbp rsi rdi r8 r9 r10 r11 r12 r13 r14 r15".split()
SAVED = "rbx rbp r12 r13 r14 r15".split()          # kept across calls (System V)
_LOW = {"rax": "eax ax al", "rcx": "ecx cx cl", "rdx": "edx dx dl", "rbx": "ebx bx bl", "rsp": "esp sp spl",
        "rbp": "ebp bp bpl", "rsi": "esi si sil", "rdi": "edi di dil"}
SUB = {r: dict(zip((64, 32, 16, 8), [r] + (_LOW[r].split() if r in _LOW else [r + "d", r + "w", r + "b"]))) for r in GPR}
FULL = {n: r for r in GPR for n in SUB[r].values()}
FULL.update(ah="rax", bh="rbx", ch="rcx", dh="rdx")


def family(name):
    """The architectural register behind a name: rax for eax, v3 for xmm3/ymm3/zmm3, k1 for k1."""
    if name in FULL:
        return FULL[name]
    if name[1:3] == "mm":
        return "v" + name[3:]
    return name


class Label:
    def __init__(self, name):
        self.name = name

    def __str__(self):
        return self.name + ":"


class Line:
    """A directive (starts with a dot) or an annotation (starts with #@ or /*)."""
    def __init__(self, text):
        self.text = text

    def __str__(self):
        return self.text if self.text[0] in "#/" else "  " + self.text


class Ins:
    """One instruction, with its operands as text."""
    def __init__(self, op, ops=(), pre=""):
        self.op, self.ops, self.pre = op, list(ops), pre

    def __str__(self):
        return "  " + (self.pre + " " if self.pre else "") + self.op + (" " + ", ".join(self.ops) if self.ops else "")


def is_call(op): return op in ("call", "callq")
def is_ret(op): return op in ("ret", "retq")
def is_jump(op): return op[0] == "j"
def ends(op): return is_ret(op) or op in ("jmp", "jmpq", "ud2")


def split_operands(s):
    out, depth, cur = [], 0, ""
    for c in s:
        depth += c in "({"
        depth -= c in ")}"
        if c == "," and depth == 0:
            out.append(cur.strip())
            cur = ""
        else:
            cur += c
    if cur.strip():
        out.append(cur.strip())
    return out


def parse_line(line):
    """One line of normalised text to an item, or None."""
    s = line.strip()
    if s.startswith("#@") or s.startswith("/*"):
        return Line(s)
    s = s.split("#")[0].strip()
    if not s:
        return None
    if s.endswith(":"):
        return Label(s[:-1])
    if s[0] == ".":
        return Line(re.sub(r"\s+", " ", s))
    m = re.match(r"((?:\{\w+\}\s*|rep\s+|lock\s+)*)(\S+)\s*(.*)", s)
    return Ins(m[2], split_operands(m[3]), " ".join(m[1].split()))


MEM = re.compile(r"^([^(]*)\((?:%(\w+))?(?:,\s*%(\w+)(?:,\s*(\d))?)?\)(.*)$")


def mem(o):
    """(displacement text, base, index, scale, decoration) of a memory operand, else None."""
    m = MEM.match(o) if isinstance(o, str) else None
    return (m[1], m[2], m[3], int(m[4] or 1), m[5]) if m else None


def mem_text(disp, base, index=None, scale=1, deco=""):
    d = "" if disp in (0, "0", "") and base else str(disp or 0)
    return d + "(" + ("%" + base if base else "") + (f",%{index},{scale}" if index else "") + ")" + deco


def regs_in(o):
    return [family(r) for r in re.findall(r"%(\w+)", o) if r != "rip"]


# ---- which operands are read and written ----
# The last operand is the destination. The tables say where that is not the whole truth.
_NO_DEST = re.compile(r"(cmp|test|bt|push)[bwlq]?$|v?ptest$|vtestp|ktest|kortest|v?u?comis|prefetch|nop|j|call|ret|v?ldmxcsr|"
                      r"lfence|mfence|sfence|clc|stc|cmc|cld|vzero|endbr|ud2|cqto|cltq|cltd|leave|mul[bwlq]$|div|idiv|stos|movs[bwlq]$")
_WRITE_ONLY = re.compile(r"(mov|lea|pop|rorx|sarx|shlx|shrx|andn|bzhi|bextr|blsi|blsr|blsmsk|pext|pdep|popcnt|lzcnt|tzcnt|set|"
                         r"mulx|pshuf[dlh]|pmovmsk|pextr|cvt|stmxcsr)")
_V_ACCUMULATES = re.compile(r"vf(n)?m(add|sub)|vpmadd52|vpternlog|vperm[ti]2|vpdp|vpsh[lr]dv|vfixupimm|vp?gather")
_IMPLICIT = {  # mnemonic: (reads, writes)
    "mulx": (["rdx"], []), "mulq": (["rax"], ["rax", "rdx"]), "mull": (["rax"], ["rax", "rdx"]),
    "cqto": (["rax"], ["rdx"]), "cltq": (["rax"], ["rax"]), "cltd": (["rax"], ["rdx"]),
    "stosq": (["rax", "rcx", "rdi"], ["rcx", "rdi"]), "stosb": (["rax", "rcx", "rdi"], ["rcx", "rdi"]),
    "movsq": (["rcx", "rsi", "rdi"], ["rcx", "rsi", "rdi"]), "movsb": (["rcx", "rsi", "rdi"], ["rcx", "rsi", "rdi"]),
    "vzeroupper": ([], ["upper"]),                      # the upper parts of vector registers 0 to 15
    "leave": (["rbp"], ["rbp", "rsp"]), "leaveq": (["rbp"], ["rbp", "rsp"]),
}


def roles(op, n, merging=False):
    """For each of n operands: 'r', 'w' or 'rw'. merging: the destination has a mask without {z}."""
    r = ["r"] * n
    if n == 0 or _NO_DEST.match(op) or (op.startswith("imul") and n == 1):
        return r
    if op.startswith("xchg") or op.startswith("xadd"):
        return ["rw"] * n
    if op.startswith("mulx"):
        return ["r", "w", "w"]
    if op[0] in "vk":
        r[-1] = "rw" if merging or _V_ACCUMULATES.match(op) else "w"
    elif _WRITE_ONLY.match(op) and not re.match(r"mov[hl]p", op) or (op.startswith("imul") and n == 3):
        r[-1] = "w"
    else:
        r[-1] = "rw"
    return r


def implicit(op, n):
    if op.startswith("imul") and n == 1:
        return ["rax"], ["rax", "rdx"]
    return _IMPLICIT.get("mulx" if op.startswith("mulx") else op, ([], []))


def is_zeroing(i):
    """xor r, r and the like: the old value is not read."""
    return re.match(r"v?p?xor|sub[lq]$|kxor", i.op) and len(i.ops) >= 2 and str(i.ops[0]) == str(i.ops[1]) \
        and mem(i.ops[0]) is None and (len(i.ops) == 2 or "{%k" not in str(i.ops[2]))


def effects(i):
    """(registers read, registers written) of an instruction whose operands are all text."""
    merging = bool(i.ops) and "{%k" in i.ops[-1] and "{z}" not in i.ops[-1]
    rd, wr = (list(x) for x in implicit(i.op, len(i.ops)))
    for o, role in zip(i.ops, roles(i.op, len(i.ops), merging)):
        rs = regs_in(o)
        if mem(o) or not o.startswith("%"):
            rd += rs
            continue
        rd += rs[1:]
        if "r" in role and not is_zeroing(i):
            rd.append(rs[0])
        if "w" in role:
            wr.append(rs[0])
            name = re.match(r"%(\w+)", o)[1]
            if name in FULL and name not in (SUB[rs[0]][64], SUB[rs[0]][32]):
                rd.append(rs[0])                      # a write of 8 or 16 bits keeps the rest
    if i.op == "vzeroall":
        wr += [f"v{n}" for n in range(16)]
    return rd, wr
