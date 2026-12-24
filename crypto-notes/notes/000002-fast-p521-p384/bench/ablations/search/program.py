"""A kernel file: its text in pieces, its blocks, and what is seen when it runs."""
import collections, ctypes, os, random, re, struct, subprocess, sys
import asm, flow, forms
from asm import GPR, SAVED, Ins, Label, Line, is_call, is_jump, is_ret, mem
HERE = forms.HERE
BIT = {r: 1 << n for n, r in enumerate(GPR + [f"v{n}" for n in range(32)] + [f"k{n}" for n in range(8)] + list(flow.FLAGS))}
bits = lambda names: sum(BIT.get(x, 0) for x in set(names))
names = lambda mask: {r for r, b in BIT.items() if mask & b}
CALL = """.text
.globl ks_call
ks_call: push %rbx; push %rbp; push %r12; push %r13; push %r14; push %r15
  mov %rsp, Lks_rsp(%rip); mov %rdi, %rax; mov %rcx, %rsp; mov %rsi, %rdi; mov %rdx, %rsi
  call *%rax
  mov Lks_rsp(%rip), %rsp; pop %r15; pop %r14; pop %r13; pop %r12; pop %rbp; pop %rbx; vzeroupper; ret
.p2align 12
Lks_stub: .skip 8192
.data
.globl z_log, Lz_log
.hidden Lz_log
z_log:
Lz_log: .quad 0
Lks_rsp: .quad 0
.section .rodata
.p2align 6
.globl Lks_lanes
.hidden Lks_lanes
Lks_lanes: .quad 0, 1, 2, 3, 4, 5, 6, 7
.section .note.GNU-stack
"""
virtual = lambda text: any(int(n) > 31 for n in re.findall(r"%[xyz]mm(\d+)", text))


def movable(i):
    if isinstance(i, Ins) and ('sae}' in str(i) or i.ops and mem(i.ops[-1]) and '{%k' in i.ops[-1]): return False      # rounding operands and masked stores stay
    return flow.movable(i) and not re.match(r"vp?gather|vp?scatter|p[a-z]+$|movdq|mov[au]p|mov[hl]p|vp?maskmov|vp?compress|vp?expand", i.op) or \
        isinstance(i, Ins) and re.match("pdep|pext|prefetch|popcnt", i.op)


def image(path):
    """the bytes of a library by address"""
    data = open(path, "rb").read()
    at, n, out = int.from_bytes(data[32:40], "little"), int.from_bytes(data[56:58], "little"), bytearray()
    for k in range(n):
        kind, _, offset, address, _, size = struct.unpack_from("<IIQQQQ", data, at + 56 * k)
        if kind == 1: out += bytes(address - len(out)) + data[offset:offset + size]
    return bytes(out)


def note(value):
    """code that appends a word to the log and changes nothing else"""
    return f"lea -128(%rsp), %rsp\npush %rax\npush %rcx\n{value}, %rax\nmov Lz_log(%rip), %rcx\nmov %rax, (%rcx)\nlea 8(%rcx), %rcx\n" \
           "mov %rcx, Lz_log(%rip)\npop %rcx\npop %rax\nlea 128(%rsp), %rsp\n"


class Item:
    """a line of the text that is assembled: its place n, and whether it is code"""
    def __init__(self, n, text, it, code):
        self.n, self.text, self.it, self.code, self.comment = n, text, it, code, isinstance(it, Line) and it.text[0] in "#/"


class Block:
    """units: (line numbers in the kernel file, instruction); items: the item of each unit"""
    def __init__(self, units, label, tail):
        self.units = self.code = units
        self.label, self.tail = label, tail
        self.loop = bool(tail and is_jump(tail[-1].op) and tail[-1].ops[0] == label and not tail[-1].op.startswith("jmp"))


def blocks_of(text, least=8):
    """Straight runs of instructions that may move. The instruction that sets the flags for a closing jump stays."""
    items, out, run, label, k = flow.code(text) + [(None, None)] * 2, [], [], None, 0
    while k < len(items) - 2:
        (n, it), (n1, after) = items[k], items[k + 1]
        closing = isinstance(after, Ins) and is_jump(after.op) and not after.op.startswith("jmp") and isinstance(it, Ins) and (flow.flags(it) or "  ")[1]
        if isinstance(it, Ins) and it.op == "jmp" and isinstance(after, Label) and after.name == it.ops[0] and len(re.findall(rf"\b{re.escape(after.name)}\b", text)) == 2:
            run.append(((n, n1), Ins("nop"))); k += 1
        elif movable(it) and not closing: run.append(((n,), it))
        elif isinstance(it, Line) and it.text.startswith("/*"): pass
        else:
            rest = [x for _, x in items[k:k + 4] if not (isinstance(x, Label) and len(re.findall(rf"\b{re.escape(x.name)}\b", text)) == 1)]
            tail = rest[:2] if len(rest) > 1 and all(isinstance(x, Ins) for x in rest[:2]) and is_jump(rest[1].op) and not is_jump(rest[0].op) and not movable_run(rest[0], rest[1]) else []
            if sum(u[1].op[0] == "v" for u in run) >= least: out.append(Block(run, label, tail))
            label = it.name if isinstance(it, Label) else it.text.split()[2] if isinstance(it, Line) and it.text.startswith("#@ func ") else None
            run = []
        k += 1
    return out


def condition(op):
    return "" if op.startswith("jmp") else flow._CONDITION.get(op[1:], flow.FLAGS)


def movable_run(i, jump):
    return jump.op.startswith("jmp") or not (flow.flags(i) or "  ")[1]


def access(i):
    """(operand, bytes, kind) for trace.c"""
    if flow.is_nop(i) or re.match("lea|prefetch|push|pop|call|ret|j|stos", i.op): return None
    for o, role in zip(i.ops, asm.roles(i.op, len(i.ops))):
        if m := mem(o):
            try: n, sure = forms.size(i.op, i.ops), "{%k" not in i.ops[-1] and "maskmov" not in i.op
            except (AssertionError, KeyError): n, sure = (4, True) if "mxcsr" in i.op else (64, False)
            if "stmxcsr" in i.op: role = "w"
            return m, n, ("r" in role) | ("w" in role) * (2 if sure else 4)
    assert not i.pre.startswith("rep") or i.op.startswith("stos"), i
    return None


class Program:
    """A kernel file; its function is called as f(state, count). only: the names of the blocks to work on."""
    def __init__(self, path, text, only=None):
        self.path, self.text, self.function = path, text, re.search(r"#@ func (\w+)", text)[1]
        self.items, at = [], {}
        def add(text, it, code): self.items.append(Item(len(self.items), text, it, code))
        add(".text", None, False)
        for n, it in flow.code(text):
            if isinstance(it, Line) and it.text.startswith("#@ func "): add(f".globl {self.function}; {self.function}:", Label(self.function), True)
            elif not (isinstance(it, Label) and it.name == self.function): at[n] = len(self.items); add(str(it), it, True)
        for l in [".section .rodata"] + text.partition("#@ data")[2].split("\n"): add(l, None, False)
        self.blocks = blocks_of(text, 1 if virtual(text) else 8)
        for b in self.blocks:
            b.items = [self.items[at[lines[0]]] for lines, _ in b.code]
            self.ends(b, text)
        if only and not virtual(text): self.blocks = [b for b in self.blocks if b.name in only]

    def ends(self, b, text):
        """narrow: the file uses no more of a register than the block's width; used: those that the file writes.
        entered: for a loop, the lines of the kernel file before which code for its start can stand, or None"""
        wide = max(re.findall(r"%([xyz])mm", " ".join(str(i) for _, i in b.code)))
        b.narrow = max(re.findall(r"%([xyz])mm", text)) == wide
        items = flow.code(text)
        b.used = {r for _, i in items if isinstance(i, Ins) for r in flow.registers(i)[1] if r[0] == "v"}
        b.entered, b.pad, b.number = None, None, {}
        b.name = b.label or f"{os.path.basename(self.path)[:-2]}:{b.code[0][0][0] + 1}"
        b.stem = re.search(r"^\s*(L\w+):", text, re.M)[1] if re.search(r"^\s*(L\w+):", text, re.M) else "L" + re.search(r"#@ func (\w+)", text)[1]
        if not b.loop: return
        at = next(k for k, (_, x) in enumerate(items) if isinstance(x, Label) and x.name == b.label)
        b.left = next(n for n, x in items[at:] if isinstance(x, Ins) and str(x) == str(b.tail[-1])) + 1
        jumps = [(n, x) for n, x in items if isinstance(x, Ins) and b.label in re.findall(r"[\w.$]+", " ".join(x.ops)) and n != b.left - 1]
        k = at
        while isinstance(items[k - 1][1], Line) and not items[k - 1][1].text.startswith("#@ func"): k -= 1
        b.pad = next((items[j][0] + 1 for j in range(at - 1, k - 1, -1) if items[j][1].text.startswith(".p2align")), None)
        if all(x.op == "jmp" for _, x in jumps):
            b.entered = [n for n, _ in jumps] + ([] if asm.ends(getattr(items[k - 1][1], "op", "-")) else [items[k][0]])

    def assign(self, count):
        """For text with virtual registers: which of them live at the ends of blocks, and a register for each of those; a new text if some have to pass through memory."""
        items = flow.code(self.text)
        at = {x.name: k for k, (_, x) in enumerate(items) if isinstance(x, Label)}
        line, live, again = {n: k for k, (n, _) in enumerate(items)}, [frozenset()] * (len(items) + 1), True
        while again:
            again = False
            for k in range(len(items) - 1, -1, -1):
                i, new = items[k][1], live[k + 1]
                if isinstance(i, Ins):
                    rd, wr = ({r for r in s if r[0] == "v"} for s in flow.registers(i))
                    new = ((frozenset() if asm.ends(i.op) else new) | (live[at[i.ops[0]]] if is_jump(i.op) and i.ops[0] in at else frozenset())) - wr | rd
                if new != live[k]: live[k], again = new, True
        ends, number = [], {}
        for b in self.blocks:
            scalar = lambda s: {r for r in s if r[0] != "v"}
            b.live_in, b.live_out = scalar(b.live_in) | live[line[b.code[0][0][0]]], scalar(b.live_out) | live[line[b.code[-1][0][-1]] + 1]
            ends += [b.live_in, b.live_out]; b.number = number
        for r in sorted({r for e in ends for r in e if r[0] == "v"}, key=lambda r: int(r[1:])):
            taken = {number.get(x) for e in ends if r in e for x in e}
            number[r] = int(r[1:]) if int(r[1:]) < count and int(r[1:]) not in taken else next((n for n in range(count * 3 // 4) if n not in taken), None)
        if over := [r for r in number if number[r] is None]:      # these pass through the top of the largest scratch area
            text = self.text
            m, w = max(re.finditer(r"^#@ scratch (\w+) (-?\d+) (-?\d+)", text, re.M), key=lambda m: int(m[3]) - int(m[2])), max(re.findall(r"%([xyz])mm", text))
            size, lines = forms.WIDTH[w], text.split("\n")
            word = {r: f"{int(m[3]) - size * (k + 1)}(%{m[1]})" for k, r in enumerate(over)}
            move = "vmovdqu64" if count > 16 else "vmovdqu"
            for b in self.blocks:
                a, z = b.code[0][0][0], b.code[-1][0][-1]
                seen = [set().union(*(flow.registers(i)[s] for _, i in b.code)) for s in (0, 1)]
                lines[z] += "".join(f"\n  {move} %{w}mm{r[1:]}, {word[r]}" for r in over if r in b.live_out and r in seen[1])
                lines[a] = "".join(f"  {move} {word[r]}, %{w}mm{r[1:]}\n" for r in over if r in b.live_in and r in seen[0]) + lines[a]
            return "\n".join(lines).replace(m[0], f"#@ scratch {m[1]} {m[2]} {int(m[3]) - size * len(over)}")

    def link(self, t, name, lines):
        """lines: item -> text"""
        open(t + "/kernel.s", "w").write("\n".join(map(lines, self.items)).replace("{vex}", "{evex}") + "\n.section .note.GNU-stack\n")
        open(t + "/call.s", "w").write(CALL)
        r = subprocess.run(["cc", "-shared", "-nostdlib", "-Wl,-z,defs,-Bsymbolic", "-o", f"{t}/{name}", t + "/call.s", t + "/kernel.s"], capture_output=True, text=True)
        if r.returncode: sys.exit(r.stderr[-3000:])
        return {l.split()[2]: int(l.split()[0], 16) for l in subprocess.run(["nm", f"{t}/{name}"], capture_output=True, text=True).stdout.split("\n") if len(l.split()) == 3}

    def calls(self, count):
        """[(bytes of the state that are compared, state, count)], the timed calls first"""
        m = re.search(r"#@ state (\S+) *(\w*)", self.text)
        start = os.path.join(os.path.dirname(self.path), m[1])
        state = lambda: open(start, "rb").read() if not m[2] else b"".join((random.getrandbits(64) & int(m[2], 16)).to_bytes(8, "little") for _ in range(int(m[1]) // 8))
        wanted = min([1 << 14] + [int(x) for x in re.findall(r"^#@ scratch rdi (\d+)", self.text, re.M)])
        return [(min(len(s), wanted), s, n) for n in (count, count, 1, 2, 3) for s in [state()]]

    def observe(self, t, calls, scratch):
        """Runs the calls with every address logged. scratch: (base register, from, to) that blocks may write."""
        strip = virtual(self.text)
        start = {b.items[0].n: (k, b.items) for k, b in enumerate(self.blocks)}
        ins, segs, before, open_ = [], [], collections.defaultdict(str), None
        for x in self.items:
            i = x.it
            if x.n in start or isinstance(i, Label) and not (open_ and x.n <= open_[4]): open_ = None
            if not isinstance(i, Ins) or not x.code: continue
            if open_ is None:
                k, c = start.get(x.n, (-1, None))
                tail = c and self.blocks[k].tail and next(y.n for y in self.items[c[-1].n + 1:] if isinstance(y.it, Ins) and is_jump(y.it.op))
                segs.append(open_ := [len(ins), 0, k, 0, tail or (c[-1].n if c else -1), c[-1].n if c else -1])
                before[x.n] += note(f"movabs $" + str(1 << 63 | len(segs) - 1))
                if c:
                    b = self.blocks[k]
                    b.probes = scratch
                    for s in b.probes:
                        before[x.n] += note(f"lea {s[1] + 144 * (s[0] == 'rsp')}(%{s[0]})"); ins.append((0, 0, s[2] - s[1], 8)); open_[1] += 1; open_[3] += 1
            inside = x.n <= open_[5]
            rd, wr = flow.registers(i) if not (inside and i.op == "jmp") else ((), ())
            fr, fw = flow.flags(i) or (condition(i.op), "") if is_jump(i.op) else flow.flags(i) or ("", "")
            a = access(i)
            if a and a[0][1] == "rip" and not inside: a = None
            if a: before[x.n] += note("lea " + (asm.mem_text(a[0][0], "rip") if a[0][1] == "rip" else asm.mem_text(forms.number(a[0][0]) + 144 * (a[0][1] == "rsp"), *a[0][1:4])))
            ins.append((bits(rd) | bits(fr), bits(wr) | bits(fw), *(a[1:] if a else (0, 0))))
            open_[1] += 1; open_[3] += inside
            if x.n == open_[4] or x.n > open_[4] and (is_call(i.op) or is_ret(i.op) or is_jump(i.op)): open_ = None
        drop = lambda x: strip and isinstance(x.it, Ins) and "mm" in x.text and x.it.op[0] == "v"
        self.link(t, so := f"log{len(os.listdir(t))}.so", lambda x: before.get(x.n, "") + ("" if drop(x) else x.text))
        subprocess.run(["cc", "-O2", "-shared", "-fPIC", "-o", t + "/trace.so", HERE + "/trace.c"], check=True)
        lib, T, s64, u64 = ctypes.CDLL(f"{t}/{so}"), ctypes.CDLL(t + "/trace.so"), ctypes.c_int64, ctypes.c_uint64
        class B(ctypes.Structure):
            _fields_ = [(n, s64) for n in "n runs seen again pairs".split()] + [(n, u64) for n in "live_in live_out exit".split()] + \
                       [(n, ctypes.POINTER(s64)) for n in "first cls low flags pair".split()] + [("probe", ctypes.POINTER(ctypes.c_uint8))] + [(n, ctypes.POINTER(s64)) for n in "lo hi writes rep".split()]
        table, keep = (B * len(self.blocks))(), []
        for k, b in enumerate(self.blocks):
            s = next(s for s in segs if s[2] == k)
            b.access = [x for x in ins[s[0]:s[0] + s[3]] if x[3]]
            table[k].n = n = sum(1 for x in ins[s[0]:s[0] + s[1]] if x[3])
            for f in "first cls low flags lo hi writes rep pair".split(): setattr(table[k], f, (s64 * (n + 1 if f != "pair" else 3 << 14))())
            table[k].probe = (ctypes.c_uint8 * (1 + sum(p[2] - p[1] for p in b.probes)))()
        flat = lambda rows: (u64 * (4 * len(rows)))(*[v % 2**64 for r in rows for v in r[:4]])
        T.tables(I := flat(ins), S := flat(segs), table)
        log, stack, at = ctypes.create_string_buffer(1 << 28), ctypes.create_string_buffer(1 << 20), u64.in_dll(lib, "z_log")
        low = ctypes.addressof(stack)
        buffers = [ctypes.create_string_buffer((1 << 14) + 4096 + 64) for _ in calls]
        shift = [64 * random.randrange(64) for _ in range(2 * len(calls))]
        for second in (0, 1):
            for n, (size, state, count) in enumerate(calls):
                where = (ctypes.addressof(buffers[n]) + 63 & ~63) + shift[2 * n]
                ctypes.memmove(where, state, len(state))
                at.value, top = ctypes.addressof(log), (low + (1 << 20) - 8192 & ~63) - shift[2 * n + 1]
                lib.ks_call(getattr(lib, self.function), u64(where), u64(count), u64(top))
                words = s64((at.value - ctypes.addressof(log)) // 8)
                if second: T.overlaps(log, words)
                else: T.liveness(log, words, u64(low), u64(top), u64(where + size), u64(where + (1 << 14)), u64(bits(SAVED + ["rax", "rsp"])), n == 0)
            for k, b in enumerate(self.blocks * (not second)):
                x, reps = table[k], []
                for j, a in enumerate(b.access):
                    c, off = x.cls[j], x.first[j] - x.first[x.cls[j]]
                    if c == j: reps.append(c); x.lo[c], x.hi[c] = 0, a[2]
                    x.lo[c], x.hi[c], x.writes[c] = min(x.lo[c], off), max(x.hi[c], off + a[2]), x.writes[c] | a[3] & 14
                for j, c in enumerate(reps + [-1]): x.rep[j] = c
        for k, b in enumerate(self.blocks):
            x, at = table[k], 0
            b.runs, b.again, b.seen, b.live_in, b.live_out, b.exit = x.runs, x.again, x.seen, names(x.live_in), names(x.live_out), names(x.exit)
            b.place = [(x.cls[j], x.first[j] - x.first[x.cls[j]], (x.first[j] % x.low[j], x.low[j]), x.flags[j]) for j in range(len(b.access))]
            b.overlaps = [tuple(x.pair[3 * j:3 * j + 3]) for j in range(x.pairs)]
            b.dead = []
            for p in b.probes: b.dead.append([not v for v in x.probe[at:at + p[2] - p[1]]]); at += p[2] - p[1]
