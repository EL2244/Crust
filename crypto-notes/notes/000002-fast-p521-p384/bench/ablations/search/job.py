"""Writes the job for climb.c, and makes kernel text of what it found."""
import re, struct, subprocess, tempfile
import asm, cores, forms, program
from asm import GPR, Ins, Label, Line, is_call, is_jump, mem
from forms import CLASSES, Form, class_of, forms_of
KINDS = "OP STORE FIXED MADD VAL JOIN PERM NOP".split()
NOPS = [None, "nop", "xchgw %ax, %ax", "nopl (%rax)", "nopl 1(%rax)", "nopl 1(%rax,%rax)", "nopw 1(%rax,%rax)", "nopl 305419896(%rax)", "nopl 305419896(%rax,%rax)",
        "nopw 305419896(%rax,%rax)", "nopw %cs:305419896(%rax,%rax)"]
CONDITIONS = "o no b ae e ne be a s ns p np l ge le g".split()
SAME = dict(c="b", nc="ae", nb="ae", nae="b", z="e", nz="ne", na="be", nbe="a", nge="l", nl="ge", ng="le", nle="g")
hexa = lambda b: bytes(b).hex() or "-"
mask = lambda names: program.bits(names) & 0xffff | program.bits(names) >> 48 << 16


def tables(evex):
    T = {}
    for w in (16, 32, 64):
        for fp in (0, 1):
            if w < 64 or evex:
                T["copy", w, fp] = Form(("vmovdqa", "vmovapd")[fp], [("s", 0, w), ("d", w, "", None)], (("vmovdqu", "vmovupd")[fp], None), evex)
                T["put", w, fp] = Form(("vmovdqu", "vmovupd")[fp], [("s", 0, w), ("m",)], evex=evex)
    for fp in (0, 1): T["clear", fp] = Form("vxorpd" if fp and not evex else "vpxor", [("d", 16, "", None)] * 3, evex=evex)
    return T


def sum_forms(s, evex):
    w, k = s["width"], s["kind"]
    tokens = [("s", 0, w), ("s", 1, w), ("d", w, "", None)]
    add = forms_of("vpadd" + k if k in "qd" else "vp" + k, tokens, evex)
    return add + [Form("vpsub" + k, tokens, None, evex) if k in "qd" else add[0]]


def form_row(f):
    sources = [t[1] for t in f.tokens if isinstance(t, tuple) and t[0] == "s"] + [f.tied] * (f.tied is not None)
    bit = lambda fields: sum(1 << n for n in set(fields))
    field = [bit(f.field.get(j, [])) | bit(f.dfield) * (j == f.tied) for j in range(4)]
    rm = -2 if f.rm == ("m",) else f.rm[1] if f.rm and field[f.rm[1]] & 8 else -1
    twin = next((g for g in Form.table.values() if g is not f and g.op == f.op and g.evex == f.evex and g.tokens == (f.tokens[1], f.tokens[0]) + f.tokens[2:] and forms.COMMUTES.match(f.op)), None) if len(f.tokens) == 3 else None
    width = max(t[2] if t[0] == "s" else t[1] for t in f.tokens if isinstance(t, tuple) and len(t) > 1)
    move = bool(forms.MOVE.match(f.op)) and not f.masked and rm >= 0
    cls = [0 if move and not v or f.all and "xor" in f.op else CLASSES.index(class_of(f.mnemonic(1, v) or f.mnemonic(0, v) or f.op, f.tokens, v)) for v in range(3)]
    row = [1 + max(sources, default=-1), -1 if f.tied is None else f.tied, rm, f.rm[2] if rm >= 0 else 0, f.element, bit(f.dfield), *field, twin.id if twin else -1, *cls, width, int(f.tokens[-1] == ("m",)), int(move)]
    for e in (0, 1):
        for p in f.proto[e]: row += [hexa(p[0]), hexa(p[1]), p[2]] if p else ["-", "-", 0]
    return row


def address(text, nm):
    d, base, index, scale, _ = mem(text)
    if base == "rip":
        m = re.fullmatch(r"([A-Za-z_.$][\w.$]*)([-+]\w+)?", d)
        return [16, 17, 1, nm.get(m[1], 0) + int(m[2] or "0", 0)]
    return [GPR.index(base) if base else 17, GPR.index(index) if index else 17, scale, forms.number(d)]


def fixed(items, lib):
    """bytes, place of a displacement from the instruction pointer, target less the length up to the end of its instruction, symbol"""
    if not lib: return b"".join(forms.assemble([re.sub(r"[\w.$]+([-+]\w+)?\(%rip", "0(%rip", x.it.pre + str(x.it).split("#")[0]) for x in items])), -1, 0, None
    nm, image = lib
    start, out = nm[f"Lz{items[0].n}a"], (-1, 0, None)
    for x in items:
        b = nm[f"Lz{x.n}b"]
        o = next((o for o in getattr(x.it, "ops", ()) if "(%rip)" in o), x.it.ops[0] if isinstance(x.it, Ins) and (is_call(x.it.op) or is_jump(x.it.op)) else None)
        if o:
            m = re.match(r"([A-Za-z_.$][\w.$]*)([-+]\w+)?", o)
            target = nm[m[1]] + int(m[2] or "0", 0)
            fix = next(k for k in (4, 5, 6, 8) if b + struct.unpack_from("<i", image, b - k)[0] == target)
            out = (b - fix - start, target - (b - start), m[1])
    return (image[start:nm[f"Lz{items[-1].n}b"]],) + out


def block_rows(L, regs, lib):
    nm, span = lib[0] if lib else {}, lambda h: range(h.off // 8, (h.off + h.size - 1) // 8 + 1)
    word = {w: n for n, w in enumerate(sorted({(h.cls, k) for h in L.homes for k in span(h)}))}
    out = [[len(L.units), len(L.values), len(L.sums), len(L.homes), len(L.entries), int(L.b.loop), int(L.free), L.wide, regs, len(word), max(L.b.runs, 1)]]
    for h in L.homes: out.append([h.size, word[h.cls, h.off // 8], len(span(h)), int(h.pinned), len(h.alts)] + sum((address(a[0], nm) for a in h.alts), []))
    vex = lambda u: bool(u.forms) and not any(any(f.proto[1]) for f in u.forms)
    num = lambda x: -1 if x is None else x.id
    for v in L.values:
        low = any(vex(u) for u, _ in v.uses) or v.kind == "op" and vex(v.made) or v.load and not any(v.load.proto[1])
        out.append([v.width, "in op sum mem zero ones".split().index(v.kind), int(v.fp), num(v.home), num(v.load), v.fold, num(v.perm), int(bool(low)), int(v.kind == "mem" and not v.writers), (v.reg or 0) % 32])
    for s in L.sums: out.append([s["value"].id, s["chains"], *(f.id for f in s["forms"]), s["width"], len(s["units"])] + [u.id for u in s["units"]])
    for u in L.units:
        kills = {(v.id, h.id) for v, h in u.kills}
        row = [KINDS.index(u.kind), len(u.pred), *sorted(p.id for p in u.pred), len(kills), *sum(sorted(kills), ()), len(u.forms), *(f.id for f in u.forms), len(u.src)]
        for n, (v, was) in enumerate(zip(u.src, u.was, strict=True)): row += [v.id, 0 if L.b.number or u.kind == "PERM" else (1 if was < 0 else 2 + 4 * (n in u.drop)) + u.park * (n == 0)]
        cls = max((CLASSES.index(forms.scalar_class(x.it.op)) for x in u.items if not (u.home and x.it.op.startswith("mov"))), default=0) if u.kind == "FIXED" else 0
        row += [num(u.dst), num(u.home or None), getattr(u, "writes", 0), u.sum["id"] if u.sum else -1, u.sign, u.joins, int(u.nofold), int(u.required), num(getattr(u, "store", None)), cls]
        readers = [v.id for v in L.values if u in getattr(v, "writers", ())]
        row += [getattr(u, "flags", 0), len(readers), *readers, mask(u.rd), mask(u.wr), u.chain, getattr(u, "size", 0), (u.reg or 0) % 32, u.enc]
        if u.kind == "FIXED": code, fix, target, _ = fixed(u.items, lib); row += [hexa(code), fix, target]
        out.append(row)
    for a, b, reg, home, store, wanted in L.entries: out.append([num(a), num(b), -1 if reg is None else reg, num(home), num(store), int(wanted)])
    return out + [[L.own, len(L.slots)] + [h.id for h in L.slots]]


def marked(P):
    """the text of each item, with labels around the items of the code and room behind it"""
    inside = [x for x in P.items if x.code]
    room = 64 * (len(inside) // 16 + 32)
    return lambda x: x.text if not x.code or x.comment else f"Lz{x.n}a:\n{x.text}\nLz{x.n}b:" + (f"\n.skip {room}, 0xcc\nLz_end:" if x is inside[-1] else "")


def layout(P, path, nm, image, calls):
    inside = [x for x in P.items if x.code]
    names = [x.it.name for x in inside if isinstance(x.it, Label)] + [f"{b.name}{e}" for b in P.blocks for e in "^$"]
    number, before, skip, after = {n: k for k, n in enumerate(names)}, {}, {}, {}
    for k, b in enumerate(P.blocks):
        first, end = b.items[0].n, b.items[-1].n
        skip[first] = (k, end)
        if b.loop:
            at = next(n for n in range(first, 0, -1) if isinstance(P.items[n].it, Label) and P.items[n].it.name == b.label)
            jumps = [x.n for x in inside if isinstance(x.it, Ins) and x.it.op == "jmp" and x.it.ops[0] == b.label]
            n = at
            while not isinstance(P.items[n - 1].it, (Ins, Label)): n -= 1
            places = jumps + [n] * (not asm.ends(getattr(P.items[n - 1].it, "op", "-")))
            for j, n in enumerate(places): before[n] = before.get(n, []) + [[1, number[b.name + "^"], 0, 0]] * (j == 0) + [[5, k, 0, 0]] * (b.entered is not None)
            if b.pad is not None: before[at] = before.get(at, []) + [[7, k, 0, 0]]
            end = next(x.n for x in P.items[end + 1:] if isinstance(x.it, Ins) and is_jump(x.it.op))
        else: before[first] = before.get(first, []) + [[1, number[b.name + "^"], 0, 0]]
        after[end] = [[6, k, 0, 0], [1, number[b.name + "$"], 0, 0]]
    def piece(x, old=False):
        i = x.it
        if x.comment: return []
        if isinstance(i, Line) and (m := re.match(r"\.p2align (\d+)(?:, *(\w+))?$", i.text)): return [[2, int(m[1]), -1 if m[2] in (None, "0x90") else int(m[2], 0), 0]]
        assert not (isinstance(i, Line) and i.text.startswith((".org", ".fill", ".p2align"))), i
        if isinstance(i, Ins) and is_jump(i.op) and i.ops[0] in number and not old:
            c = i.op[1:]
            return [[3, -1 if c.startswith("mp") else CONDITIONS.index(SAME.get(c, c)), number[i.ops[0]], int("disp32" in i.pre)]]
        if old and isinstance(i, Ins) and i.op == "jmp": return [[0, -1, 0, 0, "eb00", -1, 0]]
        code, fix, target, name = fixed([x], (nm, image))
        if name in number: target -= nm[name]
        return ([[1, number[i.name], 0, 0]] if isinstance(i, Label) and not old else []) + [[0, number.get(name, -1), 0, 0, hexa(code), fix, target]] * bool(code)
    rows, until = [], -1
    for x in inside:
        if x.n <= until: continue
        rows += before.get(x.n, [])
        if x.n in skip:
            k, until = skip[x.n]
            old = sum((piece(y, True) for y in P.items[x.n:until + 1]), [])
            rows += [[4, k, len(old), 0]] + old + after.get(until, [])
        else: rows += piece(x) + after.get(x.n, [])
    start = next(nm[f"Lz{x.n}a"] for x in inside if not x.comment)
    out = [[path, nm["Lks_stub"]], forms_fill(), [len(names), start, nm["Lz_end"] - start, len(rows)]] + rows + [[number[P.function], len(calls)]]
    return out + [[size, state.hex(), count] for size, state, count in calls], names


def forms_fill():
    with tempfile.TemporaryDirectory() as t:
        open(t + "/a.s", "w").write("".join(f".skip {256 - n}, 0xcc\n.p2align 8\n" for n in range(1, 129)))
        for command in ("as -o a.o a.s", "objcopy -O binary -j .text a.o a.bin"): subprocess.run(command.split(), cwd=t, check=True)
        b = open(t + "/a.bin", "rb").read()
    return [b[256 * n - n:256 * n].hex() for n in range(1, 129)]


def write(path, core, options, lifted, lib, lay):
    evex = lifted[0][0].evex
    T = tables(evex)
    for L, *_ in lifted:
        for s in L.sums: s["forms"] = sum_forms(s, evex)
    forms.prototypes()
    rows = [cores.numbers(core), options, [c.hex() for c in forms.assemble(NOPS[1:])] + ["eb00"], [len(Form.table)]] + [form_row(f) for f in Form.table.values()]
    rows.append([T[k, w, fp].id if (k, w, fp) in T else -1 for w in (16, 32, 64) for fp in (0, 1) for k in ("copy", "put")] + [T["clear", 0].id, T["clear", 1].id, len(lifted)])
    for L, regs in lifted: rows += block_rows(L, regs, lib)
    open(path, "w").write("\n".join(" ".join(map(str, r)) for r in rows + (lay or [["-"]])) + "\n")


def read(path, lifted, text):
    """for each block: (lines, lines before the loop, lines after it, padding), with the bytes that were timed; and the addresses of labels"""
    table, rows, out = list(Form.table.values()), iter(open(path).read().split("\n")), []
    jumps = max([0] + [int(n) for l in text for n in re.findall(r"_ks(\d+):", l)])
    for L in lifted:
        n, pro, epi, pad = map(int, next(rows).split()[1:])
        parts, code = [[], [], []], []
        for part, count in enumerate((n, pro, epi)):
            for _ in range(count):
                *x, b = next(rows).split()
                form, home, unit, value, var, evex, pre, alt, d, *r = map(int, x)
                if form == -1: parts[part] += [text[k] for k in L.units[unit].lines]; continue
                if form == -2:
                    jumps += d == 11
                    parts[part] += ["  " + NOPS[d]] if d < 11 else [f"  jmp {L.b.stem}_ks{jumps}", f"{L.b.stem}_ks{jumps}:"]; continue
                f = table[form]
                line = f.text(evex, var, r, d, L.homes[home].alts[alt][1] if home >= 0 else None, f.proto[evex][var][3])
                both = evex and f.proto[0][var] and f.mnemonic(0, var) == f.mnemonic(1, var) and max(r + [d]) < 16
                prefix = "{vex} " if evex and not f.evex else "{vex3} " if pre == 1 else "{evex} " if both else "{disp32} " if pre == 2 else ""
                parts[part].append("  " + prefix + line); code.append((prefix.replace("{vex}", "{evex}") + line, b))
        out.append((*parts, pad, code))
    return out, list(map(int, next(rows, "").split()[1:]))
