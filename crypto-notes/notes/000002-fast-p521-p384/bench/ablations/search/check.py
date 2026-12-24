"""Checks of what climb.c found: the same values as the old text, the bytes that were timed, the same places and results after assembling."""
import collections, ctypes, itertools, os, signal, random, re
import forms
import flow, program
from asm import Ins, Label, is_zeroing, mem, parse_line, regs_in, roles
from flow import require
from forms import COMMUTES, FMA, MASKED_MOVE, MOVE, SPLAT, TO_VEX, VREG, WIDTH
number = forms.number


class Run:
    """Values are numbers, one for each 64-bit lane; equal numbers mean equal values.  Sums are kept as multisets, whatever their order."""
    def __init__(self, terms, place, start):
        self.terms, self.place, self.start, self.state = terms, place, start, {}

    def term(self, *key): return self.terms.setdefault(key, len(self.terms))
    def get(self, x): return self.state[x] if x in self.state else self.start(x)
    def vector(self, r, w): return [self.get((r, k)) for k in range(w // 8)]

    def total(self, kind, *parts):
        s = {}
        for sign, t in parts:
            for atom, c in self.terms["parts"].get((kind, t), [(t, 1)] * (t != self.zero or kind == "and")): s[atom] = s.get(atom, 0) + sign * c
        s = tuple(sorted((a, c if kind in "qd" else c % 2 if kind == "xor" else 1) for a, c in s.items() if (c % 2 if kind == "xor" else c)))
        if len(s) == 1 and s[0][1] == 1: return s[0][0]
        t = self.term("sum", kind, s) if s else self.zero
        self.terms["parts"][kind, t] = s
        return t
    zero = property(lambda self: self.term("zero"))

    def words(self, o, size):
        m = mem(o)
        c, at = self.place(m, [r and r != "rip" and self.get(r) for r in m[1:3]])
        return [(c, k) for k in range(at // 8, (at + size - 1) // 8 + 1)], at % 8

    def load(self, o, size):
        w, shift = self.words(o, size)
        v = [self.get(x) for x in w]
        return v if not shift and size % 8 == 0 else [self.term("bytes", shift, size, k, *v) for k in range((size + 7) // 8)]

    def store(self, o, size, v, sure=True):
        w, shift = self.words(o, size)
        for k, x in enumerate(w): self.state[x] = v[k] if sure and not shift and size % 8 == 0 else self.term("mixed", shift, size, k, self.get(x), *v)

    def step(self, i):
        if flow.is_nop(i) or i.op.startswith("prefetch") or i.op == "jmp": return
        ops, op = i.ops, TO_VEX.get(i.op, i.op)
        if not (i.op[0] == "v" and any(map(VREG.match, ops))):
            (rd, wr), (fr, fw), a = flow.registers(i), flow.flags(i), program.access(i)
            m = a and next(o for o in ops if mem(o))
            v = self.term(str(i), *[self.get(r) for r in sorted(rd) + list(fr)], *(self.load(m, a[1]) if a and a[2] & 1 else ()))
            for r in list(wr) + list(fw): self.state[r] = self.term(v, r)
            if a and a[2] & 6: self.store(m, a[1], [self.term(v, k) for k in range(8)], a[2] & 2)
            return
        role = roles(i.op, len(ops), "{%k" in ops[-1] and "{z}" not in ops[-1])
        d, k = VREG.match(ops[-1]) if "w" in role[-1] else None, re.search(r"\{%(k\d)\}", ops[-1])
        widest, src, other = max(WIDTH[x[1]] for x in map(VREG.match, ops) if x), [], []
        for o, r in zip(ops, role):
            if mem(o) and "r" in r:
                n = forms.size(i.op, ops); v = self.load(o, n)
                if "{1to" in o or i.op in SPLAT or i.op == "vmovddup" and n == 8: v = (v if n == 8 else [self.term("twice", *v)]) * (widest // 8)
                src.append(v)
            elif (x := VREG.match(o)) and "r" in r: src.append(self.vector("v" + x[2], WIDTH[x[1]]))
            elif not mem(o) and not x: other.append(o if o[0] == "$" else (o, "r" in r and self.get(regs_in(o)[0])))
        fr, fw = flow.flags(i)
        n, imm = (WIDTH[d[1]] if d else widest) // 8, number(other[0][1:]) if other and other[0][0] == "$" else None
        old = (src[-1] if re.match(r"vf|vpmadd|vpternlog|vperm[it]2|vpsh[lr]dv", op) else src.pop()) if k and d and "{z}" not in ops[-1] else None
        each = lambda f: [f(*x) for x in zip(*src)]
        loads = any(mem(o) and "r" in r for o, r in zip(ops, role))
        size = "8" if re.search(r"64|q$|pd|sd", i.op) else "4" if re.search(r"32|d$|ps|ss", i.op) else i.op[-2:] if MOVE.match(i.op) else {"b": "u8", "w": "16"}.get(i.op[-1])
        if is_zeroing(i) and not k: v = [self.zero] * n
        elif not k and (op.startswith("vpcmpeq") and ops[0] == ops[1] and d or op.startswith("vpternlog") and imm == 255): v = [self.term("ones")] * n
        elif MOVE.match(i.op) or (i.op in SPLAT or i.op == "vmovddup" and n == 2) and loads: v = src[0]
        elif i.op in MASKED_MOVE and k and "{z}" not in ops[-1]: v, old = src[0], src[1]
        elif op in ("vpermq", "vpermpd") and imm is not None: v = [src[0][j & 4 | imm >> 2 * (j & 3) & 3] for j in range(n)]
        elif op == "vpshufd" and imm in (0x44, 0xee, 0x4e): v = [src[0][j & 6 | imm >> 4 * (j & 1) + 1 & 1] for j in range(n)]
        elif op in ("vshufi64x2", "vshuff64x2") and n == 8: v = [src[j < 4][2 * (imm >> (j & 6) & 3) + (j & 1)] for j in range(n)]
        elif re.match("vbroadcast[if](128|64x4)", op): v = src[0] * (n // len(src[0]))
        elif op in ("vpermq", "vpermpd") and all(x in self.terms["lanes"] for x in src[1]): v = [src[0][self.terms["lanes"][x]] for x in src[1]]
        elif m := re.fullmatch(r"vp(add|sub)([qd])|vp(or|xor|and)[dq]?", op): v = each(lambda a, b: self.total(m[2] or m[3], (-1 if m[1] == "sub" else 1, a), (1, b)))
        elif op.startswith("vpmadd52") and not k: v = each(lambda a, b, c: self.total("q", (1, c), (1, self.term(op, *sorted((a, b))))))
        elif (m := FMA.match(op)) and not k: v = each(lambda r, s, t: (lambda x, y, z: self.term(m[1], m[3], *sorted((x, y)), z))(*{"132": (t, r, s), "213": (s, t, r), "231": (s, r, t)}[m[2]]))
        elif op.startswith("vpternlog") and not k: v = each(lambda c, b, a: self.term("logic", min((forms.ternary(imm, o), *[(a, b, c)[x] for x in o]) for o in itertools.permutations(range(3)))))
        elif op in ("vpblendd", "vblendpd"):
            two = op == "vpblendd"
            v = [(lambda lo, hi: lo if lo == hi else self.term("halves", lo, hi))(src[1 - (imm >> (j << two) & 1)][j], src[1 - (imm >> (j << two) + two & 1)][j]) for j in range(n)]
        else:
            if m := re.match(r"vperm([it])2(\w+)$", op): op, src = ("vperm2" + m[2], src if m[1] == "i" else [src[0], src[2], src[1]]) if not k else (op, src)
            elif COMMUTES.match(op) or FMA.match(op) and "231" in op: src = sorted(src[:2]) + src[2:]
            whole = self.term(op, widest, tuple(other), *map(tuple, src), *map(self.get, fr))
            v = [self.term(whole, j) for j in range(8)]
        if k and d: v = [self.term("masked", self.get(k[1]), size, j, x, y) for j, (x, y) in enumerate(zip(v, old or [self.zero] * n))]
        if d:
            for j in range(8): self.state["v" + d[2], j] = v[j] if j < n else self.zero
        elif mem(ops[-1]) and "w" in role[-1]: self.store(ops[-1], forms.size(i.op, ops), v + [k and (self.get(k[1]), size)], not k)
        for r in [r for r in flow.registers(i)[1] if r[0] != "v"] + list(fw): self.state[r] = self.term(v[0], r)


def same(L, body, before, after):
    """Raises Refused unless before, body (any number of times, if a loop) and after leave what is still wanted as the old text does."""
    b, code = L.b, lambda lines: [i for i in map(parse_line, lines) if isinstance(i, Ins)]
    for lines in (body, before, after):                              # nothing but instructions that may move and jumps to the next line
        for l, n in zip(lines, lines[1:] + [""]):
            i = parse_line(l)
            require(n.strip() == i.ops[0] + ":" if isinstance(i, Ins) and i.op == "jmp" else program.movable(i) or flow.is_nop(i) if isinstance(i, Ins) else not l.strip().startswith("."), f"{b.name}: not allowed here: {l}")
    old, (body, before, after) = [i for _, i in b.code], map(code, (body, before, after))
    require(not b.number or all(map(flow.is_nop, before + after)), f"{b.name}: code around a loop on virtual registers")      # there one pass is compared
    places = iter(b.place[len(b.probes):])
    seen = [(i, *next(places)) for i in old if program.access(i)]
    meet = lambda c, d, delta: any(x.cls == c and y.cls == d and x.off + delta < y.off + y.size and y.off < x.off + delta + x.size for x in L.homes for y in L.homes)
    for pattern in [None] + [p for p in b.overlaps if meet(*p)]:
        terms, known = {"parts": {}, "lanes": {}}, {}
        shift = {c: (al[0] - off) % min(8, al[1]) for c, off, al, _ in b.place}
        move = lambda c, at: (pattern[0], at - pattern[2] + shift[pattern[0]]) if pattern and c == pattern[1] else (c, at + shift[c])
        def split(m, regs):
            s = re.fullmatch(r"([A-Za-z_{.$][\w.$}]*)?([-+\w]*)", m[0])
            return (s[1], *regs, m[3]), number(s[2])
        def place(m, regs):
            key, d = split(m, regs)
            if key[0] == "{lanes}": return "lanes", d
            if key not in known and learn: c, off = learn.pop(0)[1:3]; known[key] = (c, off - d)
            elif learn: learn.pop(0)
            require(key in known, f"an address that the old text does not have: {m}")
            return move(known[key][0], known[key][1] + d)
        atom = lambda *key: terms.setdefault(key, len(terms))
        for k in range(8): terms["lanes"][atom("in", ("lanes", k))] = k
        for p, x in zip(b.probes, b.place): known[None, atom("in", p[0]), None, 1] = (x[0], x[1] - p[1])
        A = Run(terms, place, lambda x: atom("in", x))
        for i in old + b.tail[:1]:
            learn = [s for s in seen if s[0] is i] * 2; A.step(i)
        learn = []
        wanted = lambda mask: {w for i, c, off, _, f in seen if f & mask for a in [move(c, off)] for w in [(a[0], k) for k in range(a[1] // 8, (a[1] + program.access(i)[1] - 1) // 8 + 1)]}
        registers = lambda names: [x for r in names for x in ([(r, k) for k in range(L.wide // 8 if b.narrow else 8)] if r[0] == "v" else [r])]
        free = {(a[0], k) for h in L.slots for a in [move(h.cls, h.off)] for k in range(a[1] // 8, (a[1] + h.size) // 8)}
        back = {f"v{n}": r for r, n in b.number.items() if r in b.live_in}      # virtual registers of the old text
        new = lambda x: (f"v{b.number[x[0]]}", x[1]) if x[0] in b.number else x
        P = Run(terms, place, lambda x: A.start((back[x[0]], x[1]) if x[0] in back else x))
        for i in before: P.step(i)
        source = {A.start(x): x for x in set(P.state) | set(A.state) | set(registers(b.live_in))} | {t: key[1] for key, t in list(terms.items()) if key[0] == "in"}
        stale, key = set(), {t: x for x, t in terms.items() if isinstance(t, int)}
        moving = {move(c, 0)[0] for i, c, *_ in seen if set(program.access(i)[0][1:3]) & L.written}      # words behind a pointer that the loop changes
        fixed = lambda t: key[t][0] in ("zero", "ones") or key[t][0] == "twice" and fixed(key[t][1]) or key[t][0] == "bytes" and all(map(fixed, key[t][4:])) or key[t][0] == "in" and A.get(key[t][1]) == t and key[t][1][0] not in moving
        while True:                                                  # what holds at the start of every pass: a place has the value of a place of the old text, or is stale
            B = Run(terms, place, lambda x: atom("stale", x) if x in stale else P.get(x))
            for i in body + b.tail[:1]: B.step(i)
            again = lambda x: (lambda t: (A.get(source[t]) if source[t] == x or source[t][0] not in moving else None) if t in source else t if t in key and fixed(t) else None)(P.get(x))
            more = {x for x in set(A.state) | set(B.state) | set(P.state) if x not in stale and B.get(x) != again(x)} if b.loop and not b.number else set()
            if not more: break
            stale |= more
        for x in wanted(4): require(B.get(x) == A.get(x), f"{b.name}: the word {x} differs after a pass")
        for i in after: B.step(i)
        for x in list(wanted(6 if b.loop and not b.number else 7)) + registers(b.exit if b.loop and not b.number else b.live_out): require(B.get(new(x)) == A.get(x), f"{b.name}: {x} differs at the end")
        written = {x for R in (P, B) for x in R.state if isinstance(x[0], int) or x[0] == "lanes"}
        require(written <= free | set(A.state), f"{b.name}: writes outside the scratch words")


def read_back(old, new, blocks, found):
    """The lines of each block (body, before, after) as they stand in the new file; all other lines must be those of the old file."""
    old, new, sites, gone = old.split("\n"), new.split("\n"), {}, set()
    for k, b in enumerate(blocks):
        numbers = [n for u in b.units for n in u[0]]
        gone.update(numbers); sites.setdefault(numbers[0], []).append((3, k, 0))
        for n in b.entered or (): sites.setdefault(n, []).append((1, k, 1))
        if b.loop: sites.setdefault(b.left, []).append((0, k, 2))
        if b.pad: sites.setdefault(b.pad, []).append((2, k, 3))
    out, at, n, lanes = [[None] * 4 for _ in blocks], 0, 0, blocks[0].stem + "_lanes"
    while n < len(old):
        end = next((m for m in range(n + 1, len(old)) if m in sites), len(old))
        kept = [old[m] for m in range(n, end) if m not in gone]
        while end == len(old) and kept and not kept[-1]: kept.pop()
        size = lambda k, part: len(found[k][part]) if part < 3 else -(-found[k][3] // 10)
        for _, k, part in sorted(sites.get(n, [])):
            lines, at = [l.replace(lanes, "{lanes}") for l in new[at:at + size(k, part)]], at + size(k, part)
            require(out[k][part] in (None, lines) and (part < 3 or all(flow.is_nop(parse_line(l)) for l in lines)), f"{blocks[k].name}: the file has other lines than were found")
            out[k][part] = lines
        require(new[at:at + len(kept)] == kept, f"line {n + 1} of the old file and those after it are not in the new one")
        at, n = at + len(kept), end
    require([l.split() for l in new[at:] if l and l != "#@ data"] in ([], [[".p2align", "6"], [lanes + ":"], [".quad", "0,", "1,", "2,", "3"], [".quad", "4,", "5,", "6,", "7"]]), "more lines at the end of the new file")
    return [[x or [] for x in parts[:3]] for parts in out]


def control(L, body, before, after, count):
    """Seeds faults into the new text, one at a time: how many of each kind, and those that passed."""
    passed, planted, vector = [], collections.Counter(), [n for n, l in enumerate(body) if "mm" in l and l[0] != "#"]
    parts = [re.sub(r"\{\w+\} +", "", l.strip(), count=1).split(None, 1) if n in vector else ["", ""] for n, l in enumerate(body)]
    ends = [(op, *x.rpartition(", ")[::2]) for op, x in parts]
    def again(n):                                                    # a load of what the register holds: it was stored there, and neither has been written since
        op, place, reg = ends[n]
        k = next((k for k in range(n - 1, -1, -1) if ends[k][2].split(" ")[0][2:] == reg[2:] or ends[k][2] == place or not ends[k][0] and "lea" in body[k] and place.split("(")[-1][:4] in body[k]), None)
        return op.startswith("vmovdq") and "(" in place and k is not None and ends[k][0].startswith("vmovdq") and ends[k][1:] == (reg, place)
    vector = [n for n in vector if not again(n)]
    masked = [n for n in vector if "{%k" in body[n].split(",")[-1]] or vector
    for _ in range(count):
        kind = random.choice("dropped register operand early zeroing mask jump byte upper lanes lifted".split())
        n, text, pro = random.choice(masked if kind in ("zeroing", "mask") else vector), list(body), before
        regs = re.findall(r"mm(\d+)", text[n])
        if kind == "dropped": del text[n]
        elif kind == "register": r = random.choice(regs); text[n] = re.sub(rf"mm{r}\b", f"mm{int(r) ^ 1}", text[n], count=1)
        elif kind == "operand": text[n] = re.sub(r"(-?\d+)\(%r(?!ip)", lambda m: f"{int(m[1]) + 8}(%r", text[n]).replace("52lu", "52hu").replace("vpsub", "vpadd")
        elif kind == "early" and "mm" in text[n].split(",")[-1] and (m := next((k for k in vector if k > n and re.search(rf"mm{regs[-1]},", text[k])), None)): text.insert(n, text.pop(m))      # a use goes before its definition
        elif kind == "zeroing" and "{%k" in text[n]: text[n] = text[n].replace("{z}", "") if "{z}" in text[n] else text[n] + "{z}"
        elif kind == "mask": text[n] = re.sub(r"\{%k(\d)", lambda m: "{%k" + str(int(m[1]) % 7 + 1), text[n])
        elif kind == "jump": text[n:n + 1] = ["  jmp Lseeded", text[n], "Lseeded:"]
        elif kind == "byte": text.insert(n, "  .byte 0x90")
        elif kind == "upper": text.insert(n, "  vzeroupper")
        elif kind == "lanes": text.insert(n, f"  vmovq %xmm{int(regs[-1]) % 16}, {{lanes}}+8(%rip)")
        elif kind == "lifted" and L.b.loop and L.b.entered: pro = before + [text.pop(n)]                      # an operation is done once, before the loop
        if text == body: continue
        planted[kind] += 1
        try: same(L, text, pro, after); passed.append(kind + ":" + body[n])
        except flow.Refused: pass
    return dict(planted), passed


def bytes_(found):
    for *_, code in found:
        made = forms.assemble([re.sub(r"[\w.{}$]+([-+]\w+)?\(%rip", "0(%rip", l) for l, _ in code])
        for (l, b), c in zip(code, made): require(c and len(c) == len(b) // 2 and ("%rip" in l or c.hex() == b), f"other bytes than were timed: {l}")


def places(P, text, t, labels, calls):
    """The new text, assembled, has its labels where they were timed, and gives the results of the old one."""
    nm = program.Program(P.path, text).link(t, "new.so", lambda x: x.text)
    if len(labels) > 1:
        names = [x.it.name for x in P.items if x.code and isinstance(x.it, Label) and x.it.name in nm]
        inside = {P.text.split("\n")[u[0][1]].strip(" :") for b in P.blocks for u in b.units if len(u[0]) > 1}
        for n in names: require(nm[n] - nm[names[0]] == labels[n] - labels[names[0]] or n in inside, f"{n} is not where it was timed")
    if not labels:                                                   # this processor may lack the instructions
        if child := os.fork(): status = os.waitpid(child, 0)[1]; require(status in (0, signal.SIGILL, signal.SIGILL | 128), "the new text gives other results"); return print("the new text was " + "not " * bool(status) + "run on this processor")
        try: places(P, text, t, {"": 0}, calls)
        except flow.Refused as e: print(e, flush=True); os._exit(1)
        os._exit(0)
    old, new = ctypes.CDLL(t + "/lib.so"), ctypes.CDLL(t + "/new.so")
    stack, room = ctypes.create_string_buffer(1 << 20), ctypes.create_string_buffer(1 << 15)
    for size, state, count in calls:
        out, at = [], ctypes.addressof(room) + 63 & ~63
        for lib in (old, new):
            ctypes.memset(at, 0, 1 << 14); ctypes.memmove(at, state, len(state))
            lib.ks_call(getattr(lib, P.function), *map(ctypes.c_uint64, (at, count, ctypes.addressof(stack) + (1 << 20) - 4096 & ~63)))
            out.append(ctypes.string_at(at, size))
        require(out[0] == out[1], "the new text gives another result")
