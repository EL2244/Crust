"""The ways to write one vector operation: forms (which operand goes where), their encodings, and their classes for the models."""
import itertools, os, re, subprocess, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
from asm import FULL, SUB, mem

WIDTH = {"x": 16, "y": 32, "z": 64}
LETTER = {16: "x", 32: "y", 64: "z"}
VREG = re.compile(r"%([xyz])mm(\d+)\s*(.*)$")
TO_EVEX = dict(vpand="vpandq", vpandn="vpandnq", vpor="vporq", vpxor="vpxorq", vmovdqa="vmovdqa64", vmovdqu="vmovdqu64", vextracti128="vextracti64x2",
               vinserti128="vinserti64x2", vextractf128="vextractf64x2", vinsertf128="vinsertf64x2", vbroadcasti128="vbroadcasti64x2", vbroadcastf128="vbroadcastf64x2")
TO_VEX = {e: v for v, e in TO_EVEX.items()} | dict(vmovdqu8="vmovdqu", vmovdqu16="vmovdqu", vpandd="vpand", vpandnd="vpandn", vpord="vpor", vpxord="vpxor", vmovdqa32="vmovdqa", vmovdqu32="vmovdqu",
    vextracti32x4="vextracti128", vinserti32x4="vinserti128", vextractf32x4="vextractf128", vinsertf32x4="vinsertf128", vbroadcasti32x4="vbroadcasti128", vbroadcastf32x4="vbroadcastf128")
MOVE = re.compile(r"vmov(dqa|dqu|dqa32|dqa64|dqu8|dqu16|dqu32|dqu64|apd|upd|aps|ups)$")
COMMUTES = re.compile(r"vp(add|addus|adds)[bwdq]$|vp(and|or|xor)[dq]?$|vpmul(u?dq|l[wdq]|hw|huw)$|v(add|mul|and|or|xor)p[sd]$|vpcmpeq[bwdq]$|vptestn?m[bwdq]$|vp(min|max)[su][bwdq]$|vpmadd52|vpmaddwd$")
FMA = re.compile(r"(vfn?m(?:add|sub))(132|213|231)(p[sd])$")
SPLAT = {"vpbroadcastq": 8, "vbroadcastsd": 8, "vpbroadcastd": 4, "vbroadcastss": 4}
SAME_WIDTH = re.compile(r"vp(add|sub|and|or|xor|mul|madd|min|max|cmp|test|s[lr][la]v|s[lr][la][wdq]$|s[lr]ldq|shuf|sh[lr]d|unpck|erm|ternlog|blend|alignr|sign|abs|rol|ror|multishift|ack|avg|lzcnt|opcnt)"
                        r"|v(add|sub|mul|and|andn|or|xor|max|min|reduce|rndscale|round|blendm?|blendv|shuf|unpck[lh]|cmp\w*)p[sd]$|vfn?m(add|sub)\d+p|valign|vshuf[if]|vmov(sh|sl)dup|vgf2p8|vinsert[if]")
BLEND = {"vmovdqa64": "vpblendmq", "vmovdqu64": "vpblendmq", "vmovdqa32": "vpblendmd", "vmovdqu32": "vpblendmd", "vmovapd": "vblendmpd", "vmovupd": "vblendmpd",
         "vmovaps": "vblendmps", "vmovups": "vblendmps", "vmovdqu8": "vpblendmb", "vmovdqu16": "vpblendmw"}
MASKED_MOVE = {"vpblendmq": ("vmovdqa64", "vmovdqu64", "vpbroadcastq"), "vpblendmd": ("vmovdqa32", "vmovdqu32", "vpbroadcastd"), "vblendmpd": ("vmovapd", "vmovupd", "vbroadcastsd"),
               "vblendmps": ("vmovaps", "vmovups", "vbroadcastss"), "vpblendmb": ("vmovdqu8", "vmovdqu8", None), "vpblendmw": ("vmovdqu16", "vmovdqu16", None)}
number = lambda t: sum(int(x, 0) for x in re.findall(r"[-+]?\w+", t or ""))      # a displacement
floating = lambda op: bool(re.search(r"p[sd]$|s[sd]$|^v(broadcast|insert|extract|shuf|perm2)f|vmovddup|vmovs[hl]dup", op))


def size(op, ops):
    """bytes that the memory operand of an instruction covers, exactly"""
    o = next(o for o in ops if mem(o))
    widths = [WIDTH[m[1]] for x in ops if (m := VREG.match(x))]
    if m := re.search(r"\{1to(\d+)\}", o): return max(widths) // int(m[1])
    if op[0] != "v" or not widths:
        if m := re.match(r"kmov([bwdq])", op): return {"b": 1, "w": 2, "d": 4, "q": 8}[m[1]]
        if m := re.match(r"mov[sz]([bwl])[wlq]$", op): return {"b": 1, "w": 2, "l": 4}[m[1]]
        if widths: return 8 if re.match(r"movq|mov[hl]p|pinsrq|pextrq", op) else 4 if re.match("movd$|pinsrd|pextrd", op) else 16
        if op.startswith("set"): return 1
        regs = [x[1:] for x in ops if x[1:] in FULL and x[1:] != "cl"]
        if regs: return next((b // 8 for b in (64, 32, 16, 8) if SUB[FULL[regs[-1]]][b] == regs[-1]), 1)
        return {"b": 1, "w": 2, "l": 4, "q": 8}[op[-1]]
    for pattern, n in ((r"vpbroadcastq|vbroadcastsd|vmovq$|vmovsd|vmov[hl]p|vp(ins|ext)rq", 8), (r"vpbroadcastd|vbroadcastss|vmovd$|vmovss|vp(ins|ext)rd", 4),
                       (r"vpbroadcastw|vp(ins|ext)rw", 2), (r"vpbroadcastb|vp(ins|ext)rb", 1), (r"v(broadcast|insert|extract)[if](128|64x2|32x4)", 16),
                       (r"v(broadcast|insert|extract)[if](64x4|32x8)", 32)):
        if re.match(pattern, op): return n
    if op == "vmovddup" and widths[-1] == 16: return 8
    if m := re.match(r"vpmov[sz]x([bwd])([wdq])$", op): return widths[-1] * {"b": 1, "w": 2, "d": 4}[m[1]] // {"w": 2, "d": 4, "q": 8}[m[2]]
    assert SAME_WIDTH.match(op) or MOVE.match(op) or op == "vmovddup" or op == "vptest", f"size of the memory operand of {op}"
    return max(widths)


NEEDS = "avx2 fma bmi bmi2 adx movbe lzcnt popcnt prfchw avx512f avx512vl avx512dq avx512bw avx512ifma avx512vbmi avx512_vbmi2 gfni".split()      # what the assembler may use


class Form:
    """op: mnemonic; tokens: operands in AT&T order, text or ('s', j, width) for source j, ('m',) for a memory operand that stays,
    ('d', width, decoration, j) for the result, which overwrites source j unless j is None.  other: mnemonics with a memory and a broadcast operand."""
    table = {}

    def __new__(cls, op, tokens, other=None, evex=True):
        key = (op, tuple(tokens), other, evex)
        if key not in cls.table:
            f = cls.table[key] = super().__new__(cls)
            f.op, f.tokens, f.other, f.evex, f.id, f.proto = op, tuple(tokens), other or (op, op), evex, len(cls.table) - 1, None
            f.rm = ("m",) if ("m",) in tokens else next((t for t in tokens if isinstance(t, tuple) and t[0] == "s"), None)      # the operand that can be memory
            d = tokens[-1] if tokens[-1][0] == "d" and isinstance(tokens[-1], tuple) else None
            f.dst, f.tied, f.all = d, d and d[3], all(t == tokens[-1] for t in tokens if isinstance(t, tuple)) and len(tokens) > 2
            f.masked = "{" in str(tokens[-1][2] if d else tokens[-1])
        return cls.table[key]

    def mnemonic(self, evex, variant):
        op = ([self.op] + list(self.other))[variant]
        if not self.evex and self.op.startswith("vpmadd52"): return op if evex and variant < 2 else None      # AVX-IFMA: timed in its EVEX bytes
        if not op or evex and not self.evex or not evex and (self.masked or variant == 2): return None
        return TO_EVEX.get(op, op) if evex else TO_VEX.get(op, op)

    def text(self, evex, variant, src, dst, memory, count=None):
        """src: register numbers by source; count: N of {1toN}"""
        out = []
        for t in self.tokens:
            if isinstance(t, str): out.append(t)
            elif t == ("m",): out.append(memory)
            elif t is self.rm and variant and t[0] == "s": out.append(memory + (f"{{1to{count}}}" if variant == 2 and count else ""))
            elif t[0] == "s": out.append(f"%{LETTER[t[2]]}mm{src[t[1]]}")
            else: out.append(f"%{LETTER[t[1]]}mm{dst}" + (" " + t[2] if t[2] else ""))
        return self.mnemonic(evex, variant) + " " + ", ".join(out)

    def variants(self):
        return [1] if self.rm == ("m",) else [0, 1, 2] if self.rm and self.foldable() else [0]

    def foldable(self): return foldable(self.op, isinstance(self.tokens[0], str), self.rm[2])


def foldable(op, immediate, width):
    """the operand that can be memory has the same meaning there as in a register"""
    return bool(SAME_WIDTH.match(op) or MOVE.match(op) or re.match("vmovs[hl]dup", op) or op == "vmovddup" and width > 16) and not (re.match(r"vps[lr][la][wdq]$", op) and not immediate)


def assemble(lines):
    """bytes of each line, None for those that the assembler refuses"""
    with tempfile.TemporaryDirectory() as t:
        good = list(range(len(lines)))
        for _ in range(2):
            open(t + "/a.s", "w").write("".join(lines[n] + "\n" for n in good))
            r = subprocess.run(["as", "-march=generic64+" + "+".join(NEEDS), "-o", t + "/a.o", t + "/a.s"], capture_output=True, text=True)
            if not r.returncode: break
            bad = {int(n) - 1 for n in re.findall(r"a\.s:(\d+): Error", r.stderr)}
            good = [n for k, n in enumerate(good) if k not in bad]
        assert not r.returncode, r.stderr
        dump = subprocess.run(["objdump", "-dw", t + "/a.o"], capture_output=True, text=True).stdout
    code = [bytes.fromhex(l.split("\t")[1]) for l in dump.split("\n") if l.count("\t") >= 2]
    assert len(code) == len(good)
    out = [None] * len(lines)
    for n, c in zip(good, code): out[n] = c
    return out


REG, VVVV, RM, IS4 = 1, 2, 3, 4


def prototypes():
    """Gives each form its encodings: proto[evex][variant] = (head up to ModRM with the register fields cleared, immediate, N of the short displacement, count)
    and field[j], dfield: where source j and the result are encoded."""
    todo, lines = [], []
    for f in [f for f in Form.table.values() if f.proto is None]:
        f.proto, f.element = [[None] * 3, [None] * 3], 0
        n = 1 + max([t[1] for t in f.tokens if t[0] == "s" and isinstance(t, tuple)] + [f.tied or 0])
        for evex in (0, 1):
            for v in f.variants():
                op = f.mnemonic(evex, v)
                if not op: continue
                pre = "{evex} " if evex else "{vex3} "
                for count in ([None] if v < 2 or op in SPLAT else [f.rm[2] // 8, f.rm[2] // 4]):
                    todo.append((f, evex, v, count))
                    lines += [pre + f.text(evex, v, [1, 2, 3, 4][:n], 5, "64(%rax)", count), pre + f.text(evex, v, [6, 5, 4, 3][:n], 2, "64(%rax)", count)]
    code = assemble(lines)
    for k, (f, evex, v, count) in enumerate(todo):
        a, b = code[2 * k], code[2 * k + 1]
        if a is None or f.proto[evex][v]: continue
        assert a[0] == (0x62 if evex else 0xc4), lines[2 * k]
        at = 5 if evex else 4
        fields = lambda c: {REG: c[at] >> 3 & 7, VVVV: ~c[2] >> 3 & 15, RM: c[at] & 7 if c[at] >= 0xc0 else -1, IS4: c[-1] >> 4}
        find = lambda x, y: [n for n in (REG, VVVV, RM, IS4) if fields(a)[n] == x and fields(b)[n] == y]
        where = {j: find(1 + j, 6 - j) for j in {t[1] for t in f.tokens if t[0] == "s" and isinstance(t, tuple) and not (v and t is f.rm)}}
        d = find(5, 2) if f.dst else []
        assert all(where.values()) and (d or not f.dst), lines[2 * k]
        head, memory = bytearray(a[:at + 1]), a[at] < 0xc0
        for n in sum(where.values(), d):
            if n == REG: head[at] &= ~0x38
            if n == VVVV: head[2] |= 0x78
            if n == RM: head[at] &= ~7
        if memory:
            assert a[at] & 0xc7 == 0x40, lines[2 * k]
            head[at] &= 0x38
        imm = bytearray(a[at + 1 + memory:])
        if any(IS4 in w for w in where.values()): imm[-1] &= 15
        f.proto[evex][v] = (bytes(head), bytes(imm), 64 // a[at + 1] if memory else 0, count)
        if v == 2: f.element = SPLAT.get(f.mnemonic(1, 2)) or f.rm[2] // count
        if not v or f.rm == ("m",) or not hasattr(f, "field"): f.field, f.dfield = where, d
    for f, *_ in todo:
        assert any(f.proto[0] + f.proto[1]), f"no encoding: {f.op} {f.tokens}"
        if f.rm and f.rm[0] == "s": assert f.field.get(f.rm[1], [RM])[0] == RM or RM in f.field[f.rm[1]] or len(f.variants()) == 1, (f.op, f.tokens)


def ternary(imm, order):
    """the immediate of vpternlog when operand order[0] is overwritten, order[1] is second and order[2] third"""
    out = 0
    for n in range(8):
        bit = {order[0]: n >> 2 & 1, order[1]: n >> 1 & 1, order[2]: n & 1}
        out |= (imm >> (bit[0] << 2 | bit[1] << 1 | bit[2]) & 1) << n
    return out


def forms_of(op, tokens, evex):
    """(forms, the first being the one given) of an operation whose sources are numbered in tokens.
    All forms compute the same value from the same sources."""
    F = lambda o, t, other=None: Form(o, t, other, evex)
    d = tokens[-1] if isinstance(tokens[-1], tuple) and tokens[-1][0] == "d" else None
    src = [t for t in tokens if isinstance(t, tuple) and t[0] == "s"]
    masked = d and d[2]
    if d and op in BLEND and "{%k" in d[2]:
        moves = MASKED_MOVE[BLEND[op]]
        first = F(moves[0], tokens, moves[1:])
        return [first] if d[3] is None else [first, F(BLEND[op], [src[0], ("s", d[3], d[1]), ("d", d[1], d[2], None)])]
    if d and op in MASKED_MOVE and "{z}" not in d[2] and d[2]:
        return [F(op, tokens), F(MASKED_MOVE[op][0], [src[0], ("d", d[1], d[2], src[1][1])], MASKED_MOVE[op][1:])]
    out = [F(op, tokens)]
    if ("m",) in tokens: return out
    swap = lambda t: [src[1] if x is src[0] else src[0] if x is src[1] else x for x in t]
    s = lambda j: ("s", j, d[1])
    if (m := FMA.match(op)) and not masked:
        r, v, t = src[0][1], src[1][1], d[3]
        x, y, z = {"132": (t, r, v), "213": (v, t, r), "231": (v, r, t)}[m[2]]
        out += [F(m[1] + n + m[3], [s(a), s(b), ("d", d[1], "", c)]) for n, a, b, c in
                (("231", x, y, z), ("231", y, x, z), ("213", z, y, x), ("213", z, x, y), ("132", y, z, x), ("132", x, z, y))]
    elif m and m[2] == "231" or COMMUTES.match(op) and len(src) == 2: out.append(F(op, swap(tokens)))
    elif op.startswith("vpternlog") and not masked:
        imm, names = int(tokens[0][1:], 0), (d[3], src[1][1], src[0][1])
        out += [F(op, [f"$" + str(ternary(imm, o)), s(names[o[2]]), s(names[o[1]]), ("d", d[1], "", names[o[0]])]) for o in itertools.permutations(range(3))]
    elif (m := re.match(r"vperm([it])2(\w+)$", op)) and not masked:
        out.append(F("vperm" + "ti"[m[1] == "t"] + "2" + m[2], [src[0], s(d[3]), ("d", d[1], "", src[1][1])]))
    elif op in ("vpblendd", "vblendpd"):
        out.append(F(op, [f"$" + str(int(tokens[0][1:], 0) ^ (1 << d[1] // (4 if op == "vpblendd" else 8)) - 1)] + swap(tokens)[1:]))
    return list(dict.fromkeys(out))


# ---- classes for the models: climb.c has pipes and latencies under these numbers ----
CLASSES = "none alu shift madd fma fmul mulu fadd shrd mshift shufb shufd perm permv align shufi perm2b insert splat reduce tok fromk togpr fromgpr blendv rot ialu imul icarry kalu ishift gf".split()
_CLASS = [(r"vpmadd52|vpdp", "madd"), (r"vfn?m(add|sub)", "fma"), (r"vmulp", "fmul"), (r"vpmul(u?dq|l|h)|vpmaddw", "mulu"), (r"v(add|sub|max|min)p", "fadd"),
          (r"vpsh[lr]d", "shrd"), (r"vpmultishift", "mshift"), (r"vpshufb|vpalignr|vps[lr]ldq|vmovddup|vpack", "shufb"), (r"vpro[lr]", "rot"),
          (r"vpshuf[dlh]|vshufp|vp?unpck|vmovs[hl]dup", "shufd"), (r"vperm[it]2[bw]", "perm2b"), (r"valign", "align"), (r"vshuf[if]|vperm2|vextract", "shufi"),
          (r"vinsert", "insert"), (r"vp?broadcast", "splat"), (r"vpmov[sz]x", "perm"), (r"vreduce|vrndscale|vround", "reduce"), (r"vpcmp\w*|vptestn?m|vcmp|vpmov[bwdq]2m|vptest$", "tok"),
          (r"vpmovm2", "fromk"), (r"vp?blendv", "blendv"), (r"vps[lr][la]", "shift"), (r"vgf2", "gf"), (r"vmov[hl]p|vpinsr", "shufd"), (r"vpextr|vp?movmsk", "togpr")]


def class_of(op, tokens, variant=0):
    text = [t for t in tokens if isinstance(t, str)]
    stores = tokens[-1] == ("m",)
    if variant and (MOVE.match(op) or op in SPLAT or re.match("vmov[qd]$|vmovs[sd]$", op)) and "{" not in str(tokens[-1]) or stores and re.match(r"vmov|vextract|vpextr", op): return "none"
    if any(t[1:] in FULL for t in text): return "togpr" if tokens[-1] in text else "fromgpr"
    if op.startswith("vpermil"): return "shufd" if text and text[0][0] == "$" else "shufb"
    if re.match(r"vperm(q|pd)$", op) and text and text[0][0] == "$": return "perm"
    if re.match(r"vperm([it]2)?(b|w|d|q|ps|pd)$", op) and not re.match("vperm[it]2[bw]", op): return "permv"
    if variant and op in SPLAT: return "alu"
    c = next((c for p, c in _CLASS if re.match(p, op)), "alu")
    return "alu" if c == "tok" and isinstance(tokens[-1], tuple) else c


def scalar_class(op):
    if re.match(r"nop|xchg|prefetch", op): return "none"
    if op[0] == "k": return "kalu"
    return "imul" if re.match(r"i?mul|pdep|pext", op) else "icarry" if re.match("adc|adox|sbb", op) else "ishift" if re.match("sh[lr]|sar|ro[lr]|bzhi|cmov", op) else "ialu"
