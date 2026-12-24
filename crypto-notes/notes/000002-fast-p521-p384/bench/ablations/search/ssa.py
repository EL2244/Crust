"""A block as values and units: single assignment over vector registers, sums as sets of terms, memory as homes of values."""
import collections, re
import forms, flow, program
from asm import is_zeroing, mem, mem_text, regs_in, roles
from forms import MOVE, SPLAT, VREG, WIDTH, Form, forms_of

ADDS = {"vpaddq": "q", "vpsubq": "q", "vpmadd52luq": "q", "vpmadd52huq": "q", "vpaddd": "d", "vpsubd": "d",
        **{f"vp{o}{s}": o for o in ("or", "xor", "and") for s in ("", "d", "q")}}
LOADS = re.compile(r"vp?broadcast|vmov[qd]$|vmovs[sd]$|vmovddup$|vpmov[sz]x")
NEXT, EXIT, LATER = 1, 2, 4
CHAINS = 8


class Value:
    """kind: in (a register at the start), op, sum, mem (read from its home), zero, ones"""
    def __init__(self, L, width, kind, fp=False):
        self.id, self.width, self.kind, self.fp = len(L.values), width, kind, fp
        self.home = self.load = self.reg = self.made = self.perm = None
        self.fold, self.after, self.uses = 1, [], []      # fold: 1 as a whole operand, 8 or 4 as a broadcast, 0 not
        L.values.append(self)


class Home:
    """bytes of memory: class and offset as observed, and the ways to address them"""
    def __init__(self, L, cls, off, size, alts, pinned):
        self.id, self.cls, self.off, self.size, self.alts, self.pinned = len(L.homes), cls, off, size, alts, pinned
        L.homes.append(self)
    same = lambda a, b: (a.cls, a.off, a.size) == (b.cls, b.off, b.size)
    holds = lambda a, b: a.cls == b.cls and a.off <= b.off and b.off + b.size <= a.off + a.size


class Unit:
    """kind: OP, STORE, FIXED; MADD, VAL (terms of a sum, in a chain, with a sign), JOIN (of a chain into another), PERM (a broadcast made from a register), NOP"""
    def __init__(self, L, kind, pos, **k):
        self.kind, self.pos, self.src, self.forms, self.dst, self.pred, self.kills, self.home = kind, pos, [], [], None, set(), [], None
        self.required, self.nofold, self.sum, self.sign, self.chain, self.joins, self.rd, self.wr, self.was, self.reg, self.enc = True, False, None, 1, 0, 0, set(), set(), [], None, 0
        self.drop, self.park = set(), 0
        self.__dict__.update(k)
        L.units.append(self)


class Lifted:
    def __init__(self, b, evex, lanes=True, free=True, sums=True):
        self.b, self.evex, self.values, self.units, self.sums, self.homes, self.known, self.events, self.entries = b, evex, [], [], [], [], {}, [], []
        self.wide = max(WIDTH[w] for _, i in b.code for w in re.findall(r"%([xyz])mm", str(i)))
        self.free = free and b.loop and b.entered is not None
        self.addresses(); self.lift(); self.carried(lanes); self.flatten(sums); self.finish()

    # ---- addresses
    def addresses(self):
        b, place = self.b, iter(self.b.place[len(self.b.probes):])
        self.where, self.bases, self.align = {}, collections.defaultdict(dict), {}
        self.early, touched, self.written = set(), set(), set()      # early: scalar instructions that can stand before all others
        for i in [i for _, i in b.code] + b.tail:
            rd, wr = (flow.registers(i)[s] | set((flow.flags(i) or ("", ""))[s]) for s in (0, 1))
            if not b.loop and i.op[0] != "v" and i.op[:8] != "prefetch" and not program.access(i) and not rd & self.written and not wr & touched and i not in b.tail: self.early.add(id(i))
            else: touched |= rd | wr; self.written |= wr
        number = forms.number
        symbol = lambda t: re.fullmatch(r"([A-Za-z_.$][\w.$]*)([-+]\w+)?", t).groups()
        for p, (cls, off, align, _) in zip(b.probes, b.place):
            self.align[cls] = ((align[0] - off) % align[1], align[1])
            if p[0] not in self.written and p[0] != "rsp": self.bases[cls].setdefault(p[0], (off - p[1], off - p[1], "", ""))
        for _, i in b.code:
            if not (a := program.access(i)): continue
            cls, off, align, flags = next(place)
            m = a[0]
            self.where[id(i)] = (cls, off, a[1], flags, m, m)
            self.align[cls] = ((align[0] - off) % align[1], align[1])
            if m[1] == "rip": self.bases[cls].setdefault((symbol(m[0])[0], "rip"), (off - number(symbol(m[0])[1]),) * 2 + (symbol(m[0])[0],) * 2)
            elif m[1] and not m[2] and m[1] not in self.written: self.bases[cls].setdefault(m[1], (off - number(m[0]),) * 2 + ("", ""))

    def home(self, cls, off, size, first=None, pinned=None):
        key = ("home", cls, off, size, pinned)
        if key not in self.known:
            text = lambda r, at, s: f"{s}{off - at:+d}(%rip)".replace("+0(", "(") if s else mem_text(off - at, r)
            near = [r for r, x in self.bases[cls].items() if r == first or r[1] != "rip" and -128 * 64 <= off - x[0] < 128 * 64]
            alts = [(text(r, x[0], x[2]), text(r, x[1], x[3])) for r in sorted(near, key=lambda r: (r != first, abs(off - self.bases[cls][r][0]))) for x in [self.bases[cls][r]]]
            self.known[key] = Home(self, cls, off, size, [pinned] if pinned else alts[:6], bool(pinned))
        return self.known[key]

    def home_of(self, i):
        cls, off, size, flags, m, k = self.where[id(i)]
        first = (re.match(r"[\w.$]+", k[0])[0], "rip") if m[1] == "rip" else m[1]
        return self.home(cls, off, size, first, None if first in self.bases[cls] and not m[2] else (mem_text(*m[:4]), mem_text(*k[:4])))

    def overlap(self, a, b):
        if a.cls == b.cls: return a.off < b.off + b.size and b.off < a.off + a.size
        return any((c, d) == (x.cls, y.cls) and x.off + delta < y.off + y.size and y.off < x.off + delta + x.size for c, d, delta in self.b.overlaps for x, y in ((a, b), (b, a)))

    # ---- values
    def lift(self):
        b, items = self.b, {id(i): [x] for (_, i), x in zip(self.b.code, self.b.items)}
        self.reg, self.stay, self.last, readers = {}, {}, {}, collections.defaultdict(list)
        for r in sorted(b.live_in | b.live_out):
            if r[0] == "v": self.reg[r] = v = Value(self, self.wide if b.narrow else 64, "in"); v.reg = b.number.get(r, int(r[1:]))
        self.ins = dict(self.reg)
        self.open_masks = {m[1] for _, i in b.code if any(map(mem, i.ops)) and (m := re.search(r"\{%(k\d)", str(i))) and m[1] not in self.written}
        for lines, i in b.units:
            if flow.is_nop(i): continue
            vector = i.op[0] == "v" and any(map(VREG.match, i.ops))
            u = self.vector(i, lines[0]) if vector else Unit(self, "FIXED", lines[0], items=items[id(i)], text=i, lines=lines)
            if u is None: continue
            parts = [i] if vector else [x.it for x in items[id(i)]]
            rd, wr = (set().union(*(flow.registers(x)[s] | set(flow.flags(x)[s]) for x in parts)) for s in (0, 1))
            if vector and not u.home: rd = {r for o in i.ops if not mem(o) for r in regs_in(o)} & rd | set(flow.flags(i)[0])
            u.rd, u.wr = ({r for r in s if r[0] != "v"} for s in (rd, wr))
            for r in u.rd | u.wr:
                if r in self.last: u.pred.add(self.last[r])
            for r in u.wr:
                u.pred.update(readers.pop(r, [])); self.last[r] = u
                u.kills += [(v, v.home) for v in self.values if v.home and v.home.pinned and r in regs_in(v.home.alts[0][0])]
                u.kills += [(s.src[0], s.home) for s in self.units if s.kind == "STORE" and s.home.pinned and r in regs_in(s.home.alts[0][0])]
            for r in u.rd - u.wr: readers[r].append(u)
            if (not vector or u.home) and (a := program.access(i)):
                u.home, u.writes = self.home_of(i), a[2] & 6
                u.pred.update(w for w in self.events if (w.writes or u.writes) and self.overlap(w.home, u.home))
                if u.writes:
                    u.kills += [(v, v.home) for v in self.values if v.home and self.overlap(v.home, u.home)]
                    u.kills += [(s.src[0], s.home) for s in self.events if s.kind == "STORE" and self.overlap(s.home, u.home)]
                self.events.append(u)
            u.pred.discard(u)
        for n in range(8 + len(b.code) // 16): Unit(self, "NOP", b.code[n * 37 % len(b.code)][0][0], size=0)
        for n, s in enumerate(self.events):                         # a store counts at the end if no later one covers it
            if s.kind == "STORE":
                left = set(range(s.home.off, s.home.off + s.home.size))
                for t in self.events[n + 1:]:
                    if t.writes == 2 and t.home.cls == s.home.cls: left -= set(range(t.home.off, t.home.off + t.home.size))
                s.flags *= bool(left)

    def vector(self, i, pos):
        """an OP or STORE unit, or None where the instruction only gives a value another name"""
        op, ops, fp = i.op, i.ops, forms.floating(i.op)
        role = roles(op, len(ops), "{%k" in ops[-1] and "{z}" not in ops[-1])
        dst = VREG.match(ops[-1]) if "w" in role[-1] else None
        mask, w, m = dst and dst[3], dst and WIDTH[dst[1]], next((o for o in ops if mem(o)), None)
        def name(v):
            self.reg["v" + dst[2]] = v
            self.stay["v" + dst[2]] = self.stay.get("v" + VREG.match(ops[0])[2], 0) if MOVE.match(op) and not m and not mask else pos      # since when the value is in registers
            if v.reg is None: v.reg = int(dst[2])
        if dst and not mask:
            if is_zeroing(i): return name(Value(self, 16, "zero", fp))
            if re.match("vpcmpeq", op) and ops[0] == ops[1] or op.startswith("vpternlog") and ops[0] in ("$255", "$0xff") and not m:
                v = Value(self, w, "ones"); v.load = Form(op, ops[:op[2] == "t"] + [("d", w, "", None)] * 3, evex=self.evex); return name(v)
            if m and len(ops) == 2 and (MOVE.match(op) or LOADS.match(op) and (op != "vmovddup" or w == 16)):
                v = self.loaded(i, w, SPLAT.get(op, 8 if op == "vmovddup" else 1 if MOVE.match(op) else 0), op)
                if v.width <= w: return name(v)
            if MOVE.match(op) and not m and self.reg["v" + VREG.match(ops[0])[2]].width <= w: return name(self.reg["v" + VREG.match(ops[0])[2]])
        src, tokens, was, fixed, widest = [], [], [], False, max(WIDTH[x[1]] for x in map(VREG.match, ops) if x)
        for o, r in zip(ops, role):
            if mem(o):
                size = forms.size(op, ops)
                if r == "r" and mask and op in SPLAT:
                    v, op = self.loaded(i, w, SPLAT[op]), {(8, 0): "vmovdqa64", (4, 0): "vmovdqa32", (8, 1): "vmovapd", (4, 1): "vmovaps"}[SPLAT[op], fp]
                elif r == "r" and forms.foldable(op, ops[0][0] == "$", widest):
                    v = self.loaded(i, widest, size) if "{1to" in o else self.loaded(i, size, 1)
                else: tokens.append(("m",)); fixed = True; continue
                tokens.append(("s", len(src), widest if v.fold > 1 else size)); src.append(v); was.append(-1)
            elif (x := VREG.match(o)) and not (dst and o is ops[-1]):
                tokens.append(("s", len(src), WIDTH[x[1]])); src.append(self.reg["v" + x[2]]); was.append(self.stay.get("v" + x[2], 0))
            elif x:
                tokens.append(("d", w, mask, len(src) if "r" in r else None))
                if "r" in r: src.append(self.reg["v" + x[2]]); was.append(self.stay.get("v" + x[2], 0))
            else: tokens.append(o)
        k = re.search(r"\{%(k\d)", str(i))
        u = Unit(self, "OP", pos, src=src, was=was, forms=forms_of(op, tokens, self.evex), home=fixed, nofold=bool(k and not m and k[1] not in self.open_masks), reg=dst and int(dst[2]), enc={"{evex}": 1, "{vex3}": 2, "{disp32}": 3}.get(i.pre, 0))
        if fixed and MOVE.match(op) and ops[-1] == m and not k: u.kind, u.flags, u.required = "STORE", self.where[id(i)][3], False
        if dst: u.dst = Value(self, w, "op", fp); u.dst.made, u.dst.born = u, pos; name(u.dst)
        self.used(u)
        return u

    def used(self, u):
        for n, v in enumerate(u.src): v.uses.append((u, n))

    def loaded(self, i, width, fold, op=None):
        """the value that the memory operand of i reads: one that the block has stored, or memory as a value"""
        h, writers, left = self.home_of(i), [], None
        for s in reversed(self.events):
            if not (s.writes and self.overlap(s.home, h)): continue
            if left is None: left = set(range(h.off, h.off + h.size))
            mine = set(range(s.home.off, s.home.off + s.home.size))
            if s.home.cls != h.cls or left & mine: writers.append(s)
            if s.home.cls == h.cls and s.writes == 2: left -= mine
        if fold == 1 and len(writers) == 1 and writers[0].kind == "STORE" and writers[0].home.same(h) and writers[0].src[0].width <= h.size: return writers[0].src[0]
        return self.memory(h, width, fold, op if op and not (fold == 1 and op[5:7] in ("qu", "pd", "ps")) else None, forms.floating(i.op), writers)

    def memory(self, h, width, fold, op, fp, writers):
        key = (h.id, width, fold, op if not fold else None, *map(id, writers))
        if key not in self.known:
            v = self.known[key] = Value(self, width, "mem", fp)
            op = op or {1: ("vmovdqu", "vmovupd"), 8: ("vpbroadcastq", "vbroadcastsd" if width > 16 else "vmovddup"), 4: ("vpbroadcastd", "vbroadcastss")}[fold][fp]
            v.home, v.fold, v.writers, v.load = h, fold, writers, Form(op, [("m",), ("d", width, "", None)], evex=self.evex)
            v.after = writers + [self.last[r] for r in regs_in(h.alts[0][0]) if r in self.last and h.pinned]
        return self.known[key]

    # ---- the ends of the block
    def carried(self, lanes):
        """entries: [value at the start, value at the end, register, home, store, wanted after the loop]"""
        b, stores = self.b, [s for s in self.events if s.kind == "STORE"]
        for r, v in self.ins.items():
            out = self.reg[r] if r in b.live_out else None
            self.entries.append([v if r in b.live_in else None, out, v.reg, None, None, r in b.exit])
        inputs = [v for v in self.values if v.kind == "mem" and not v.writers and v.uses]
        for v in [v for v in self.values if v.kind == "mem" and v.uses]:
            source = None
            if lanes and (v.fold == 8 or re.match('vbroadcast[if](128|..x)', v.load.op) and 'x8' not in v.load.op and '32x2' not in v.load.op) and not v.home.pinned:
                if len(v.writers) == 1 and v.writers[0].kind == "STORE" and v.writers[0].home.holds(v.home): source, s = v.writers[0].src[0], v.writers[0]
                elif not v.writers and self.free and (s := next((s for s in stores if s.flags & NEXT and s.home.holds(v.home) and not s.home.pinned), None)):
                    source = self.memory(s.home, s.home.size, 1, None, v.fp, [])
                    if source not in inputs: inputs.append(source); [t.kills.append((source, s.home)) for t in self.events if t.writes and self.overlap(t.home, s.home)]
            if source and source.width == v.width == s.home.size and (p := self.permute(v, source, (v.home.off - s.home.off) // 8)): v.perm, p.store = p, s
            else:
                for s in v.writers: s.required = True
        for s in stores:
            v = next((v for v in inputs if v.fold == 1 and v.home.same(s.home) and v.width == s.home.size), None) if self.free and s.flags & NEXT and not s.home.pinned else None
            others = [x for x in inputs if self.overlap(x.home, s.home) and x is not v and not (x.perm and x.perm.store is s)] + \
                     [x for x in self.events if x.writes != 2 and self.overlap(x.home, s.home)]
            if v and not others and not s.flags & LATER and s.src[0].width <= s.home.size: self.entries.append([v, s.src[0], None, s.home, s, bool(s.flags & EXIT)])
            elif s.flags or [x for x in self.events if x.writes != 2 and self.overlap(x.home, s.home)]: s.required = True
        for v in inputs * self.free:
            if not v.home.pinned and not any(s.writes and self.overlap(s.home, v.home) for s in self.events): self.entries.append([v, v, None, v.home, None, False])

    def permute(self, v, source, lane):
        w, pos = v.width, min(u.pos for u, _ in v.uses) - 0.25
        if v.home.size > 8:                                          # two or four lanes
            if lane * 8 % v.home.size: return None
            if w == 32: op, tokens, src = 'vpermpd' if v.fp else 'vpermq', ['$' + str((0x44, 0xee)[lane // 2]), ('s', 0, w)], [source]
            else: op, tokens, src = 'vshuff64x2' if v.fp else 'vshufi64x2', ['$' + str(0x55 * (lane // 2) if v.home.size == 16 else (0x44, 0xee)[lane // 4]), ('s', 0, w), ('s', 0, w)], [source]
        elif w == 16: op, tokens, src = ("vshufpd", [f"$" + str(3 * lane), ("s", 0, w), ("s", 0, w)], [source]) if v.fp else ("vpshufd", [f"$" + str((0x44, 0xee)[lane]), ("s", 0, w)], [source])
        elif w == 32: op, tokens, src = "vpermpd" if v.fp else "vpermq", [f"$" + str(0x55 * lane), ("s", 0, w)], [source]
        else:
            h = self.known.get(("lane", lane)) or self.known.setdefault(("lane", lane), Home(self, -1, 8 * lane, 8, [(f"Lks_lanes+{8 * lane}(%rip)", f"{{lanes}}+{8 * lane}(%rip)")], False))
            op, tokens, src = "vpermpd" if v.fp else "vpermq", [("s", 0, w), ("s", 1, w)], [source, self.memory(h, w, 8, None, False, [])]
            if self.free and not src[1].uses: self.entries.append([src[1], src[1], None, h, None, False])
        if w == 16 and v.fp: return None
        u = Unit(self, "PERM", pos, src=src, dst=v, forms=[Form(op, tokens + [("d", w, "", None)], evex=self.evex)], was=[0] * len(src))
        self.used(u)
        return u

    # ---- sums
    def flatten(self, on):
        ends = {id(e[1]) for e in self.entries}
        optional = {id(e[4]) for e in self.entries} | {id(v.perm.store) for v in self.values if v.perm}
        self.units = [u for u in self.units if u.kind != "STORE" or u.required or id(u) in optional]      # spills vanish
        alive = set(self.units)
        for v in self.values: v.uses = [(u, n) for u, n in v.uses if u in alive]
        kind = lambda u: on and u.kind == "OP" and u.forms[0].op in ADDS and not u.forms[0].masked and not u.home and ADDS[u.forms[0].op]
        inner = lambda v: v.kind == "op" and kind(v.made) and len(v.uses) == 1 and kind(v.uses[0][0]) == kind(v.made) and v.uses[0][0].dst.width == v.width \
            and (v.uses[0][1] == 2 or "madd" not in v.uses[0][0].forms[0].op) and id(v) not in ends
        todo, gone = [u for u in self.units if kind(u) and not inner(u.dst)], set()
        while todo:
            root = todo.pop()
            s = dict(id=len(self.sums), value=root.dst, width=root.dst.width, kind=kind(root), chains=1, units=[])
            def term(k, pos, chain, sign=1, **more): s["units"].append(dict(kind=k, pos=pos, sum=s, chain=chain, sign=sign, **more))
            def take(u, n, sign, chain, pos, new):
                v = u.src[n]
                if inner(v) and not (new and s["chains"] == CHAINS):
                    if not new: return expand(v.made, sign, chain)
                    c = s["chains"]; s["chains"] += 1
                    expand(v.made, sign, c); term("JOIN", pos, chain, joins=c)
                elif v.kind != "zero" or s["kind"] == "and":
                    term("VAL", pos, chain, sign, src=[v], was=[u.was[n]], reg=u.reg, enc=u.enc)
                    if inner(v): todo.append(v.made)
            def expand(u, sign, chain):
                gone.add(u)
                op = u.forms[0].op
                if "madd" in op:
                    take(u, 2, sign, chain, u.pos - 0.5, False)
                    return term("MADD", u.pos, chain, sign, src=u.src[:2], was=u.was[:2], forms=u.forms, reg=u.reg, enc=u.enc)
                first = 1 if inner(u.src[1]) or not inner(u.src[0]) else 0
                for n in (first, 1 - first): take(u, n, -sign if n == 0 and "sub" in op else sign, chain, u.pos - 0.5 * (n == first), n != first)
            expand(root, 1, 0)
            for _ in range((len(s["units"]) > 3) + (len(s["units"]) > 7)):      # spare chains
                if s["chains"] < CHAINS: term("JOIN", root.pos + 0.1, 0, joins=s["chains"]); s["chains"] += 1
            self.sums.append(s)
        self.units = [u for u in self.units if u not in gone]
        for v in self.values: v.uses = [(u, n) for u, n in v.uses if u not in gone]
        for s in self.sums:
            s["value"].kind, s["units"] = "sum", [Unit(self, **t) for t in s["units"]]
            assert any(u.kind != "JOIN" for u in s["units"]), "a sum of nothing"
            s["value"].made = s
            for u in s["units"]: self.used(u)

    def finish(self):
        """drops what nothing needs, orders the units as they stood, completes the dependences, and finds the scratch words"""
        self.units.sort(key=lambda u: u.pos)
        alive, early = set(self.units), {u for u in self.units if u.kind == "FIXED" and id(u.text) in self.early}
        for v in self.values: v.uses = [(u, n) for u, n in v.uses if u in alive]
        for u in self.units:
            for v in u.src:
                u.pred.update(v.after + [v.perm] * bool(v.perm) + ([v.made] if v.kind == "op" else v.made["units"] if v.kind == "sum" else []))
            u.pred &= alive
            if u not in early and u.kind != "NOP": u.pred |= early
        done, out = set(), []
        def visit(u):
            if u not in done:
                done.add(u); [visit(p) for p in sorted(u.pred, key=lambda p: p.pos)]; out.append(u)
        for u in self.units: visit(u)
        self.units = out
        for n, u in enumerate(self.units): u.id = n
        for v in self.values:                                       # where the old text let a value leave the registers
            uses = sorted(((u.id, n, u) for u, n in v.uses if u.kind != "PERM"), reverse=True)
            for k, (_, n, u) in enumerate(uses):
                if k == len(uses) - 1 and v.kind in ("op", "sum") and u.was[n] != v.born: max([v.made] if v.kind == "op" else [x for x in v.made["units"] if x.src], key=lambda x: x.id).park = 8
                if k and u.was[n] >= 0 and u.was[n] not in [x.was[j] for _, j, x in uses[:k]]: u.drop.add(n)
        free, b = collections.defaultdict(set), self.b
        span = lambda h: range(h.off, h.off + h.size)
        for s in self.events:                                       # words of stores that stay are free before them, and after their last reader
            if s.kind == "STORE": free[s.home.cls].update(span(s.home))
        for p, place, dead in zip(b.probes, b.place, b.dead): free[place[0]].update(place[1] + k for k, d in enumerate(dead) if d)
        for u in self.events:
            if u.kind != "STORE": free[u.home.cls].difference_update(span(u.home))
        shared = {(h.cls, k) for h in [u.home for u in self.events if u in alive] + [v.home for v in self.values if v.home and v.uses] for k in span(h)}
        self.slots, W = [], self.wide
        for c, words in free.items():
            if not words or not self.bases[c]: continue
            r, mod = self.align[c]
            for off in sorted(words):
                if (r + off) % min(mod, W) == 0 and all(off + k in words for k in range(W)) and not (self.slots and self.slots[-1].cls == c and self.slots[-1].off + W > off):
                    first = min(self.bases[c], key=lambda x: abs(off - self.bases[c][x][0]))
                    self.slots.append(self.home(c, off, W, first))
        self.slots = [h for h in self.slots if not any(x.cls != h.cls and self.overlap(h, x) for x in self.homes)]
        own = lambda h: not any((h.cls, k) in shared for k in span(h))
        self.slots = sorted(self.slots, key=lambda h: not own(h))[:127]
        self.own = sum(map(own, self.slots))

    def report(self):
        c = collections.Counter(u.kind for u in self.units)
        return f"units {dict(c)}, {len(self.sums)} sums, {len(self.entries)} values at the ends, {self.own} + {len(self.slots) - self.own} scratch slots of {self.wide} bytes"
