"""From a graph (ssa.py) to the text of a kernel, f(rdi = memory, rsi = turns), and to two bounds on its cycles.

Memory: the carried vectors, the inputs, words that pass values between lanes, then scratch. Vector registers have any number in the text for
../search, which orders and allocates; plain=True allocates here, in the order of the graph, for tests."""
import re
from itertools import combinations
from ssa import Refused

REG = {2: "xmm", 4: "ymm", 8: "zmm"}
SCRATCH = 480                                       # vectors that an allocator may spill to


def fits(idx, want): return all(i is None or i == w for i, w in zip(idx, want))


def perm_form(n, isa, idx, masked=False):
    """(class, mnemonic, immediate or None for an index vector) of a permutation of one register."""
    if all(i is None or i // 2 == l // 2 for l, i in enumerate(idx)):
        for name, pat in (("vpunpcklqdq", (0, 0)), ("vpunpckhqdq", (1, 1))):
            if fits(idx, [l & ~1 | pat[l % 2] for l in range(n)]):
                return "shufd", name, ()
        if not masked and fits(idx, [l ^ 1 for l in range(n)]):
            return "shufd", "vpshufd", 0x4e
        return "shufd", "vshufpd", sum(((l if i is None else i) & 1) << l for l, i in enumerate(idx))
    if n == 4:
        return "perm", "vpermq", sum((l if i is None else i) << 2 * l for l, i in enumerate(idx))
    for s in range(1, n):
        if fits(idx, [(l + s) % n for l in range(n)]):
            return "align", "valignq", s
    half = [idx[l] if idx[l] is not None else idx[l + 4] - 4 if idx[l + 4] is not None else l for l in range(4)]
    if all(0 <= h < 4 for h in half) and fits(idx, half + [h + 4 for h in half]):
        return "perm", "vpermq", sum(h << 2 * l for l, h in enumerate(half))
    blocks = [{i // 2 for i in idx[2 * b:2 * b + 2] if i is not None} for b in range(4)]
    if all(i is None or i % 2 == l % 2 for l, i in enumerate(idx)) and all(len(c) < 2 for c in blocks):
        return "perm", "vshufi64x2", sum(min(c, default=0) << 2 * b for b, c in enumerate(blocks))
    return "perm", "vpermq", None


def perm2_form(n, isa, idx, masked=False):
    """(class, mnemonic, immediate, exchanged) for two registers, or None where the instruction set has no single instruction."""
    for swap in (0, 1):
        ix = [i if i is None or not swap else (i + n) % (2 * n) for i in idx]
        if all(i is None or (i % n // 2 == l // 2 and i // n == l % 2) for l, i in enumerate(ix)):
            for name, b in (("vpunpcklqdq", 0), ("vpunpckhqdq", 1)):
                if all(i is None or i % 2 == b for i in ix):
                    return "shufd", name, (), swap
            return "shufd", "vshufpd", sum(((i or 0) & 1) << l for l, i in enumerate(ix)), swap
        if isa != "avx2":
            for s in range(1, n):
                if fits(ix, range(s, s + n)):
                    return "align", "valignq", s, swap
        blocks = []
        for b in range(n // 2):
            x, y = ix[2 * b:2 * b + 2]
            c = {i // 2 for i in (x, y) if i is not None}
            blocks.append(-1 if len(c) > 1 or (x is not None and x % 2) or (y is not None and not y % 2) else c.pop() if c else None)
        if -1 not in blocks and n > 2:
            h = n // 4
            if isa == "avx2":
                return "perm", "vperm2i128", (blocks[0] or 0) | (blocks[1] or 0) << 4, swap
            if all(c is None or c // (n // 2) == b // h for b, c in enumerate(blocks)):
                return "perm", "vshufi64x2", sum(((c or 0) % (n // 2)) << (n // 4) * b for b, c in enumerate(blocks)), swap
    return None if isa == "avx2" else ("perm", "vpermt2q", None, 0)


CLASS = dict(add="alu", sub="alu", madlo="mul", madhi="mul", sll="shift", srl="shift", sra="shift", sllv="shift", srlv="shift", srav="shift",
             shrd="shrd", shrdv="shrd", andor="alu", shufbm="shuf", blend="alu", store="store", bcast="load", dup="loadw", input="load")
CLASS.update(addd="alu", subd="alu", slld="shift", slldv="shift", srad="shift", sradv="shift", muldq="mulu", muludq="mulu", hdup="loadw", ldup="loadw", hdupr="shufd", ldupr="shufd", blendd="alu", load4="load", window="load", part="store")
CLASS["and"] = "alu"
NAME = dict(add="vpaddq", sub="vpsubq", madlo="vpmadd52luq", madhi="vpmadd52huq", sll="vpsllq", srl="vpsrlq", sra="vpsraq", sllv="vpsllvq",
            srlv="vpsrlvq", srav="vpsravq", addd="vpaddd", subd="vpsubd", slld="vpslld", slldv="vpsllvd", srad="vpsrad", sradv="vpsravd", muldq="vpmuldq", muludq="vpmuludq")
LOADS = ("const", "input", "bcast", "dup", "hdup", "ldup", "load4", "window")
BASES = "rbx rbp r8 r9 r10 r11 r12 r13 r14 r15".split()         # without EVEX a short displacement reaches eight vectors
MANY = {}                                           # runs of instructions: name -> function(op) that gives (operations by class, latency)
DOUBLE = dict(vpermq="vpermpd", vpermt2q="vpermt2pd", vpermi2q="vpermi2pd", vpblendmq="vblendmpd", vshufi64x2="vshuff64x2", vperm2i128="vperm2f128", vpand="vandpd", vpandq="vandpd")
PRINT = {}                                          # further instructions: name -> function(writer, op)


def kind(g, op):
    if op.name == "perm":
        return perm_form(g.lanes, g.isa, op.imm, op.mask is not None)[0]
    if op.name == "perm2":
        return perm2_form(g.lanes, g.isa, op.imm, op.mask is not None)[0]
    if op.name == "bcast" and op.imm[1] > 1:
        return "loadw"
    return CLASS.get(op.name)


def ports(*groups): return {k: (frozenset(p), l) for names, p, l in groups for k in names.split()}


_I256 = ports(("mul fma fadd", (0, 1), 4), ("mulu", (0, 1), 5), ("shift shrd", (0, 1), 1), ("alu", (0, 1, 5), 1), ("perm align tovec smulh", (5,), 3), ("shuf shufd", (1, 5), 1),
              ("smul", (1,), 3), ("salu", (0, 1, 5, 6), 1))
_I512 = ports(("mul fma fadd", (0, 5), 4), ("mulu", (0, 5), 5), ("shift shrd", (0,), 1), ("alu", (0, 5), 1), ("perm align", (5,), 3), ("shuf shufd", (5,), 1))
_ZEN = lambda a, p, al, fa: ports(("mul fma", (0, 1), 4), ("mulu", (0, 1), 3), ("fadd", (2, 3), fa), ("shift", (2, 3), a), ("shrd", (0, 1), 2), ("alu", (0, 1, 2, 3), a),
                                  ("perm loadw", (1, 2), p), ("align", (1, 2), al), ("shuf", (1, 2), 2), ("shufd", (0, 1, 2, 3), a),
                                  ("smul", (11,), 3), ("salu smulh", (10, 11, 12, 13), 1))
# core: (classes at 128 and 256 bits, at 512, pipes taken by a 512-bit operation, loads, stores, dispatch a cycle, store to load)
CORES = dict(
    icx=(_I256, _I512, 1, 2, 1, 5, 7),
    glc=({**_I256, **ports(("fadd", (1, 5), 2))}, {**_I512, **ports(("fadd", (0, 5), 3))}, 1, 2.5, 1.5, 6, 7),
    zen3=(ports(("fma", (0, 1), 4), ("mulu", (0, 3), 3), ("fadd", (2, 3), 3), ("shift shuf shufd loadw", (1, 2), 1), ("alu", (0, 1, 2, 3), 1), ("perm align", (2,), 6.5),
                ("smul", (11,), 3), ("salu smulh", (10, 11, 12, 13), 1)), None, 1, 2, 1, 6, 10),
    zen4=(_ZEN(1, 4, 3, 3), _ZEN(1, 5, 4, 3), 2, 2, 1, 6, 11),
    zen5=(_ZEN(1.4, 4, 3, 2), _ZEN(1.4, 5, 5, 2), 1, 2, 1, 6, 10))


def counts(g, ops=None):
    c = {}
    for op in ops or g.live():
        k = kind(g, op)
        if k:
            c[k] = c.get(k, 0) + 1
        for k, n in MANY[op.name](op)[0].items() if op.name in MANY else ():
            c[k] = c.get(k, 0) + n
    c["store"] = c.get("store", 0) + len(g.in_memory)
    return c


def pipe_bound(c, core, lanes):
    t = CORES[core]
    table, times = (t[1], t[2]) if lanes == 8 else (t[0], 1)
    use = {}
    for k, n in c.items():
        if k in table:
            use[table[k][0]] = use.get(table[k][0], 0) + n * times
    every = sorted(set().union(*use)) if use else []
    best = 0
    for r in range(1, len(every) + 1):
        for s in combinations(every, r):
            best = max(best, sum(n for p, n in use.items() if p <= set(s)) / r)
    return max(best, c.get("store", 0) * times / t[4], (c.get("load", 0) + c.get("loadw", 0)) * times / t[3])


def path_bound(g, core, ops=None, turns=6, once=False):
    """Cycles a turn if only latencies counted; once: from the carried values to the end of one turn. Integer sums may be reordered, as the search does it:
    their multiply-adds stand in chains of at most six, in the order in which the factors arrive."""
    t = CORES[core]
    table = t[1] if g.lanes == 8 else t[0]
    ops = ops or g.live()
    lat = []
    for op in ops:
        k = kind(g, op)
        lat.append(MANY[op.name](op)[1] if op.name in MANY else t[6] + 12 if op.name in ("window", "load4") else t[6] + (table.get(k, (0, 0))[1] if k == "loadw" else 0) if k in ("load", "loadw") and op.name != "input" else table[k][1] if k in table else 0)
    link = lambda op: op.name in ("madlo", "madhi") or (op.name in ("add", "sub") and op.mask is None and op.src[0].id != op.src[1].id)
    uses, terms = {out.id: 2 for _, out, _ in g.carried if out is not None}, {}
    for op in ops:
        for n, s in enumerate(op.src):
            uses[s.id] = uses.get(s.id, 0) + (1 if link(op) and (n == 0 or op.name[0] != "m") else 2)
    for op in ops:
        if link(op):
            mads, plain = ([op.src[1:]], []) if op.name[0] == "m" else ([], [])
            for s in op.src[:1] if mads else op.src:
                if s.id in terms and uses[s.id] == 1:
                    mads, plain = mads + terms[s.id][0], plain + terms[s.id][1]
                elif s.op.name != "const":
                    plain = plain + [s]
            terms[op.dst.id] = mads, plain
    alu, mul = table["alu"][1], table.get("mul", (0, 4))[1]

    def total(mads, plain, at):
        ready, parts = sorted(max(at[a.id], at[b.id]) for a, b in mads), sorted(at[s.id] for s in plain)
        chains = [parts.pop(0) if parts and parts[0] <= ready[i] else -999 for i in range(-(-len(ready) // 6))]
        for r in ready:
            i = max((c for c in chains if c <= r), default=min(chains))
            chains[chains.index(i)] = max(i, r) + mul
        parts = sorted(parts + chains)
        while len(parts) > 1:
            parts = sorted(parts[2:] + [parts[1] + alu])
        return parts[0] if parts else -999
    start, ends = [0] * len(g.carried), []
    for _ in range(1 if once else turns):
        at = {}
        for op, l in zip(ops, lat):
            d = op.dst.id
            if d in terms:
                if uses.get(d) != 1:                # else it is part of a longer sum
                    at[d] = total(*terms[d], at)
            else:
                at[d] = start[op.imm] if op.name == "state" else max([at[s.id] for s in op.src], default=-999) + l
        start = [at[out.id] if out is not None else 0 for _, out, _ in g.carried]
        ends.append(max(start))
    if once:
        return ends[0]
    return (ends[-1] - ends[turns // 2 - 1]) / (turns - turns // 2)


def layout(g):
    """Offsets in vectors: carried, inputs, passing words, scratch, end."""
    a = len(g.carried)
    b = a + len(g.inputs)
    c = b + g.words
    return 0, a, b, c, c + SCRATCH


class Writer:
    def __init__(self, g, name):
        self.g, self.name, self.n, self.size = g, name, g.lanes, 8 * g.lanes
        self.ops = g.live()
        self.uses, self.last = {}, {}
        for i, op in enumerate(self.ops):
            for s in op.src:
                self.uses.setdefault(s.id, []).append(op)
                self.last[s.id] = i
        for _, out, _ in g.carried:
            if out is not None:
                self.last[out.id] = 10**9
        self.lines, self.pool, self.masks, self.reg, self.fresh = [], {}, {}, {}, 32
        self.evex, self.spare = g.isa != "avx2", None
        self.mov = "vmovdqa64" if self.evex else "vmovdqa"
        self.word, self.words, spent, ends = {}, 0, {}, {}
        for op in self.ops:
            if op.name in ("store", "part"):
                key = op.imm if op.name == "store" else op.imm[0]
                ends[key] = max([ends.get(key, 0), self.last.get(op.dst.id, 0)] + [self.last.get(u.dst.id, 0) for u in self.uses.get(op.dst.id, ()) if u.name in LOADS])
        for i, op in enumerate(self.ops):           # without EVEX, words that were read long ago are used again, so that short displacements reach them
            key, n = (op.imm, 1) if op.name == "store" else op.imm[:2] if op.name == "part" else (None, 0)
            if n and key not in self.word:
                old = min(spent.setdefault(n, []), default=None)
                if old and old[0] + 120 < i and not self.evex:
                    spent[n].remove(old)
                    self.word[key] = old[1]
                else:
                    self.word[key] = self.words
                    self.words += n
                spent[n].append((ends[key], self.word[key]))

    def r(self): self.fresh += 1; return f"%{REG[self.n]}{self.fresh}"
    def put(self, s): self.lines.append("\t" + s)

    def place(self, v):
        at = layout(self.g)
        if v.op.name == "state":
            return self.size * v.op.imm
        if v.op.name in ("part", "window"):
            return self.size * (at[2] + self.word[(v if v.op.name == "part" else v.op.src[0]).op.imm[0]]) + 8 * (v.op.imm[2] if v.op.name == "part" else v.op.imm)
        return self.size * (at[1] + v.home[1] if v.home[0] == "in" else at[2] + self.word[v.home[1]])

    def constant(self, words):
        """The name of the words in the pool: one word if all are equal."""
        key = words[:1] if len(set(words)) == 1 and self.evex else tuple(words)
        self.pool.setdefault(key, len(self.pool))
        return f"@{self.pool[key]}@", len(key) == 1

    def load(self, v, to=None):
        op, to = v.op, to or self.r()
        if op.name == "const":
            if not any(v.const):
                x = to.replace("zmm", "xmm").replace("ymm", "xmm")
                self.put(f"{'vpxorq' if self.evex else 'vpxor'} {x}, {x}, {x}")
            else:
                at, one = self.constant(v.const)
                self.put(f"{'vpbroadcastq' if one else self.mov} {at}, {to}")
        elif op.name == "input":
            self.put(f"{self.mov} {self.place(v)}(%rdi), {to}")
        elif op.name in ("dup", "hdup", "ldup"):
            self.put(f"{dict(dup='vmovddup', hdup='vmovshdup', ldup='vmovsldup')[op.name]} {self.place(op.src[0])}(%rdi), {to}")
        elif op.name == "window":
            self.put(f"{'vmovdqu64' if self.evex else 'vmovdqu'} {self.place(v)}(%rdi), {to}")
        elif op.name == "load4":
            self.put(f"{'vmovdqu64' if self.evex else 'vmovdqu'} {self.place(op.src[0]) + 4}(%rdi), {to}")
        else:
            lane, group = op.imm
            name = {1: "vpbroadcastq", 2: "vbroadcasti64x2" if self.evex else "vbroadcasti128", 4: "vbroadcasti64x4"}[group]
            self.put(f"{name} {self.place(op.src[0]) + 8 * lane}(%rdi), {to}")
        return to

    def get(self, v, fold=False):
        """A register that holds v, or with fold a memory operand where v lies in memory and has this one use."""
        op = v.op
        if v.id in self.reg:
            return self.reg[v.id]
        once = len(self.uses.get(v.id, ())) == 1
        if fold and (once or self.plain) and op.name == "const" and any(v.const):
            at, one = self.constant(v.const)
            if not one or self.evex:
                return at + (f"{{1to{self.n}}}" if one else "")
        if fold and once and op.name in ("input", "window"):
            return f"{self.place(v)}(%rdi)"
        if fold and once and op.name == "bcast" and op.imm[1] == 1 and self.evex:
            return f"{self.place(op.src[0]) + 8 * op.imm[0]}(%rdi){{1to{self.n}}}"
        to = self.load(v)
        if not (self.plain and op.name == "const") and (op.name != "const" or any(v.const)):
            self.reg[v.id] = to
        return to

    def over(self, v, i):
        """A register with v that may be overwritten."""
        if v.id in self.reg and self.last[v.id] == i and sum(s.id == v.id for s in self.ops[i].src) == 1 and v.op.name != "state":
            return self.reg[v.id]
        if v.id not in self.reg and v.op.name in LOADS:
            return self.load(v)
        to = self.r()
        self.put(f"{self.mov} {self.get(v)}, {to}")
        return to

    def mask(self, m):
        if isinstance(m, tuple) and m[0] == "halves":
            bits = sum(3 << 2 * l for l in range(self.n) if m[1] >> l & 1)
        elif isinstance(m, tuple):
            bits = m[1] if m[0] == "bits" else sum(m[1] << 8 * l for l in range(self.n))
        else:
            bits = m
        if bits not in self.masks:
            self.masks[bits] = len(self.masks) + 1
        k = self.masks[bits]
        if k > self.stay and self.many:                     # the seventh register takes turns
            self.put(f"kmovq {self.constant((bits,))[0]}, %k7")
            k = 7
        return f"{{%k{k}}}"

    def spare_mask(self, op):
        """A mask register for a mask that is computed: of those that constants leave, the one that has been free longest."""
        if self.spare is None:
            self.spare = [(-1, k) for k in range(self.stay + 1, 8 - self.many)]
        now = self.ops.index(op)
        free = min(self.spare, default=(now, 0))
        if free[0] >= now:
            raise Refused("no mask register is free")
        self.spare[self.spare.index(free)] = (self.last[op.dst.id], free[1])
        return f"%k{free[1]}"

    def dest(self, op, i, arity):
        """The destination of an instruction that may be masked: (register, text)."""
        if op.mask is None:
            d = self.r()
            return d, d
        m = ("halves", op.mask) if op.name in ("addd", "subd", "slld", "slldv") else op.mask
        if len(op.src) > arity:
            d = self.over(op.src[-1], i)
            return d, d + self.mask(m)
        d = self.r()
        return d, d + self.mask(m) + "{z}"

    def instruction(self, op, i):
        name, s, put = op.name, op.src, self.put
        if name in LOADS or name == "state":
            return
        if name == "part":
            x = self.get(s[0])
            put(f"vmovq {re.sub('[yz]mm', 'xmm', x)}, {self.place(op.dst)}(%rdi)" if op.imm[3] == 1 else f"{'vmovdqu64' if self.evex else 'vmovdqu'} {x}, {self.place(op.dst)}(%rdi)")
            return
        if name == "store":
            put(f"{self.mov} {self.get(s[0])}, {self.place(op.dst)}(%rdi)")
            return
        if name in ("add", "sub", "and", "sllv", "srlv", "srav", "addd", "subd", "slldv", "sradv", "muldq", "muludq"):
            a, b = s[:2]
            if name in ("add", "and", "addd", "muldq", "muludq") and a.id not in self.reg and b.id in self.reg:
                a, b = b, a
            a, b = self.get(a), self.get(b, not (self.evex and name in ("addd", "subd", "slldv", "sradv") and b.op.name in ("const", "bcast")))
            d, t = self.dest(op, i, 2)
            put(f"{NAME.get(name) or ('vpandq' if self.evex else 'vpand')} {b}, {a}, {t}")
        elif name in ("hdupr", "ldupr"):
            a, d = self.get(s[0]), self.r()
            put(f"{'vmovshdup' if name == 'hdupr' else 'vmovsldup'} {a}, {d}")
        elif name == "blendd":
            a, b, d = self.get(s[0]), self.get(s[1]), self.r()
            put(f"vpblendmd {b}, {a}, {d}{self.mask(0xaaaa & 4**self.n - 1)}" if self.evex else f"vpblendd $0xaa, {b}, {a}, {d}")
        elif name in ("sll", "srl", "sra", "slld", "srad"):
            a = self.get(s[0])
            d, t = self.dest(op, i, 1)
            put(f"{NAME[name]} ${op.imm}, {a}, {t}")
        elif name in ("madlo", "madhi"):
            a, b = s[1:]
            if a.id not in self.reg and (b.id in self.reg or len(self.uses[a.id]) == 1):
                a, b = b, a
            a, b = self.get(a), self.get(b, True)
            d = self.over(s[0], i)
            put(f"{NAME[name]} {b}, {a}, {d}" + ("" if op.mask is None else self.mask(op.mask)))
        elif name == "shrd":
            a, b, d = self.get(s[0]), self.get(s[1], True), self.r()
            put(f"vpshrdq ${op.imm}, {b}, {a}, {d}")
        elif name == "shrdv":
            b, c = self.get(s[1]), self.get(s[2], True)
            d = self.over(s[0], i)
            put(f"vpshrdvq {c}, {b}, {d}")
        elif name == "andor":
            b, c = self.get(s[1]), self.get(s[2], True)
            d = self.over(s[0], i)
            put(f"vpternlogq $0xea, {c}, {b}, {d}")
        elif name == "shufbm":
            a, b = self.get(s[1]), self.get(s[2], True) if len(set(s[2].const)) > 1 else self.get(s[2])
            d = self.over(s[0], i)
            put(f"vpshufb {b}, {a}, {d}{self.mask(op.mask)}")
        elif name == "blend":
            a, old = s
            if not self.evex:
                x, y, d = self.get(old), self.get(a, a.op.name != "bcast"), self.r()
                put(f"vpblendd ${sum(3 << 2 * l for l in range(self.n) if op.mask >> l & 1)}, {y}, {x}, {d}")
            else:
                x, y, d = self.get(old), self.get(a, True), self.r()
                put(f"vpblendmq {y}, {x}, {d}{self.mask(op.mask)}")
        elif name == "perm":
            _, m, imm = perm_form(self.n, self.g.isa, op.imm, op.mask is not None)
            a = self.get(s[0])
            x = self.get(self.g.const([l if j is None else j for l, j in enumerate(op.imm)])) if imm is None else None
            d, t = self.dest(op, i, 1)
            put(f"{m} {a}, {x}, {t}" if imm is None else f"{m} {a}, {a}, {t}" if imm == () else
                f"{m} ${imm}, {a}, {t}" if m in ("vpermq", "vpshufd") else f"{m} ${imm}, {a}, {a}, {t}")
        elif name == "perm2":
            _, m, imm, swap = perm2_form(self.n, self.g.isa, op.imm, op.mask is not None)
            z = "" if op.mask is None else self.mask(op.mask) + "{z}"
            if imm is None:
                n, idx = self.n, [l if j is None else j for l, j in enumerate(op.imm)]
                dead = [k for k in (0, 1) if s[k].id in self.reg and self.last[s[k].id] == i and s[k].op.name != "state" and s[0].id != s[1].id]
                if dead:
                    k = dead[0]
                    x, b = self.get(self.g.const([(j + n * k) % (2 * n) for j in idx])), self.get(s[1 - k], True)
                    d = self.reg[s[k].id]
                    put(f"vpermt2q {b}, {x}, {d}{z}")
                else:
                    a, b = self.get(s[0]), self.get(s[1], True)
                    d = self.load(self.g.const(idx))
                    put(f"vpermi2q {b}, {a}, {d}{z}")
            else:
                a, b = (self.get(x) for x in (s[::-1] if swap else s))
                d = self.r()
                put(f"{m} {b}, {a}, {d}{z}" if imm == () else f"valignq ${imm}, {a}, {b}, {d}{z}" if m == "valignq" else f"{m} ${imm}, {b}, {a}, {d}{z}")
        else:
            d = PRINT[name](self, op, i)
        if name in ("blend", "perm", "perm2", "and") and any(type(x).__name__ == "FR" for x in op.dst.r):     # doubles move by their own instructions
            m, rest = self.lines[-1].split(None, 1)
            if m == "vpblendd":
                m, rest = "vblendpd", f"${op.mask}," + rest.split(",", 1)[1]
            self.lines[-1] = f"\t{DOUBLE.get(m, m)} {rest}"
        self.reg[op.dst.id] = d

    def body(self, plain):
        g, self.plain = self.g, plain
        fixed, tests = len({(op.mask, op.name in ("addd", "subd", "slld", "slldv")) for op in self.ops if op.mask is not None or op.name == "blendd"}), any(op.name == "test" for op in self.ops)
        self.many = fixed > 7 - 2 * tests and self.evex
        self.stay = 6 - 2 * tests if self.many else fixed                   # mask registers that keep a constant
        held = {}
        for j, (v, out, _) in enumerate(g.carried):
            if any(op.name not in LOADS for op in self.uses.get(v.id, ())) or any(o is not None and o.id == v.id for _, o, _ in g.carried):
                held[j] = self.reg[v.id] = self.r()
        for i, op in enumerate(self.ops):
            self.instruction(op, i)
        ends = []
        for j, (v, out, _) in enumerate(g.carried):
            if out is not None and (j in g.in_memory or j not in held):
                self.put(f"{self.mov} {self.get(out)}, {self.size * j}(%rdi)")
            if out is not None and j in held and out.id != v.id:
                ends.append((self.get(out), held[j]))
        taken = set(held.values())
        for k, (a, b) in enumerate(ends):           # a carried value that only moves on is copied first
            if a in taken:
                t = self.r()
                self.put(f"{self.mov} {a}, {t}")
                ends[k] = (t, b)
        for a, b in ends:
            self.put(f"{self.mov} {a}, {b}")
        return held

    def text(self, plain=False, head=""):
        held = self.body(plain)
        body, size, name = self.lines, self.size, self.name
        often = lambda k: -sum(f"@{self.pool[k]}@" in l for l in self.lines) * (not self.evex)
        wide = sorted((k for k in self.pool if len(k) > 1), key=often)
        words = [k for k in self.pool if len(k) == 1]
        bits = list(self.masks)[:self.stay if self.many else 7] if self.evex else []
        at = {self.pool[k]: size * i for i, k in enumerate(wide)}
        at.update({self.pool[k]: -8 * (i + 1) for i, k in enumerate(words)})
        for j, off in at.items():
            body = [l.replace(f"@{j}@", f"{off}(%rax)") for l in body]
        pre = [f"\t{self.mov} {size * j}(%rdi), {r}" for j, r in held.items()]
        post = [f"\t{self.mov} {r}, {size * j}(%rdi)" for j, r in held.items() if j not in self.g.in_memory]
        if plain:
            from alloc import allocate
            body = allocate(pre + body + post, 32 if self.evex else 16, self.mov, size * layout(self.g)[3], size, SCRATCH)
            pre, post = [], []
        at = layout(self.g)
        first, end = size * (at[2] + self.words), min(size * (at[2] + self.words + 128), 16384)
        scratch, setup, saved = [f"#@ scratch rdi {first} {end}"], [f"\tleaq L{name}_c(%rip), %rax"], []
        if not self.evex:
            free = [r for r in BASES + ["rcx", "rdx", "rax"] if r not in self.g.gprs]
            more = max(1, min(-(-len(wide) // 8), 2 if self.g.gprs else 3))
            pools, bases = free[-more:][::-1], ["rdi"] + free[:-more]

            def near(m, regs):
                k = min(int(m.group(1)) // 256, len(regs) - 1)
                return f"{int(m.group(1)) - 128 - 256 * k}(%{regs[k]})"
            body, pre, post = ([re.sub(r"(\d+)\(%rax\)", lambda m: near(m, pools), re.sub(r"(\d+)\(%rdi\)", lambda m: near(m, bases), l)) for l in x] for x in (body, pre, post))
            setup = [f"\tleaq L{name}_c+{128 + 256 * k}(%rip), %{r}" for k, r in enumerate(pools)] + [f"\tleaq {128 + 256 * k}(%rdi), %{r}" for k, r in enumerate(bases)][::-1]
            scratch = [f"#@ scratch {r} {max(first - 256 * k, 0) - 128} {128 if k + 1 < len(bases) else end - 256 * k - 128}" for k, r in enumerate(bases)
                       if first < 256 * (k + 1) or k + 1 == len(bases)]
            saved = [r for r in bases + pools + sorted(self.g.gprs) if r in ("rbx", "rbp", "r12", "r13", "r14", "r15")]
        out = [f"/* {head} */"] + scratch + ["#@ code", "\t.p2align 6", f"#@ func {name}", f"{name}:"] + [f"\tpushq %{r}" for r in saved] + setup
        post = post + [f"\tpopq %{r}" for r in reversed(saved)]
        for b in bits:
            out += [f"\tmovabsq ${b}, %rcx", f"\tkmovq %rcx, %k{self.masks[b]}"]
        out += [f"L{name}_in:"] * (not self.evex) + pre + ["\t.p2align 6", f"L{name}_turn:"] + body + ["\tdecq %rsi", f"\tjne L{name}_turn"] + post + ["\tvzeroupper", "\tretq", "#@ data", "\t.p2align 6"]
        out += ["\t.quad 0"] * (-len(words) % 8) + [f"\t.quad {hex(k[0])}" for k in reversed(words)] + [f"L{name}_c:"]
        out += [f"\t.quad {', '.join(map(hex, k))}" for k in wide]
        return "\n".join(out) + "\n"
