"""Blocks of words in single-assignment form, with carry chains; an interpreter; the text that anneal.c reads."""
import subprocess, tempfile
M64 = (1 << 64) - 1
REG = "rax rcx rdx rbx rsp rbp rsi rdi r8 r9 r10 r11 r12 r13 r14 r15".split()
CF, OF, ONE = 0, 1, "one"
ROLES = {}


def piece(f):
    """Marks what a method of a field adds to a block as one piece."""
    def g(s, b, *a, **k):
        start = len(b.nodes); r = f(s, b, *a, **k); b.unit(start, 0); return r
    return g


class Val:
    def __init__(s, b, kind, top=M64, **kw):
        s.kind, s.top, s.id, s.users = kind, top, len(b.vals), []
        s.__dict__.update(kw); b.vals.append(s)
    def zero(s): return s.kind == "c" and s.c == 0


class Flag:
    def __init__(s, b, want): s.id, s.want, s.node = len(b.flags), want, None; b.flags.append(s)


class Node:
    def __init__(s, b, op, d, src, **kw):
        s.op, s.d, s.s, s.id = op, d, src, len(b.nodes)
        s.cin = s.cout = s.group = s.base = s.sym = None; s.zout = s.imm = s.disp = s.alt = 0; s.scale = 1; s.after = set()
        s.__dict__.update(kw); b.nodes.append(s)
        for v in src:
            if v is not None: v.users.append(s)
        if s.cout: s.cout.node = s


class Block:
    """bias: 8 inside a called routine.  Memory words are named (base, displacement); base None is the frame."""
    def __init__(s, name, weight=1, spill=0, spillmax=150, bias=0):
        s.name, s.weight, s.spill, s.spillmax, s.bias = name, weight, spill, spillmax, bias
        s.vals, s.nodes, s.flags, s.wires, s.groups, s.outs = [], [], [], [], [], []
        s.units = []; s.at, s.consts, s.writer, s.homed, s.barrier = {}, {}, {}, {}, []

    def unit(s, start, level):
        """The nodes made since 'start' are one piece of work, a row (level 0) or a line (1); pieces of one shape can be changed together."""
        s.units.append((level, s.nodes[start:]))
    def const(s, c):
        c &= M64
        if c not in s.consts: s.consts[c] = Val(s, "c", c, c=c)
        return s.consts[c]
    def lift(s, x): return s.const(x) if isinstance(x, int) else x
    def reg(s, r, public=False, top=M64): return Val(s, "r", top, reg=REG.index(r), public=public)
    def new(s, top=M64): return Val(s, "t", min(top, M64))

    def mem(s, disp, base=None, public=False, top=M64):
        """The word that lies there now."""
        k = (base, disp)
        if k not in s.at:
            s.at[k] = Val(s, "m", top, base=base, disp=disp, public=public, first=s.writer.get(k)); s.homed.setdefault(k, []).append(s.at[k])
        return s.at[k]
    def overwrite(s, n, k):
        n.kills = getattr(n, "kills", []) + s.homed.pop(k, [])
        if k in s.writer: n.after.add(s.writer[k])
        n.after |= set(s.barrier_reads(k)); s.writer[k] = n; s.at.pop(k, None)
    def barrier_reads(s, k): return [c for c in s.barrier if k in c.reads]
    def store(s, v, disp, base=None):
        v = s.lift(v); n = Node(s, "store", [], [v], base=base, disp=disp); k = (base, disp); s.overwrite(n, k)
        if base is None and v.kind == "t": s.at[k] = v; s.homed.setdefault(k, []).append(v)
    def call(s, routine, args, reads, writes, results=()):
        """args: (register, value or None for rsp, offset or None for the value itself); reads, writes: frame displacements."""
        d = [s.new() for _ in results]
        n = Node(s, "call", d, [a[1] for a in args], sym=routine, args=args, results=list(results), reads={(None, r) for r in reads})
        for r in reads:
            if (None, r) in s.writer: n.after.add(s.writer[None, r])
        for w in writes: s.overwrite(n, (None, w))
        n.after.discard(n); s.barrier.append(n)
        return d

    def op(s, op, *src, top=M64, **kw):
        d = s.new(top); Node(s, op, [d], [s.lift(x) if x is not None else None for x in src], **kw); return d
    def mul(s, a, b, side=0, signed=False):
        a, b = s.lift(a), s.lift(b); t = a.top * b.top
        lo, hi = s.new(t), s.new(M64 if signed else t >> 64)
        Node(s, "smul" if signed else "mul", [lo, hi], [a, b], alt=side); return lo, hi
    def add(s, a, b, cin=None, out=False, flag=None, sub=False, zero=False, alt=0):
        """a + b + cin (or a - b - cin); out: gives the carry too; zero: no carry leaves, which the interpreter checks."""
        a, b = s.lift(a), s.lift(b)
        if cin is None and not out:
            if b.zero(): return a
            if a.zero() and not sub: return b
        t = a.top if sub and zero else M64 if sub else a.top + b.top + (cin is not None)
        f = Flag(s, cin.want if isinstance(cin, Flag) else flag or CF) if out else None
        d = s.new(t); Node(s, "sub" if sub else "add", [d], [a, b], cin=cin, cout=f, zout=int(zero or (not sub and t <= M64 and not out)), alt=alt)
        return (d, f) if out else d
    def sub(s, a, b, cin=None, out=False, zero=False): return s.add(a, b, cin, out, None, True, zero)
    def chain(s, xs, ys, cin=None, sub=False, end="carry", flag=None):
        """Words xs + ys (or minus); end: 'carry' gives the flag, 'zero' claims that there is none, 'drop' wraps."""
        out, c = [], cin
        for i, (x, y) in enumerate(zip(xs, ys)):
            last = i == len(xs) - 1
            if last and end != "carry": out.append(s.add(x, y, c, False, flag, sub, end == "zero")); c = None
            elif c is None and s.lift(y).zero(): out.append(s.lift(x))
            elif c is None and s.lift(x).zero() and not sub: out.append(s.lift(y))
            else: w, c = s.add(x, y, c, True, flag, sub); out.append(w)
        return (out, c) if end == "carry" else out
    def word(s, c, plus=0, top=None):
        """plus + the carry c, a small word."""
        return s.lift(plus) if c is None else s.add(plus, 0, c, zero=True) if not isinstance(plus, int) or plus >= 0 else s.add(0, plus, c)
    def mask(s, c, keep=False):
        f = Flag(s, CF) if keep else None
        d = s.op("mask", cin=c, cout=f); return (d, f) if keep else d
    def fixup(s, c, w, k):
        """w + k if the carry c is set, by code out of line: for public values, where it almost never is."""
        d = [s.new() for _ in w]; Node(s, "fixup", d, [s.lift(x) for x in w] + [s.const(x) for x in k], cin=c); return d
    def bit(s, v):
        f = Flag(s, CF); Node(s, "bt", [], [v], cout=f, imm=0); return f
    def invert(s, c):
        f = Flag(s, CF); Node(s, "cmc", [], [], cin=c, cout=f); return f
    def three(s, x, y, z, cp, cq, order=4):
        """x + y + z on two carry chains, associated as the search likes.  Gives the word and both carries."""
        mid, fp = s.add(x, y, cp, True, CF, alt=1 if cp else 2); p = s.nodes[-1]
        out, fq = s.add(mid, z, cq, True, OF); q = s.nodes[-1]
        s.wire(p, q, [s.lift(x), s.lift(y), s.lift(z)], mid, out, order)
        return out, fp, fq
    def wire(s, p, q, ins, mid, out, order):
        s.wires.append((p, q, ins, mid, out, order))
        for v in ins: v.users += [p, q]
    def shl(s, a, n): return s.op("shl", a, imm=n, top=a.top << n)
    def shr(s, a, n): return s.op("hi32", a, top=a.top >> 32) if n == 32 else s.op("shr", a, imm=n, top=a.top >> n)
    def lea(s, a, b, k=1, imm=0): return s.op("lea", a, b, scale=k, imm=imm, top=(a.top if a else 0) + k * b.top + imm if imm >= 0 else M64)
    def group(s):
        g = dict(id=len(s.groups), lo=s.new(), hi=s.new(), nodes=[], top=0); s.groups.append(g); return g
    def acc(s, g, lo, hi, sign=1):
        g["nodes"].append(Node(s, "acc", [], [s.lift(lo), s.lift(hi)], group=g, imm=sign))
    def out(s, v, r): s.outs.append((s.lift(v), REG.index(r)))

    def count(s): return len(s.nodes) + sum(n.op == "acc" for n in s.nodes) - 2 * len({n.group["id"] for n in s.nodes if n.group})
    def prune(s):
        """Drops what nothing reads."""
        live = {id(v) for v, _ in s.outs}; flags = set(); keep = []
        for n in reversed(s.nodes):
            g = n.group
            if n.op in ("store", "call") or any(id(d) in live for d in n.d) or id(n.cout) in flags or (g and (id(g["lo"]) in live or id(g["hi"]) in live)):
                keep.append(n); live |= {id(v) for v in n.s if v is not None}
                if n.base is not None: live.add(id(n.base))
                for v in n.s:
                    if v is not None and v.kind == "m" and v.base is not None: live.add(id(v.base))
                if isinstance(n.cin, Flag): flags.add(id(n.cin))
                if n.cout is not None and id(n.cout) not in flags: n.cout = None
            else: n.dead = True
        s.nodes = keep[::-1]
        for i, n in enumerate(s.nodes): n.id = i
        s.wires = [w for w in s.wires if not hasattr(w[0], "dead") and not hasattr(w[1], "dead")]

    def text(s, avail):
        s.prune()
        for i, n in enumerate(s.nodes): n.id = i
        for g in s.groups:
            for v in (g["lo"], g["hi"]):
                for u in v.users: u.after |= set(g["nodes"])
        for n in s.nodes:
            for v in getattr(n, "kills", []):
                for u in v.users:
                    if u is not n and not hasattr(u, "dead"):
                        assert u.id < n.id, f"{s.name}: a word is overwritten before its last use"
                        n.after.add(u)
            for v in n.s:
                if v is not None and v.kind == "m" and v.first is not None: n.after.add(v.first)
        for p, q, ins, _, _, _ in s.wires:
            for v in ins:
                if v.kind == "m" and v.first is not None: p.after.add(v.first); q.after.add(v.first)
        root = {}
        def find(f):
            while root.setdefault(f, f) != f: f = root[f]
            return f
        for n in s.nodes:
            if isinstance(n.cin, Flag) and n.cout: root[find(n.cout.id)] = find(n.cin.id)
        chains, stiff, want = {}, set(), {}
        for n in s.nodes:
            f = n.cin if isinstance(n.cin, Flag) else n.cout
            n.chain = chains.setdefault(find(f.id), len(chains)) if f else -1
            if f:
                want.setdefault(n.chain, f.want)
                if n.op != "add" or n.cin == ONE: stiff.add(n.chain)
        o = [f"B {s.name} {len(s.nodes)} {len(s.vals)} {len(s.flags)} {len(chains)} {len(s.wires)} {len(s.groups)} {s.spill} {s.spillmax} {avail} {s.weight} {len(s.outs)} " + " ".join(f"{v.id} {r}" for v, r in s.outs)]
        for v in s.vals:
            o.append(v.kind + {"m": lambda: f" {-1 if v.base is None else v.base.id} {v.disp + (s.bias if v.base is None else 0)} {int(v.public)}", "r": lambda: f" {v.reg} {int(v.public)}", "c": lambda: f" {v.c:x}", "t": lambda: ""}[v.kind]())
        vid = lambda v: -1 if v is None else v.id
        for n in s.nodes:
            if n.op == "call":
                d = " ".join(f"{v.id} {REG.index(r)}" for v, r in zip(n.d, n.results)); a = " ".join(f"{vid(v)} {REG.index(r)} {'v' if off is None else off}" for r, v, off in n.args)
            else: d, a = " ".join(str(v.id) for v in n.d), " ".join(str(vid(v)) for v in n.s)
            cin = -1 if n.cin is None else -2 if n.cin == ONE else n.cin.id
            after = sorted(x.id for x in n.after if not hasattr(x, "dead"))
            disp = n.disp + (s.bias if n.op == "store" and n.base is None else 0)
            o.append(f"{n.op} {len(n.d)} {d} {len(n.s)} {a} {cin} {vid(n.cout)} {n.zout} {n.chain} {n.group['id'] if n.group else -1} {n.imm} {n.scale} {vid(n.base)} {disp} {n.alt} {n.sym or '-'} {len(after)} " + " ".join(map(str, after)))
        o.append(" ".join(f"{int(c not in stiff)} {CF if c in stiff else want[c]}" for c in range(len(chains))))
        o.append(" ".join(f"{p.id} {q.id} {i[0].id} {i[1].id} {i[2].id} {m.id} {w.id} {k}" for p, q, i, m, w, k in s.wires))
        o.append(" ".join(f"{g['lo'].id} {g['hi'].id}" for g in s.groups))
        role = [[-1] * len(s.nodes), [-1] * len(s.nodes)]
        for level, nodes in s.units:
            nodes = [n for n in nodes if not hasattr(n, "dead")]; shape = tuple((n.op, n.cin is None, n.cout is None) for n in nodes)
            for i, n in enumerate(nodes):
                if role[level][n.id] < 0: role[level][n.id] = ROLES.setdefault((level, shape, i), len(ROLES))
        o += [" ".join(map(str, r)) for r in role]
        return o

    def run(s, mach):
        """Executes the block on mach: regs, mem (by address), rsp of the frame."""
        val, fl = {}, {}
        def get(v):
            if v.kind == "c": return v.c
            if v.kind == "r": return val.setdefault(v.id, mach.entry[v.reg])
            if v.kind == "m" and v.id not in val: val[v.id] = mach.mem[(mach.rsp if v.base is None else get(v.base)) + v.disp]
            return val[v.id]
        mach.entry = dict(mach.regs); sg = lambda x: x - (x >> 63 << 64)
        for n in s.nodes:
            x = [None if v is None else get(v) for v in n.s]; c = 1 if n.cin == ONE else fl[n.cin.id] if n.cin else 0; op, k = n.op, n.imm; r = None
            if op in ("mul", "smul"):
                t = (x[0] * x[1] if op == "mul" else sg(x[0]) * sg(x[1])) & (1 << 128) - 1; val[n.d[0].id], val[n.d[1].id] = t & M64, t >> 64
            elif op in ("add", "sub"):
                t = x[0] + x[1] + c if op == "add" else x[0] - x[1] - c; r = t & M64; out = int(t != r)
                assert not (n.zout and out), f"{s.name}: node {n.id}: a carry that was said to be 0"
                if n.cout: fl[n.cout.id] = out
            elif op == "mask":
                r = -c & M64
                if n.cout: fl[n.cout.id] = c
            elif op == "neg":
                r = -x[0] & M64
                if n.cout: fl[n.cout.id] = int(x[0] != 0)
            elif op == "cmc": fl[n.cout.id] = 1 - c
            elif op == "fixup":
                h = len(n.d); t = (sum(v << 64 * i for i, v in enumerate(x[:h])) + c * sum(v << 64 * i for i, v in enumerate(x[h:]))) % (1 << 64 * h)
                for i, d in enumerate(n.d): val[d.id] = t >> 64 * i & M64
            elif op == "bt": fl[n.cout.id] = x[0] >> k & 1
            elif op == "store": mach.mem[(mach.rsp if n.base is None else get(n.base)) + n.disp] = x[0]
            elif op == "acc":
                g = n.group; t = ((val.get(g["lo"].id, 0) | val.get(g["hi"].id, 0) << 64) + k * (x[0] | x[1] << 64)) & (1 << 128) - 1; val[g["lo"].id], val[g["hi"].id] = t & M64, t >> 64
            elif op == "call":
                for (reg, v, off), w in zip(n.args, x): mach.regs[REG.index(reg)] = w if off is None else (mach.rsp if v is None else w) + off
                mach.call(n.sym)
                for d, reg in zip(n.d, n.results): val[d.id] = mach.regs[REG.index(reg)]
            else:
                r = {"imul": lambda: x[0] * x[1], "shl": lambda: x[0] << k, "shr": lambda: x[0] >> k, "sar": lambda: sg(x[0]) >> k, "rorx": lambda: x[0] >> k | x[0] << 64 - k,
                     "lo32": lambda: x[0] & 0xffffffff, "hi32": lambda: x[0] >> 32, "shld": lambda: x[0] << k | x[1] >> 64 - k, "shrd": lambda: x[0] >> k | x[1] << 64 - k,
                     "and": lambda: x[0] & x[1], "andn": lambda: ~x[0] & x[1], "xor": lambda: x[0] ^ x[1], "or": lambda: x[0] | x[1], "not": lambda: ~x[0],
                     "lea": lambda: (x[0] or 0) + n.scale * x[1] + k, "bzhi": lambda: x[0] & (1 << x[1]) - 1, "shlx": lambda: x[0] << x[1], "shrx": lambda: x[0] >> x[1], "sarx": lambda: sg(x[0]) >> x[1],
                     "cmovc": lambda: x[1] if c else x[0], "cmovnc": lambda: x[0] if c else x[1], "copy": lambda: x[0]}[op]() & M64
            if r is not None:
                val[n.d[0].id] = r; assert r <= n.d[0].top, f"{s.name}: node {n.id} ({op}) above its bound"
        for v, r in s.outs: mach.regs[r] = get(v)


class Program:
    """entry(state, rows, rounds): copies the state into the frame, runs main, copies it back.  main is a list of blocks and ('loop', ...) items."""
    def __init__(s, name, frame, state_at, words, check, rows_at, count_at):
        s.__dict__.update(name=name, frame=frame, state_at=state_at, words=words, check=check, rows_at=rows_at, count_at=count_at)
        s.routines, s.main, s.labels = {}, [], 0

    def execute(s, state, rows, rounds):
        m = type("M", (), {})(); m.regs, m.mem, m.rsp = {r: 0 for r in range(16)}, {}, 1 << 20
        def call(name):
            for b in s.routines[name]: b.run(m)
        m.call = call
        for i, w in enumerate(state): m.mem[m.rsp + s.state_at + 8 * i] = w
        for i, w in enumerate(rows): m.mem[(1 << 24) + 8 * i] = w
        m.mem[m.rsp + s.rows_at] = 1 << 24
        def go(items):
            for it in items:
                if isinstance(it, Block): it.run(m)
                elif it[0] == "advance": m.mem[m.rsp + s.rows_at] += it[1]
                elif it[0] == "rounds":
                    for _ in range(rounds): go(it[1])
                elif it[0] == "repeat":                 # ("repeat", count, slot, first part, second part): the first turn skips the first part
                    for i in range(it[1]): go(it[3] if i else []); go(it[4])
        go(s.main)
        return [m.mem[m.rsp + s.state_at + 8 * i] for i in range(s.words)]

    def write(s, path, vectors, rounds, nrows):
        fixed, o = [], []
        F = lambda t: (fixed.append(t), o.append(("F", t)))
        avail = 0xffff & ~(1 << 4)
        done = set()
        for name, blocks in sorted(s.routines.items(), key=lambda r: (-len(r[1]), -r[1][0].weight)):      # a shared end stands behind its most frequent user
            if id(blocks[0]) in done: continue
            o += ["A 64 0 64"]
            for b in blocks:
                if id(b) in done: o.append(f"J jmp {b.name}"); break
                done.add(id(b)); o += [f"L {b.name} 0"] + b.text(avail)
            else: F("retq")
        saved = "rbx rbp r12 r13 r14 r15 rdi".split()
        o += ["A 64 0 0", f"L {s.name} 1"]
        for r in saved: F(f"pushq %{r}")
        F(f"subq $" f"{s.frame}, %rsp"); F(f"movq %rsi, {s.rows_at}(%rsp)"); F(f"movq %rdx, {s.count_at}(%rsp)"); F("xorl %ebp, %ebp")
        for i in range(0, 8 * s.words, 16): F(f"movdqu {i}(%rdi), %xmm0"); F(f"movdqu %xmm0, {s.state_at + i}(%rsp)")
        def go(items):
            for it in items:
                if isinstance(it, Block): o.extend(it.text(avail))
                elif it[0] == "advance": F(f"addq $" f"{it[1]}, {s.rows_at}(%rsp)")
                elif it[0] == "rounds":
                    s.labels += 1; l = f"L{s.name}_{s.labels}"; o.extend(["A 32 0 1", f"L {l} 0"]); go(it[1]); F(f"decq {s.count_at}(%rsp)"); o.append(f"J jnz {l}")
                else:
                    s.labels += 2; a, b = f"L{s.name}_{s.labels - 1}", f"L{s.name}_{s.labels}"; F(f"movq $" f"{it[1]}, {it[2]}(%rsp)")
                    if it[3]: o.append(f"J jmp {b}")
                    o.extend(["A 64 0 64" if it[3] else "A 32 0 1", f"L {a} 0"]); go(it[3])
                    if it[3]: o.append(f"L {b} 0")
                    go(it[4]); F(f"decq {it[2]}(%rsp)"); o.append(f"J jnz {a}")
        go(s.main)
        F("xorl %edi, %edi"); F(f"movq {s.frame}(%rsp,%rdi), %rdi")
        for i in range(0, 8 * s.words, 16): F(f"movdqu {s.state_at + i}(%rsp), %xmm0"); F(f"movdqu %xmm0, {i}(%rdi)")
        F(f"addq $" f"{s.frame + 8}, %rsp")
        for r in saved[-2::-1]: F(f"popq %{r}")
        F("retq")
        with tempfile.TemporaryDirectory() as d:
            open(d + "/a.s", "w").write("\n".join(fixed) + "\n"); subprocess.run(["as", "-o", d + "/a.o", d + "/a.s"], check=True)
            t = subprocess.run(["objdump", "-dw", d + "/a.o"], capture_output=True, text=True).stdout
        code = iter(l.split("\t")[1].replace(" ", "") for l in t.split("\n") if l.count("\t") >= 2)
        head = [f"P {s.name} {s.words} {s.check} {nrows} {rounds} {len(vectors)}"]
        head += [f"R {w} {skip} {len(bs)} " + " ".join(b.name for b in bs) for w, skip, bs in s.regions]
        head += ["X " + " ".join(f"{w:x}" for w in list(a) + list(r) + list(z)[:s.check]) for a, r, z in vectors]
        open(path, "w").write("\n".join(head + [l if isinstance(l, str) else f"F {next(code)} {l[1]}" for l in o]) + "\n")
