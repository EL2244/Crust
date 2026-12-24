"""Code that runs once a call (tables, sums before the chain, start and end): every formula line is a call of a routine that lines of one shape share.
The program works in place on memory that its caller gives; it has phases, between which the caller looks up entries or inverts."""
import ast, collections, itertools, random, re
from formulas import *


class Tape:
    def __init__(s, F, name, fixed, phases, given, pool=()):
        """fixed: names at known places, in this order; phases: texts; given: bounds of the fixed names that the caller fills; pool: fixed names that serve as the only temporaries."""
        s.F, s.name, s.fixed, s.phases, s.given, s.W = F, name, fixed, phases, given, 8 * F.W
        s.place = {n: F.scratch + s.W * i for i, n in enumerate(fixed)}; s.end = F.scratch + s.W * len(fixed); s.high = s.end
        s.leaves, s.tails, s.routines, s.products = {}, {}, {}, [0, 0]
        ordered = [spread(t) for t in simpler([lines_of(t) for t in phases], 99 if pool else 4 if F.W == 6 else 9)]; lines = [l for t in ordered for l in t]; last = {}; version = {}
        for i, (d, _, e) in enumerate(lines):           # the last line that reads each value
            for n in names(e): last[n, version.get(n)] = i
            version[d] = i
        top, at, version, free, i, s.blocks = dict.fromkeys(fixed, F.T) | given, dict(s.place), {}, [s.place[n] for n in pool], 0, []; spare = set(free); s.pool = pool
        for k, t in enumerate(ordered):
            s.blocks.append([]); top.update(given); final = {d: i + j for j, (d, _, _) in enumerate(t)}
            for j, (d, how, e) in enumerate(t):
                if j % 36 == 0: b = Block(f"L{name}_p{k}_{j}", 1, 0, 1); s.blocks[-1].append(b)
                used = [n for n in dict.fromkeys(names(e)) if n != "half"]
                if d in s.place and final[d] == i: out = s.place[d]; assert all(at[n] != out for n in used), f"{d} is written over an operand"
                elif len(free) > 6 or pool: out = free.pop(0)
                else: out = s.high; s.high += s.W
                leaf, order, result = s.leaf(e, used, [top[n] for n in used], how == "?" or how == "=" and (F.W == 6 or out < s.end and out not in spare))      # on limbs: carried if it leaves, or if '?' asks
                span = lambda a: range(a, a + s.W, 8)
                b.call(leaf, [("r8", None, out)] + [(r, None, at[n]) for r, n in zip(REGS, order)], [x for n in used for x in span(at[n])], span(out))
                for n in used:
                    if last[n, version.get(n)] == i and (at[n] >= s.end or at[n] in spare): free.append(at[n])
                assert F.W == 6 or out >= s.end or out in spare or result == F.T or result < F.T, f"{d} leaves loose"
                top[d], at[d], version[d] = result, out, i; i += 1
        s.top = top

    def leaf(s, e, used, tops, exact):
        F = s.F; new = dict(zip(used, "abcdef")); tree = ast.parse(e, mode="eval")
        for n in ast.walk(tree):
            if isinstance(n, ast.Name) and n.id in new: n.id = new[n.id]
        shape = ast.unparse(tree); tops = [F.T if t == F.T or t < F.T else F.L if t < F.L else t for t in tops]
        pr = parse(shape)[0] if shape != "half(a)" else []
        bare = shape in ("a * b", "a ** 2")
        if pr:
            if F.W == 9: exact = not bare
            s.products[0] += sum(a != c for _, a, c in pr); s.products[1] += sum(a == c for _, a, c in pr)
        def body(b, tops, base, tail):
            r = inner(b, tops, base, tail)
            if F.W == 9 and not (r.sign > 0 and (r.top == F.L or r.top < F.L)):      # limbs are kept in two classes only
                r = F.lifted(b, r); r = r if r.top == F.L or r.top < F.L else F.tighten(b, r)
            return r
        def inner(b, tops, base, tail):
            env = {n: F.load(b, 0 if base else 256 * i, t, base and base(i)) for i, (n, t) in enumerate(zip("abcdef", tops))}
            if shape == "half(a)": r = F.half(b, env["a"]); return F.tighten(b, r) if exact and F.W == 9 else r
            pr, lin = parse(shape)
            if not pr: return F.linear(b, lin, env, exact)
            pr, lin, negate = F.arrange(pr, lin); forms = {}
            def operand(lf):
                if len(lf) == 1 and 1 in lf.values(): return env[next(iter(lf))]
                return forms.setdefault(tuple(sorted(lf.items())), None) or forms.__setitem__(tuple(sorted(lf.items())), F.linear(b, lf, env)) or forms[tuple(sorted(lf.items()))]
            return F.line(b, [(k, operand(a), operand(c)) for k, a, c in pr], [(k, env[n]) for n, k in lin.items()], negate, exact, tail and (lambda b, *a: F.fused(b, *a, tail)))
        def cost(tops):
            t = Block("trial")
            try: r = body(t, tops, None, None)
            except AssertionError: return None
            F.store(t, r, 3000); t.prune(); return len(t.nodes), r.top if r.top == F.T or r.top < F.T else F.L
        key = (shape, exact, tuple(tops))
        if ("tape", key) not in F.widest:               # operands as loose as costs nothing, so that more lines share a routine
            now = cost(tops)
            if not now and exact: s.products = [c - sum((a == q) == bool(j) for _, a, q in pr) for j, c in enumerate(s.products)]; return s.leaf(e, used, tops, False)      # loose operands: a loose result
            assert now, f"cannot build {e}"
            for i in range(len(tops)):
                c = tops[i] < F.L and cost(tops[:i] + [F.L] + tops[i + 1:])
                if c and c[1] == now[1] and c[0] <= now[0] + (F.W == 9) * (40 if pr and not bare else 10): tops[i] = F.L
            F.widest["tape", key] = (shape, exact, tuple(tops))
        key = F.widest["tape", key]
        if key not in s.leaves:
            name = f"L{s.name}_f{len(s.leaves)}"
            for share in (True, False):
                l = Block(name, 0, 8, F.scratch // 8 - 2, 8); out = l.reg("r8", True); blocks = [l]; made = []
                r = body(l, key[2], lambda i: l.reg(REGS[i], True), s.tail(out, blocks, made) if share else None)
                if not made or r is made[0]: break      # linear steps behind the reduction: this routine has its own
            if len(blocks) == 1: F.store(l, r, 0, out)
            s.leaves[key] = (blocks, r.top); s.routines[name] = blocks
        blocks, top = s.leaves[key]
        for l in blocks: l.weight += 1
        return blocks[0].name, used, top

    def tail(s, out, inside, made):
        F = s.F; order = "r14 r15 rbx rsi rdi rcx rax r8 r9 r10 r11 r12 r13".split()
        def tail(b, what, words, first, rest):
            kinds = tuple(("c", v.c) if v.kind == "c" else ("small",) if v.top < 16 else ("word",) for v in words); key = (what, kinds, first)
            passed = [i for i, k in enumerate(kinds) if k[0] != "c"]; regs = [i for i in passed if (i >= first if first >= 0 else i < -first)]; slots = [i for i in passed if i not in regs]
            if key not in s.tails:
                t = Block(f"L{s.name}_r{len(s.tails)}", 0, 16 + 8 * len(slots), F.scratch // 8 - 10 - len(slots), 8)
                w = [t.const(k[1]) if k[0] == "c" else t.reg(order[regs.index(i)], top=15 if k[0] == "small" else M64) if i in regs else t.mem(8 + 8 * slots.index(i)) for i, k in enumerate(kinds)]
                r = rest(t, w); F.store(t, r, 0, t.mem(0, public=True)); s.tails[key] = (t, r.top)
            t, top = s.tails[key]; b.store(out, 0)
            for j, i in enumerate(slots): b.store(words[i], 8 + 8 * j)
            for j, i in enumerate(regs): b.out(words[i], order[j])
            b.spill += 8 + 8 * len(slots); b.spillmax -= 1 + len(slots); inside.append(t); made.append(F.fresh([Val(b, "t") for _ in range(F.W)], top)); return made[0]
        return tail

    def write(s, path, count=6):
        F, rng = s.F, random.Random(1); words = (s.end - F.scratch) // 8; save, rounds = F.scratch - 16, F.scratch - 8
        p = Program(s.name, s.high, F.scratch, words, words, s.end + 16, rounds); every = [b for t in s.blocks for b in t]
        some = sorted(every, key=lambda b: -len(b.nodes))[:3 if len(every) < 9 else None:max(1, len(every) // 3)][:3]      # the model runs a few stretches only
        p.routines, p.main, p.regions = s.routines, every, [(len(every) / len(some), 0, [b]) for b in some]
        p.write(path, [], 64, 0); vectors = []          # (this also settles the blocks' dependences)
        for i in range(count):
            st = {n: F.sample(rng, s.given.get(n, F.T), i % 3) for n in s.fixed}; a = [w for n in s.fixed for w in st[n]]; z = p.execute(a, [], 1)
            env = {n: F.value(st[n]) % F.p for n in st}
            for t in s.phases: model(F, t, env)
            for j, n in enumerate(s.fixed): got = z[F.W * j:F.W * j + F.W]; assert n in s.pool or F.value(got) % F.p == env[n] and F.within(got, getattr(F, "join", max)(s.top[n], s.given.get(n, F.T))), f"{n} is wrong"
            vectors.append("X " + " ".join(f"{w:x}" for w in a + z))
        text = open(path).read().split("\n"); entry = text.index(f"L {s.name} 1"); o = text[:entry + 1]; o[0] = f"P {s.name} {words} {words} 0 64 {count}"; o[1:1] = vectors
        saved = "rbx rbp r12 r13 r14 r15".split(); fixed = []
        def X(*lines):
            for t in lines: fixed.append(t); o.append(("F", t))
        X(*[f"pushq %{r}" for r in saved], "movq %rsp, %rax", f"leaq {-F.scratch}(%rdi), %rsp", f"movq %rax, {save}(%rsp)", f"movq %rdx, {rounds}(%rsp)", "xorl %ebp, %ebp")
        for k in range(1, len(s.blocks)): X(f"cmpq $" f"{k}, %rdx"); o.append(f"J jz L{s.name}_p{k}")
        for k, t in enumerate(s.blocks):
            o += [f"L L{s.name}_p{k} 0"] + [l for b in t for l in b.text(0xffef)]
            if k + 1 < len(s.blocks): X(f"testq $-64, {rounds}(%rsp)"); o.append(f"J jz L{s.name}_done")
        o.append(f"L L{s.name}_done 0"); X("xorl %eax, %eax", f"movq {save}(%rsp,%rax), %rsp", *[f"popq %{r}" for r in saved[::-1]], "retq")
        with tempfile.TemporaryDirectory() as d:
            open(d + "/a.s", "w").write("\n".join(fixed) + "\n"); subprocess.run(["as", "-o", d + "/a.o", d + "/a.s"], check=True)
            t = subprocess.run(["objdump", "-dw", d + "/a.o"], capture_output=True, text=True).stdout
        code = iter(l.split("\t")[1].replace(" ", "") for l in t.split("\n") if l.count("\t") >= 2)
        open(path, "w").write("\n".join(l if isinstance(l, str) else f"F {next(code)} {l[1]}" for l in o) + "\n")


REGS = "rsi rcx rdi rbx r14 r15".split()


def spread(lines):
    """An order in which a line does not follow at once on the lines that it waits for, where another is ready; long chains first."""
    n, wrote, read, before = len(lines), {}, {}, []
    for i, (d, _, e) in enumerate(lines):
        before.append({wrote[x] for x in names(e) if x in wrote} | set(read.get(d, [])) | ({wrote[d]} if d in wrote else set()))
        for x in names(e): read.setdefault(x, []).append(i)
        wrote[d] = i; read[d] = []
    depth = [1] * n
    for i in reversed(range(n)):
        for j in before[i]: depth[j] = max(depth[j], depth[i] + 1)
    done, out = {}, []
    while len(out) < n:
        ready = [i for i in range(n) if i not in done and all(j in done for j in before[i] - {i})]
        i = min(ready, key=lambda i: (max([0] + [done[j] + 3 - len(out) for j in before[i] - {i}]), -depth[i] if depth[i] > 8 else 0, i)); done[i] = len(out); out.append(i)
    return [lines[i] for i in out]


def simpler(phases, often):
    """Lines of a rare shape become plain products, squares and linear steps, so that there are few routines."""
    def shape(e):
        new = dict(zip([n for n in dict.fromkeys(names(e)) if n != "half"], "abcdef")); return re.sub(r"[A-Za-z]\w*", lambda m: new.get(m[0], m[0]), e)
    seen = collections.Counter(shape(e) for t in phases for _, _, e in t); out = []; fresh = (f"_{i}" for i in itertools.count())
    text = lambda lf: " ".join(f"{'+' if k > 0 else '-'} {abs(k)}*{n}" for n, k in sorted(lf.items(), key=lambda t: -t[1]) if k).lstrip("+ ").replace("1*", "")
    for t in phases:
        out.append([])
        for d, how, e in t:
            pr, lin = parse(e) if not e.startswith("half(") else ([], {})
            if not pr or seen[shape(e)] >= often or shape(e) in ("a*b", "a**2"): out[-1].append((d, how, e)); continue
            def operand(lf, made={}):
                if list(lf.values()) == [1]: return next(iter(lf))
                n = next(fresh); out[-1].append((n, "~", text(lf))); return n
            for k, a, c in pr:
                x = operand(a); n = d if len(pr) == 1 and k == 1 and not lin else next(fresh); out[-1].append((n, "=" if n != d else how, f"{x}**2" if a == c else f"{x}*{operand(c)}")); lin[n] = k
            if n != d: out[-1].append((d, how, text(lin)))
    return out
