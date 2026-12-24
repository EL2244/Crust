"""Formula lines and how they become blocks: in line, or as calls of shared routines."""
import ast, copy
from dag import *


def parse(text):
    """'2*a*(b - c) + d' -> products [(2, {a: 1}, {b: 1, c: -1})], linear {d: 1}."""
    def linear(e):
        if isinstance(e, ast.Name): return {e.id: 1}
        if isinstance(e, ast.UnaryOp): return {k: -v for k, v in linear(e.operand).items()}
        if isinstance(e.op, ast.Mult): return {k: e.left.value * v for k, v in linear(e.right).items()}
        a, b = linear(e.left), linear(e.right); s = 1 if isinstance(e.op, ast.Add) else -1
        return {k: a.get(k, 0) + s * b.get(k, 0) for k in {**a, **b}}
    def factors(e):
        if isinstance(e, ast.BinOp) and isinstance(e.op, ast.Mult): return factors(e.left) + factors(e.right)
        if isinstance(e, ast.BinOp) and isinstance(e.op, ast.Pow): return factors(e.left) * e.right.value
        if isinstance(e, ast.UnaryOp): return [ast.Constant(-1)] + factors(e.operand)
        return [e]
    products, lin = [], {}
    def term(e, sign):
        if isinstance(e, ast.BinOp) and isinstance(e.op, (ast.Add, ast.Sub)):
            term(e.left, sign); term(e.right, sign if isinstance(e.op, ast.Add) else -sign); return
        fs = factors(e)
        for c in [x for x in fs if isinstance(x, ast.Constant)]: sign *= c.value
        fs = [linear(x) for x in fs if not isinstance(x, ast.Constant)]
        if len(fs) == 2: products.append((sign, fs[0], fs[1]))
        else:
            for k, v in fs[0].items(): lin[k] = lin.get(k, 0) + sign * v
    term(ast.parse(text, mode="eval").body, 1)
    return products, lin


def lines_of(text):
    """'x = e' asks for a tight result, 'x ~ e' leaves it loose, 'x ? e' lets the count choose, 'x : e' is not reduced at all."""
    out = []
    for l in text.replace(";", "\n").split("\n"):
        l = l.split("#")[0].strip()
        if l:
            k = min(l.index(c) for c in "=~?:" if c in l); out.append((l[:k].strip(), l[k], l[k + 1:].strip()))
    return out


def model(F, text, env):
    """The lines on residues."""
    inv = pow(F.unit, -1, F.p); f = lambda lf: sum(k * env[n] for n, k in lf.items())
    for dst, _, e in lines_of(text):
        if e.startswith("half("): env[dst] = env[e[5:-1]] * pow(2, -1, F.p) % F.p; continue
        if e.startswith("pick("): u, v = names(e)[1:]; env[dst] = env[v if env["bit"] & 1 else u]; continue
        pr, lin = parse(e); env[dst] = (sum(k * f(a) * f(c) * inv for k, a, c in pr) + f(lin)) % F.p


class Builder:
    """Frame: spills of routines and of blocks without calls from 0, then named elements, then temporaries."""
    def __init__(s, F, name, names, scratch, wide=()):
        s.F, s.name, s.W = F, name, 8 * F.W; s.scratch = scratch; s.leaves = {}; s.uses = {}
        s.place = {n: scratch + s.W * i for i, n in enumerate(names)}; end = scratch + s.W * len(names); end += -end % 16
        s.words = (end - scratch) // 8; s.rows_at, s.count_at, s.inner = end, end + 8, end + 16; s.temps = end + 48
        for n in list(wide) + ["*"]: s.place[n] = s.temps; s.temps += 2 * s.W + 16
        s.high = s.temps
        s.routines = {}; s.consts = {}; s.tails = {}; s.seen = {}; s.before = {}; s.strict = True

    def element(s, b, at, top, base=None):
        e = s.F.load(b, at, top, base); e.place = (base, at); return e

    def block(s, name, text, state, weight, called, keep, rows=None, choice=None):
        """state: name -> bound, at the entry; those in keep are stored.  rows: name -> (offset in the table's row, bound).  Gives the block and the bounds after it."""
        F = s.F; b = Block(name, weight); env = {n: s.element(b, s.place[n], top) for n, top in state.items()}; temp = [s.temps]
        if rows:
            ptr = b.mem(s.rows_at, public=True)
            for n, (off, top) in rows.items(): env[n] = b.mem(off, ptr) if n == "bit" else s.element(b, off, top, ptr)
        for n, v in s.consts.items(): env[n] = F.constant(b, v)
        lines = lines_of(text); forms = {}; alive = list(env.values()); choice = iter(choice or []); last = {d: i for i, (d, _, _) in enumerate(lines)}
        def fresh(n): temp[0] += n; s.high = max(s.high, temp[0]); return temp[0] - n
        def settle(e):
            if getattr(e, "place", None) is None: e.place = (None, fresh(8 * len(e.w))); F.store(b, e, e.place[1])
            return e
        def operand(lf):
            if len(lf) == 1 and 1 in lf.values(): return env[next(iter(lf))]
            key = tuple(sorted((id(env[n]), k) for n, k in lf.items()))
            if key not in forms: forms[key] = F.linear(b, lf, env)
            return forms[key]
        for i, (dst, how, e) in enumerate(lines):
            exact = how == "=" or how == "?" and next(choice); start = len(b.nodes)
            if e.startswith("half("): r = F.half(b, env[e[5:-1]])
            elif e.startswith("pick("): r = F.pick(b, env["bit"], *[env[n] for n in names(e)[1:]])
            else:
                pr, lin = parse(e); way = called(i, dst) if pr and how != ":" or F.lazy == 2 or not F.lazy else None; one = lambda b, *a: s.call(b, *a, settle, weight, called(i, dst) if way is None else way)
                exact = exact or how == ":"; F.calling = way; lazy = F.lazy == 1 or F.lazy == 2 and not F.calling      # 2: but not in calls
                if how == ":" and lazy: r = F.wide(b, [(k, operand(a), operand(c)) for k, a, c in F.arrange(pr, {})[0]])
                elif not pr and not any(getattr(env[n], "wide", 0) for n in lin): r = F.linear(b, lin, env, exact)
                elif not lazy:                        # every product is reduced by itself
                    parts = dict(env)
                    for j, (k, a, c) in enumerate(pr):
                        q, _, negate = F.arrange([(1 if k > 0 else -1, a, c)], {}); parts[j] = F.line(b, [(1, operand(q[0][1]), operand(q[0][2]))], [], negate, True, one); lin[j] = abs(k)
                    r = F.linear(b, lin, parts, exact)
                else:
                    pr, lin, negate = F.arrange(pr, lin)
                    pr = [(k, operand(a), operand(c)) for k, a, c in pr]; lin = [(k, env[n]) for n, k in lin.items()]
                    r = F.line(b, pr, lin, negate, exact, one)
            env[dst] = r; alive.append(r)
            if dst in keep and last[dst] == i: F.store(b, r, s.place[dst]); r = env[dst] = copy.copy(r); r.place = (None, s.place[dst])
            b.unit(start, 1); alive.append(r)
        if b.barrier: b.spill, b.spillmax = temp[0], 90; s.high = max(s.high, temp[0] + 8 * 90)
        else: b.spill, b.spillmax = 0, s.scratch // 8
        return b, {n: env[n].top for n in keep}

    def tail(s, weight, inside):
        """The reduction as a routine of its own: called from a block, or jumped to from a routine (inside: that routine's list of blocks)."""
        F = s.F; order = "r14 r15 rbx rbp rsi rdi rcx rax r8 r9 r10 r11 r12 r13".split()
        if s.strict: order.remove("rbp")
        def tail(b, what, words, first, rest):
            kinds = tuple(("c", v.c) if v.kind == "c" else ("small",) if v.top < 16 else ("word",) for v in words); key = (what, kinds, first)
            passed = [i for i, k in enumerate(kinds) if k[0] != "c"]; regs = [i for i in passed if (i >= first if first >= 0 else i < -first)]; slots = [i for i in passed if i not in regs]
            if key not in s.tails:
                t = Block(f"L{s.name}_r{len(s.tails)}", 0, 8 + 8 * len(slots), s.scratch // 8 - 9, 8)
                w = [t.const(k[1]) if k[0] == "c" else t.reg(order[regs.index(i)], top=15 if k[0] == "small" else M64) if i in regs else t.mem(8 * slots.index(i)) for i, k in enumerate(kinds)]
                r = rest(t, w)
                for v, q in zip(r.w, F.results): t.out(v, q)
                s.tails[key] = (t, r.top); s.routines[t.name] = [t]
            t, top = s.tails[key]; t.weight += weight
            for j, i in enumerate(slots): b.store(words[i], 8 * j)
            if inside is None: return F.fresh(b.call(t.name, [(order[j], words[i], None) for j, i in enumerate(regs)], range(0, 8 * len(slots), 8), range(0, 8 * len(slots), 8), F.results), top)
            for j, i in enumerate(regs): b.out(words[i], order[j])
            b.spill += 8 * len(slots); b.spillmax -= len(slots); inside.append(t); b.passes = order[:len(regs)]; return F.fresh([Val(b, "t") for _ in F.results], top)
        return tail

    def call(s, b, pr, lin, negate, exact, settle, weight, how):
        """how: 0 in line, 1 a routine, 2 a routine with a shared reduction, 3 the same, but in line up to the reduction if no other line has this shape;
        4 in line up to the reduction; 5, 6 the first product of two is made by itself, by a routine or in line, and left unreduced; 7 a routine up to the reduction, which is a second call."""
        F = s.F; els = []
        if not how: return F.fused(b, pr, lin, negate, exact)
        if hasattr(F, "ready"): pr, lin = F.ready(b, pr, lin)
        if how == 4: return F.fused(b, pr, lin, negate, exact, s.tail(weight, None))
        if how in (5, 6):
            assert len(pr) == 2 and not lin
            pr = sorted(([1, F.add(b, c, c) if k == 2 else c, a] for k, a, c in pr), key=lambda t: t[1] is not t[2]); _, a, c = pr[0]; at = s.place["*"]
            if how == 6: e = F.wide(b, [pr[0]]); F.store(b, e, at)
            else:
                key = ("wide", a is c); regs = ["rsi", "rcx"][:1 + (a is not c)]
                if key not in s.leaves:
                    l = Block(f"L{s.name}_f{len(s.leaves)}", 0, 8, s.scratch // 8 - 2, 8); x = [s.element(l, 0, F.L, l.reg(r, True)) for r in regs]
                    e = F.wide(l, [(1, x[0], x[-1])]); F.store(l, e, at); s.leaves[key] = ([l], e.top); s.routines[l.name] = [l]
                (l,), top = s.leaves[key]; l.weight += weight; settle(a); settle(c)
                b.call(l.name, [(r, x.place[0], x.place[1]) for r, x in zip(regs, (a, c))], [k for x in (a, c) if x.place[0] is None for k in range(x.place[1], x.place[1] + s.W, 8)], list(range(at, at + 2 * s.W, 8)) + list(range(0, 48, 8)))
                e = F.load(b, at, top)
            e.place = (None, at); return s.call(b, [tuple(pr[1])], [(1, e)], negate, exact, settle, weight, 2)
        for e in [x for _, a, c in pr for x in (a, c)] + [a for _, a in lin]:
            if not any(e is y for y in els): els.append(e)
        ix = lambda e: next(i for i, y in enumerate(els) if y is e)
        key = (tuple((k, ix(a), ix(c)) for k, a, c in pr), tuple((k, ix(a)) for k, a in lin), negate, exact or not getattr(F, "loose", F.low), tuple(F.cls(e, any(e is a for _, a in lin)) for e in els))
        if key not in F.widest:                         # operands are taken as loose as costs nothing, so that lines share routines
            def cost(tops):
                t = Block("trial"); a = [F.load(t, 256 * i, top) for i, top in enumerate(tops)]
                try: r = F.fused(t, [(k, a[i], a[j]) for k, i, j in key[0]], [(k, a[i]) for k, i in key[1]], negate, exact)
                except AssertionError: return None
                F.store(t, r, 1000); t.prune(); return t.count(), r.top
            tops = list(key[4]); now = cost(tops)
            for i in range(len(tops)):
                if tops[i] < F.L and cost(tops[:i] + [F.L] + tops[i + 1:]) == now: tops[i] = F.L
            F.widest[key] = key[:4] + (tuple(tops),)
        key = F.widest[key] + (how == 1,); s.seen[key] = s.seen.get(key, 0) + 1
        if how == 3 and s.before.get(key, 2) < 2: return F.fused(b, pr, lin, negate, exact, s.tail(weight, None))
        regs = ["*" if getattr(e, "place", 0) == (None, s.place["*"]) else r for r, e in zip("rsi rcx rdi rbx r14 r15".split(), els)]
        reads = [k for e in els if e.place[0] is None for e in [settle(e)] for k in range(e.place[1], e.place[1] + 8 * len(e.w), 8)] if how == 7 and [settle(e) for e in els] else None
        if how == 7:
            l = Block(f"L{s.name}_f{len(s.leaves)}", 0, 8, s.scratch // 8 - 2, 8); blocks = [l]
            a = [s.element(l, 0, top, l.reg(r, True)) if r != "*" else F.load(l, s.place[r], top) for r, top in zip(regs, key[4])]
            r = F.fused(l, [(k, a[i], a[j]) for k, i, j in key[0]], [(k, a[i]) for k, i in key[1]], negate, exact, s.tail(weight, blocks)); assert len(blocks) == 2
            key = key[:2] + ("open",) + key[4:5]
            if key not in s.leaves: s.leaves[key] = ([l], 0); s.routines[l.name] = [l]
            o = s.leaves[key][0][0]; o.weight += weight; low = range(0, 48, 8)
            d = b.call(o.name, [(q, e.place[0], e.place[1]) for q, e in zip(regs, els) if q != "*"], reads, low, l.passes)
            return F.fresh(b.call(blocks[1].name, [(q, v, None) for q, v in zip(l.passes, d)], low, low, F.results), r.top)
        if key not in s.leaves:
            name = f"L{s.name}_f{len(s.leaves)}"; l = Block(name, 0, 8, s.scratch // 8 - 2, 8); blocks = [l]
            a = [s.element(l, 0, top, l.reg(r, True)) if r != "*" else F.load(l, s.place[r], top) for r, top in zip(regs, key[4])]
            r = F.fused(l, [(k, a[i], a[j]) for k, i, j in key[0]], [(k, a[i]) for k, i in key[1]], negate, exact, s.tail(0, blocks) if how > 1 else None)
            if len(blocks) == 1:
                for v, q in zip(r.w, F.results): l.out(v, q)
            s.leaves[key] = (blocks, r.top); s.routines[name] = blocks
        blocks, top = s.leaves[key]
        for l in blocks: l.weight += weight
        for e in els: settle(e)
        return F.fresh(b.call(blocks[0].name, [(r, e.place[0], e.place[1]) for r, e in zip(regs, els) if r != "*"], [k for e in els if e.place[0] is None for k in range(e.place[1], e.place[1] + 8 * len(e.w), 8)], range(0, 48, 8), F.results), top)

    def program(s, main, check):
        p = Program(s.name, s.high + (-s.high % 16), s.scratch, s.words, check, s.rows_at, s.count_at); p.routines, p.main = s.routines, main; return p


def names(e): return [n.id for n in ast.walk(ast.parse(e)) if isinstance(n, ast.Name)]
