"""Finds scripts of chords and tangents for the checker of Check.lean. Nothing here is trusted.

    s = Script(chain, p, n, a, b, inputs, points)     inputs: sample values; points: sample points (affine pairs) by number
    s.given(fact) ...                                 in the order of the list 'given' of the Lean statement
    s.add(i, j), s.double(i), s.lift(i, ..) ...       each returns the number of the new fact
    s.claim(fact); s.text()
The values on the sample tell which variables of the program play which part; the identities are then shown by expansion."""
from functools import reduce
from math import gcd


class E:
    """An expression: ("var", i), ("const", c), ("add" | "sub" | "mul", a, b), ("neg" | "sq", a), ("smul", c, a)."""
    def __init__(s, *t): s.t = t
    def __add__(s, o): return E("add", s, lift(o))
    def __sub__(s, o): return E("sub", s, lift(o))
    def __neg__(s): return E("neg", s)
    def __mul__(s, o): return E("smul", o, s) if isinstance(o, int) else E("sq", s) if s.t == o.t else E("mul", s, o)
    __rmul__ = __mul__
    def __radd__(s, o): return lift(o) + s
    def __rsub__(s, o): return lift(o) - s
    def __pow__(s, n): return E("sq", s) if n == 2 else E("mul", s**(n - 1), s)
    def __eq__(s, o): return isinstance(o, E) and s.t == o.t
    def __hash__(s): return hash(s.t)
    def __repr__(s): return s.lean()

    def lean(s):
        k = s.t[0]
        num = lambda c: str(c) if c >= 0 else f"({c})"
        if k == "var": return f".var {s.t[1]}"
        if k == "const": return f".const {num(s.t[1])}"
        if k == "smul": return f".smul {num(s.t[1])} ({s.t[2].lean()})"
        return f".{k} " + " ".join(f"({x.lean()})" for x in s.t[1:])

    def json(s): return [x.json() if isinstance(x, E) else x for x in s.t]

    def ints(s):
        return ["var const add sub neg smul mul sq".split().index(s.t[0])] + [y for x in s.t[1:] for y in (x.ints() if isinstance(x, E) else [x])]

    def value(s, env, p):
        k, a = s.t[0], s.t[1:]
        if k == "var": return env[a[0]]
        if k == "const": return a[0] % p
        if k == "smul": return a[0] * a[1].value(env, p) % p
        v = [x.value(env, p) for x in a]
        return (v[0] + v[1] if k == "add" else v[0] - v[1] if k == "sub" else v[0] * v[1] if k == "mul" else -v[0] if k == "neg" else v[0]**2) % p

    def rename(s, f):
        return f(s.t[1]) if s.t[0] == "var" else E(*[x.rename(f) if isinstance(x, E) else x for x in s.t])

    def vars(s):
        return {s.t[1]} if s.t[0] == "var" else set().union(*[x.vars() for x in s.t if isinstance(x, E)])


def lift(x): return x if isinstance(x, E) else E("const", x)
def var(i): return E("var", i)
def mul(a, b): return E("mul", a, b)
def cube(e): return mul(E("sq", e), e)
ONE = lift(1)


class Chain:
    """Programs (objects with name, ins, lines, outs) applied to expressions in the variables known so far."""
    def __init__(c, name, doc, n):
        c.name, c.doc, c.n, c.apps, c.outs, c.count = name, doc, n, [], [], n
        c.flat, c.lines = list(range(n)), []        # chain variable to variable of the flat program; its lines

    def __call__(c, f, *args):
        """Returns the results as chain variables; c.at(e) gives an expression of the program's own variables in the flat program."""
        assert len(args) == len(f.ins), f.name
        off = c.n + len(c.lines)
        c.apps.append((f, args))
        c.lines += [a.rename(lambda i: var(c.flat[i])) for a in args] + [e.rename(lambda i: var(off + i)) for e in f.lines]
        c.flat += [off + o for o in f.outs]
        c.count += len(f.outs)
        c.at = lambda e: e.rename(lambda i: var(off + i))
        return [var(c.count - len(f.outs) + i) for i in range(len(f.outs))]

    def out(c, *es):
        c.outs = list(es)
        c.results = [c.n + len(c.lines) + i for i in range(len(es))]
        c.lines += map(c.f, es)

    def f(c, e): return e.rename(lambda i: var(c.flat[i]))

    def lean(c):
        parts = [c.apps[i:i + 32] for i in range(0, len(c.apps), 32)]
        es = lambda l: "[" + ", ".join(e.lean() for e in l) + "]"
        t = "".join(f"def {c.name}.apps{i} : List (Slp × List Expr) := [\n  " + ",\n  ".join(f"({f.name}, {es(a)})" for f, a in p) + "]\n\n"
                    for i, p in enumerate(parts))
        return t + f"/-- {c.doc} -/\ndef {c.name} : Chain :=\n  ⟨{c.n}, " + " ++ ".join(f"{c.name}.apps{i}" for i in range(len(parts))) + f",\n   {es(c.outs)}⟩\n"


def schedule_lins(steps):
    """As schedLins: steps in the form (kind, out, forbid, may_vanish)."""
    regs, nz = [], []
    def expand(l):
        d = {}
        for c, i in l:
            for j, x in regs[i].items():
                d[j] = d.get(j, 0) + c * x
        return d
    for kind, out, forbid, vanish in steps:
        v = {len(regs): 1} if kind == "look" else expand(out)
        nz = ([] if vanish else [v]) + [expand(l) for l in forbid] + nz
        regs.append(v)
    return regs, nz


class Script:
    SMALL = [1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 27, 32]
    wanted = None       # a list: collects the combinations of points that the script needs as given (a trial run; its text is of no use)

    def __init__(s, chain, p, n, a, b, inputs, points):
        s.c, s.p, s.n, s.a, s.b, s.points = chain, p, n, a, b, points
        s.env, s.defs, s.facts, s.cmds, s.ghost, s.more = list(inputs), {}, [], [], [], []
        s.byvalue, s.nzs, s.nze, s.pn, s.frames = {}, {}, {}, {}, {}
        for i, v in enumerate(inputs):
            s.byvalue.setdefault(v, i)
        for e in chain.lines:
            s.define(e)
        s.ratios = [(x * pow(y, -1, p) % p) * t % p for x in s.SMALL for y in s.SMALL if gcd(x, y) == 1 and x * y <= 36 for t in (1, -1)]

    # ---- values and polynomials
    def define(s, e):
        v = len(s.env)
        s.defs[v] = s.poly(e)
        s.env.append(s.val(e))
        if e.t[0] != "var":
            s.byvalue.setdefault(s.env[v], v)
        return var(v)

    def new(s, e):
        s.ghost.append(e)
        return s.define(e)

    def val(s, e): return e.value(s.env, s.p)

    def padd(s, a, b, c=1):
        r = dict(a)
        for m, x in b.items():
            y = (r.get(m, 0) + c * x) % s.p
            if y: r[m] = y
            else: r.pop(m, None)
        return r

    def pmul(s, a, b):
        r = {}
        for m, x in a.items():
            for k, y in b.items():
                t = tuple(sorted(m + k))
                r[t] = (r.get(t, 0) + x * y) % s.p
        return {m: x for m, x in r.items() if x}

    def poly(s, e):
        k, a = e.t[0], e.t[1:]
        if k == "var": return {(a[0],): 1}
        if k == "const": return {(): a[0] % s.p} if a[0] % s.p else {}
        if k == "smul": return s.pmul({(): a[0] % s.p}, s.poly(a[1]))
        v = [s.poly(x) for x in a]
        return s.padd(*v) if k == "add" else s.padd(*v, -1) if k == "sub" else s.padd({}, v[0], -1) if k == "neg" else s.pmul(v[0], v[-1])

    def signed(s, c): return c - s.p if c > s.p // 2 else c

    def expr(s, q):
        terms = [reduce(mul, map(var, m)) * s.signed(c) if m and c != 1 else reduce(mul, map(var, m)) if m else lift(s.signed(c)) for m, c in q.items()]
        return reduce(lambda x, y: x + y, terms) if terms else lift(0)

    def subst(s, q, v):
        r, power = {}, {0: {(): 1}}
        for m, c in q.items():
            k = m.count(v)
            if not k:
                r[m] = (r.get(m, 0) + c) % s.p
                continue
            for i in range(1, k + 1):
                if i not in power:
                    power[i] = s.pmul(power[i - 1], s.defs[v])
            rest = tuple(x for x in m if x != v)
            for t, y in power[k].items():
                t = tuple(sorted(t + rest))
                r[t] = (r.get(t, 0) + c * y) % s.p
        return {m: x for m, x in r.items() if x}

    def hint(s, e, rules=(), cof=(), keep=()):
        """Shows e = 0. rules: (fact, monomial): the zero is used to replace the monomial. cof: (cofactor, fact). keep: not expanded."""
        keep = {v.t[1] for v in keep}
        assert s.val(e) == 0, ("false on the sample", e)
        q, cof, ex = s.poly(e), list(cof), []
        for c, i in cof:
            q = s.padd(q, s.pmul(s.poly(c), s.poly(s.facts[i][1])), -1)
        rules = [(i, tuple(sorted(m)), s.poly(s.facts[i][1])) for i, m in rules]
        found = {}
        while q:
            for i, lead, z in rules:
                again = True
                while again:
                    again = False
                    for m, c in q.items():
                        rest = list(m)
                        if all(x in rest and (rest.remove(x) or True) for x in lead):
                            t = {tuple(rest): c * pow(z[lead], -1, s.p) % s.p}
                            found[i] = s.padd(found.get(i, {}), t)
                            q, again = s.padd(q, s.pmul(t, z), -1), True
                            break
            if not q:
                break
            ms = list(q)
            common = {x: min(m.count(x) for m in ms) for x in set(ms[0])}
            free = {x for m in ms for x in set(m) if m.count(x) > common.get(x, 0) and x in s.defs and x not in keep}
            assert free and len(q) < 4000, ("no proof", e, len(q), s.expr(q) if len(q) < 20 else "")
            ex.append(max(free))
            q = s.subst(q, ex[-1])
        cof += [(s.expr(t), i) for i, t in found.items()]
        if found:
            q = s.poly(e)
            for c, i in cof:
                q = s.padd(q, s.pmul(s.poly(c), s.poly(s.facts[i][1])), -1)
            for v in ex:
                q = s.subst(q, v)
            assert not q, "the rules do not commute with the expansions"
        return [len(cof)] + [y for c, i in cof for y in c.ints() + [i]] + [len(ex)] + ex

    def hints(s, pairs, **k):
        return [len(pairs)] + [y for a, b in pairs for y in s.hint(a - b, **k)]

    def find(s, value, must=True):
        """A small multiple of a variable with this value."""
        for r in s.ratios:
            if value == r:
                return lift(s.signed(r))
            v = s.byvalue.get(value * pow(r, -1, s.p) % s.p)
            if v is not None:
                return var(v) if r == 1 else var(v) * s.signed(r)
        assert not must, "no variable with this value"

    # ---- points
    def ec(s, P, Q):
        if P is None or Q is None: return P or Q
        p = s.p
        if P[0] == Q[0] and (P[1] + Q[1]) % p == 0: return None
        l = ((3 * P[0]**2 + s.a) * pow(2 * P[1], -1, p) if P == Q else (P[1] - Q[1]) * pow(P[0] - Q[0], -1, p)) % p
        x = (l * l - P[0] - Q[0]) % p
        return x, (l * (P[0] - x) - P[1]) % p

    def key(s, l):
        """l = g times the returned combination."""
        l = sorted((i, c) for i, c in l.items() if c)
        g = reduce(gcd, [abs(c) for _, c in l]) * (1 if l[0][1] > 0 else -1)
        return g, tuple((i, c // g) for i, c in l)

    def phint(s, l):
        g, k = s.key(l)
        if k not in s.pn and s.wanted is not None:
            s.wanted.append(dict(k))
            s.given(("pnz", dict(k)))
        i, h = s.pn[k]
        return [i, g // gcd(g, h), h // gcd(g, h)]

    @staticmethod
    def ladd(a, b, c=1): return {i: a.get(i, 0) + c * b.get(i, 0) for i in {**a, **b}}
    @staticmethod
    def lints(l): return [len(l)] + [y for i, c in l.items() for y in (c, i)]

    # ---- facts: ("over", l, f, x, n), ("nz", e), ("zero", e), ("pnz", l); l a dict from point to coefficient
    def given(s, f):
        s.facts.append(f)
        i = len(s.facts) - 1
        if f[0] == "nz":
            s.nzs.setdefault(s.val(f[1]), i)
            s.nze[f[1]] = i
        if f[0] == "pnz":
            g, k = s.key(f[1])
            s.pn.setdefault(k, (i, g))
        return i

    def cmd(s, ints, *facts):
        s.cmds.append(ints)
        return [s.given(f) for f in facts][0]

    def affine(s, i):
        _, _, f, x, n = s.facts[i]
        u = pow(s.val(f), -1, s.p)
        return s.val(x) * u * u % s.p, s.val(n) * u**3 * pow(2, -1, s.p) % s.p

    def nz(s, e, by=None, cof=ONE, cof_=(), **k):
        """A fact whose expression is e. by: (constant, facts); else e is taken apart into factors that are known not to be zero."""
        if e in s.nze:
            return s.nze[e]
        alias = e.t[0] == "var" and [len(m) for m in s.defs.get(e.t[1], {})] == [1]
        if by is None and not alias:
            for r in s.ratios:
                if s.val(e) == r:
                    by = s.signed(r), []
                elif s.val(e) * pow(r, -1, s.p) % s.p in s.nzs:
                    by = s.signed(r), [s.nzs[s.val(e) * pow(r, -1, s.p) % s.p]]
                if by: break
        if by is None:
            q = s.poly(e)
            if e.t[0] == "var":
                q = s.defs.get(e.t[1], {})
            assert len(q) == 1, ("not known to be non-zero", e)
            (m, c), = q.items()
            by = s.signed(c), [s.nz(var(x)) for x in m]
        z = reduce(mul, [s.facts[j][1] for j in by[1]], lift(by[0]))
        i = s.cmd([6] + e.ints() + cof.ints() + [by[0], len(by[1])] + by[1] + s.hint(mul(e, cof) - z, cof=cof_, **k), ("nz", e))
        s.nzs[s.val(e)] = i
        return i

    def zero(s, e, by=(), **k):
        z = reduce(mul, [s.facts[j][1] for j in by], ONE)
        return s.cmd([7] + e.ints() + [1, len(by)] + list(by) + s.hint(mul(e, z), **k), ("zero", e))

    def equation(s, i):
        _, _, f, x, n = s.facts[i]
        return s.cmd([8, i], ("zero", E("sq", n) - 4 * (cube(x) + s.a * mul(E("sq", E("sq", f)), x) + s.b * E("sq", cube(f)))))

    def apart(s, i, j):
        """The difference of the x-coordinates is not zero."""
        (_, l1, f, x1, _), (_, l2, f2, x2, _) = s.facts[i], s.facts[j]
        if s.val(x1 - x2) in s.nzs or s.val(x2 - x1) in s.nzs:
            return s.nzs.get(s.val(x1 - x2), s.nzs.get(s.val(x2 - x1)))
        k = s.nz(f)
        return s.cmd([4, i, j, k] + s.phint(s.ladd(l1, l2, -1)) + s.phint(s.ladd(l1, l2)) + s.hints([(f2, f), (f, f)]), ("nz", x1 - x2))

    def ordinate(s, i):
        _, l, f, _, n = s.facts[i]
        if s.val(n) in s.nzs:
            return s.nz(n)
        return s.cmd([5, i, s.nz(f)] + s.phint(s.ladd(l, l)) + s.hint(f - f), ("nz", n))

    def frame(s, f, t):
        """A variable for f t."""
        if t == ONE:
            return f
        v = s.val(f) * s.val(t) % s.p
        if v not in s.frames:
            s.frames[v] = s.find(v, False) or s.new(mul(f, t))
        return s.frames[v]

    def numer(s, f, x): return 2 * (3 * E("sq", x) + s.a * E("sq", E("sq", f)))

    def guess(s, f, slope, R, among, want=None):
        """(t, M, x, n): variables among the given ones that fit a step of this slope to the point R."""
        p, fv = s.p, s.val(f)
        for v in among:
            for c in (2, -2, 1, -1, 4, -4):
                g = c * s.env[v] * pow(2 * slope, -1, p) % p
                w = R[0] * g * g % p
                x = s.find(w, False) if (w in s.byvalue or p - w in s.byvalue) and (want is None or g == s.val(want)) else None
                n = x is not None and s.find(2 * R[1] * g**3 % p, False)
                t = n and s.find(g * pow(fv, -1, p) % p, False)
                if t:
                    return t, var(v) * c, x, n
        raise AssertionError("no variables fit")

    def add(s, i, j, t=None, M=None, x=None, n=None, f=None, among=None, **k):
        """The sum of the points of two facts; the next fact is the tangent's numerator there."""
        (_, l1, f1, x1, n1), (_, l2, f2, x2, n2) = s.facts[i], s.facts[j]
        s.apart(i, j)
        if M is None:
            P, Q = s.affine(i), s.affine(j)
            t, M, x, n = s.guess(f1, (P[1] - Q[1]) * pow(P[0] - Q[0], -1, s.p) % s.p, s.ec(P, Q), among or range(len(s.env)), f)
        d = s.find(s.val(x1 - x2), False) or x1 - x2
        x = x or (E("sq", M) - 4 * mul(x1 + x2, E("sq", t))) * pow(4, -1, s.p)
        n = n or mul(M, mul(x1, E("sq", t)) - x) - mul(n1, cube(t))
        f = f or s.frame(f1, t)
        kd, kf = s.nz(d), s.nz(f)
        h = s.hints([(f2, f1), (f, mul(f1, t)), (d, x1 - x2), (mul(M, d), mul(n1 - n2, t)), (4 * x, E("sq", M) - 4 * mul(x1 + x2, E("sq", t))),
                     (n, mul(M, mul(x1, E("sq", t)) - x) - mul(n1, cube(t)))], **k)
        return s.cmd([0, i, j, kf, kd] + t.ints() + M.ints() + x.ints() + n.ints() + h, ("over", s.ladd(l1, l2), f, x, n),
                     ("zero", s.numer(f, x) - (2 * mul(x - mul(x1, E("sq", t)), x - mul(x2, E("sq", t))) - mul(M, n))))

    def double(s, i, t, M, x=None, n=None, f=None, **k):
        _, l1, f1, x1, n1 = s.facts[i]
        kd = s.ordinate(i)
        x = x or (E("sq", M) - 8 * mul(x1, E("sq", t))) * pow(4, -1, s.p)
        n = n or mul(M, mul(x1, E("sq", t)) - x) - mul(n1, cube(t))
        f = f or s.frame(f1, t)
        kf = s.nz(f)
        h = s.hints([(f, mul(f1, t)), (n1, n1), (mul(M, n1), mul(s.numer(f1, x1), t)), (4 * x, E("sq", M) - 8 * mul(x1, E("sq", t))),
                     (n, mul(M, mul(x1, E("sq", t)) - x) - mul(n1, cube(t)))], **k)
        return s.cmd([1, i, kf, kd] + t.ints() + M.ints() + x.ints() + n.ints() + h, ("over", s.ladd(l1, l1), f, x, n),
                     ("zero", s.numer(f, x) - (2 * E("sq", x - mul(x1, E("sq", t))) - mul(M, n))))

    def lift(s, i, t=ONE, neg=False, f=None, x=None, n=None, **k):
        _, l, f1, x1, n1 = s.facts[i]
        n1, l = (-n1, s.ladd({}, l, -1)) if neg else (n1, l)
        f = f or s.frame(f1, t)
        x = x or (x1 if t == ONE else s.find(s.val(mul(x1, E("sq", t))), False) or mul(x1, E("sq", t)))
        n = n or (n1 if t == ONE else s.find(s.val(mul(n1, cube(t))), False) or mul(n1, cube(t)))
        return s.cmd([3, i, int(neg)] + s.lints(l) + t.ints() + f.ints() + x.ints() + n.ints() +
                     s.hints([(f, mul(f1, t)), (x, mul(x1, E("sq", t))), (n, mul(n1, cube(t)))], **k), ("over", l, f, x, n))

    def lower(s, i, t, f, x, n, **k):
        _, l, f1, x1, n1 = s.facts[i]
        return s.cmd([2, i, s.nz(t)] + f.ints() + x.ints() + n.ints() +
                     s.hints([(f1, mul(f, t)), (x1, mul(x, E("sq", t))), (n1, mul(n, cube(t)))], **k), ("over", l, f, x, n))

    def text(s):
        rows = [[len(s.ghost)]] + [e.ints() for e in s.ghost] + [[len(s.more)] + s.more, [len(s.cmds)]] + s.cmds
        return "\n".join(" ".join(map(str, r)) for r in rows) + "\n"


def key_script(find):
    """The text for KeyScript.read.  find(None) gives the script that assumes Z != 0; find(nz), for a list of combinations of points, the script that shows Z != 0:
    it gives them as facts after the points and sets wanted to nz if the list is empty."""
    sums, nz = find(None), []
    find(nz)
    return sums + "#\n%d\n" % len(nz) + "".join(" ".join(map(str, Script.lints(l))) + "\n" for l in nz) + "#\n" + find(nz)


def turned(s, goal):
    """The text for KeyScript.read from a finished script s whose last given fact, that goal is not zero, is a premise.  The second script has the same sums; what was shown
    from the premise downwards is shown from combinations of points upwards."""
    p, kinds = s.p, "var const add sub neg smul mul sq".split()

    def ex(t):
        k = kinds[next(t)]
        return E(k, next(t)) if k in ("var", "const") else E(k, next(t), ex(t)) if k == "smul" else E(k, ex(t)) if k in ("neg", "sq") else E(k, ex(t), ex(t))
    hint = lambda t: ([(ex(t), key(next(t))) for _ in range(next(t))], [next(t) for _ in range(next(t))])
    hints = lambda t: [hint(t) for _ in range(next(t))]
    key = lambda i: ("nz", s.facts[i][1]) if s.facts[i][0] == "nz" else i
    at = len(s.facts) - sum(1 + (c[0] < 2) for c in s.cmds)
    points, rules, seen, nz = at - 1, [], set(), {}
    assert s.facts[points] == ("nz", goal)
    # a rule: the facts that it makes, those that it needs, and its integers, where ("@", k) stands for the number of the fact k
    ref = lambda k: [("@", k)]
    hi = lambda h, sign=1: [len(h[0])] + [y for c, k in h[0] for y in (c if sign > 0 else -c).ints() + ref(k)] + [len(h[1])] + h[1]
    rule = lambda made, ints: rules.append((made, {x[1] for x in ints if isinstance(x, tuple) and x[0] == "@"}, ints))

    def factors(e):
        """(c, expressions) with e = c times their product"""
        q = s.poly(e)
        if len(q) == 1:
            (m, c), = q.items()
            return s.signed(c), [var(x) for x in m]
        return (e.t[1] * factors(e.t[2])[0], factors(e.t[2])[1]) if e.t[0] == "smul" else \
            (factors(e.t[1])[0] * factors(e.t[2])[0], factors(e.t[1])[1] + factors(e.t[2])[1]) if e.t[0] == "mul" else \
            (factors(e.t[1])[0]**2, 2 * factors(e.t[1])[1]) if e.t[0] == "sq" else (-factors(e.t[1])[0], factors(e.t[1])[1]) if e.t[0] == "neg" else (1, [e])
    product = lambda c, l: reduce(mul, l, lift(c))

    def both(a, left, b, right, h):
        """a times the product of left is b times that of right, by the hint h."""
        for c, mine, d, other, sign in (a, left, b, right, 1), (b, right, a, left, -1):
            for k, e in enumerate(mine):
                if e not in mine[:k]:
                    rule([("nz", e)], [6] + e.ints() + product(c, mine[:k] + mine[k + 1:]).ints() + [d, len(other)] + [("@", ("nz", z)) for z in other] + hi(h, sign))
        for e in left + right:
            know(e)

    def know(e):
        """The rules that follow from the form of e."""
        todo = [e]
        while todo:
            e = todo.pop()
            if e in seen: continue
            seen.add(e)
            if e.t[0] == "var":
                q = s.defs.get(e.t[1], {})
                if len(q) == 1:
                    (m, c), = q.items()
                    l, h = [var(x) for x in m], ([], [e.t[1]])
                    c = s.signed(c)
                else: continue
            else:
                (c, l), h = factors(e), ([], [])
                if l == [e]: continue
            rule([("nz", e)], [6] + e.ints() + ONE.ints() + [c, len(l)] + [("@", ("nz", z)) for z in l] + hi(h))
            if len(l) == 1:
                rule([("nz", l[0])], [6] + l[0].ints() + lift(c).ints() + [1, 1, ("@", ("nz", e))] + hi(h, -1))
            todo += l

    def apart(l):
        g, k = s.key(l)
        return [("#", k), g, 1]

    def frame(f, f1, t, h):
        c, l = factors(t)
        both(1, [f], c, [f1] + l, h)
    for c in s.cmds:
        t = iter(c[1:])
        if c[0] == 0:
            i, j, k, d = (next(t) for _ in range(4))
            e = [ex(t) for _ in range(4)]
            h = hints(t)
            rule([at, at + 1], [0, *ref(i), *ref(j), *ref(key(k)), *ref(key(d))] + sum((x.ints() for x in e), []) + [len(h)] + sum(map(hi, h), []))
            (_, l1, f, x1, _), (_, l2, _, x2, _) = s.facts[i], s.facts[j]
            rule([("nz", x1 - x2)], [4, *ref(i), *ref(j), ("@", ("nz", f))] + apart(s.ladd(l1, l2, -1)) + apart(s.ladd(l1, l2)) + [1] + hi(h[0]))
            both(1, [s.facts[d][1]], 1, [x1 - x2], h[2])
            frame(s.facts[k][1], f, e[0], h[1])
        elif c[0] == 1:
            i, k, d = (next(t) for _ in range(3))
            e = [ex(t) for _ in range(4)]
            h = hints(t)
            rule([at, at + 1], [1, *ref(i), *ref(key(k)), *ref(key(d))] + sum((x.ints() for x in e), []) + [len(h)] + sum(map(hi, h), []))
            _, l1, f, _, n1 = s.facts[i]
            rule([("nz", n1)], [5, *ref(i), ("@", ("nz", f))] + apart(s.ladd(l1, l1)) + [0, 0])
            both(1, [s.facts[d][1]], 1, [n1], h[1])
            frame(s.facts[k][1], f, e[0], h[0])
        elif c[0] == 2:
            i, k = next(t), next(t)
            e = [ex(t) for _ in range(3)]
            h = hints(t)
            rule([at], [2, *ref(i), *ref(key(k))] + sum((x.ints() for x in e), []) + [len(h)] + sum(map(hi, h), []))
            both(1, [s.facts[i][2]], 1, [e[0], s.facts[k][1]], h[0])
        elif c[0] == 3:
            i, neg = next(t), next(t)
            l = [next(t) for _ in range(2 * next(t))]
            e = [ex(t) for _ in range(4)]
            h = hints(t)
            rule([at], [3, *ref(i), neg, len(l) // 2] + l + sum((x.ints() for x in e), []) + [len(h)] + sum(map(hi, h), []))
            frame(e[1], s.facts[i][2], e[0], h[0])
        elif c[0] == 6:
            e, cof, a = ex(t), ex(t), next(t)
            by = [s.facts[next(t)][1] for _ in range(next(t))]
            b, l = factors(cof)
            both(b, [e] + l, a, by, hint(t))
        elif c[0] == 7:
            e, a = ex(t), next(t)
            by = [key(next(t)) for _ in range(next(t))]
            rule([at], [7] + e.ints() + [a, len(by)] + [("@", k) for k in by] + hi(hint(t)))
        else:
            assert c[0] == 8
            rule([at], [8, *ref(c[1])])
        at += 1 + (c[0] < 2)
    by, waits, left, todo = {i: None for i in range(points)}, {}, [], []
    for n, (made, needs, _) in enumerate(rules):
        needs -= set(by)
        left.append(len(needs))
        for k in needs: waits.setdefault(k, []).append(n)
        if not needs: todo.append(n)
    order = []
    while todo:
        n = todo.pop(0)
        if all(k in by for k in rules[n][0]): continue
        order.append(n)
        for k in rules[n][0]:
            if k not in by:
                by[k] = n
                for w in waits.get(k, ()):
                    left[w] -= 1
                    if not left[w]: todo.append(w)
    if ("nz", goal) not in by:
        first = next(r for r in rules if isinstance(r[0][0], int) and r[0][0] not in by)
        raise AssertionError(("stuck", first[0], [k for k in first[1] if k not in by]))
    used, todo = set(), [("nz", goal)]
    while todo:
        n = by[todo.pop()]
        if n is not None and n not in used:
            used.add(n)
            todo += rules[n][1]
    order = [n for n in order if n in used]
    for n in order:
        for x in rules[n][2]:
            if isinstance(x, tuple) and x[0] == "#": nz.setdefault(x[1], points + len(nz))
    place, at, out = {i: i for i in range(points)}, points + len(nz), []
    for n in order:
        out.append([(place[x[1]] if x[0] == "@" else nz[x[1]]) if isinstance(x, tuple) else x for x in rules[n][2]])
        for k in rules[n][0]:
            place[k] = at
            at += 1
    rows = [[len(s.ghost)]] + [e.ints() for e in s.ghost] + [[0], [len(out)]] + out
    return s.text() + "#\n%d\n" % len(nz) + "".join(" ".join(map(str, Script.lints(dict(k)))) + "\n" for k in nz) + "#\n" + "\n".join(" ".join(map(str, r)) for r in rows) + "\n"
