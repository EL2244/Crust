"""Several lines of a formula as one routine, in which each reduction stands beside another multiplication.

    x = a*b + 2*c - d      a sum of products and elements, reduced once (T)        x = half(a)
    x ~ a + b              a linear step that may give any six words (L)           E := a*b      kept wide
The classes of values and the size of every sum are tracked; a line that does not fit stops the generator.
"""
import ast, os, re
from words384 import C, zero

T, L, WIDE, OFFSET = "T", "L", "wide", "offset"
H = (2**384 - C.p - 1) // 2
MOST = {T: C.p, L: 2**384 - 1}


def parse(text):
    """'2*a*(b - c) + d' -> products [(2, {a: 1}, {b: 1, c: -1})], linear {d: 1}."""
    def linear(e):
        if isinstance(e, ast.Name):
            return {e.id: 1}
        if isinstance(e, ast.UnaryOp):
            return {k: -v for k, v in linear(e.operand).items()}
        if isinstance(e.op, ast.Mult):
            return {k: e.left.value * v for k, v in linear(e.right).items()}
        a, b = linear(e.left), linear(e.right)
        s = 1 if isinstance(e.op, ast.Add) else -1
        return {k: a.get(k, 0) + s * b.get(k, 0) for k in {**a, **b}}

    def factors(e):
        if isinstance(e, ast.BinOp) and isinstance(e.op, ast.Mult):
            return factors(e.left) + factors(e.right)
        if isinstance(e, ast.BinOp) and isinstance(e.op, ast.Pow):
            return factors(e.left) * e.right.value
        if isinstance(e, ast.UnaryOp):
            return [ast.Constant(-1)] + factors(e.operand)
        return [e]

    products, lin = [], {}

    def term(e, sign):
        if isinstance(e, ast.BinOp) and isinstance(e.op, (ast.Add, ast.Sub)):
            term(e.left, sign)
            term(e.right, sign if isinstance(e.op, ast.Add) else -sign)
            return
        fs = factors(e)
        for c in [x for x in fs if isinstance(x, ast.Constant)]:
            sign *= c.value
        fs = [linear(x) for x in fs if not isinstance(x, ast.Constant)]
        if len(fs) == 2:
            products.append((sign, fs[0], fs[1]))
        else:
            (form,) = fs
            for k, v in form.items():
                lin[k] = lin.get(k, 0) + sign * v
    term(ast.parse(text, mode="eval").body, 1)
    return products, lin


class Value:
    def __init__(self, words, cls, task, most=None):
        self.words, self.cls, self.task, self.most = words, cls, task, most or MOST.get(cls)


class Routine:
    """places: name -> (view, class); a wide value has a view of twelve words and a bound below 2^768.  What is assigned to such a name is stored there at the end.
    The name "rare" gives a view of the word that counts rare carries (Words.rare)."""
    def __init__(self, f, o, places):
        self.f, self.o, self.places, self.env, self.new = f, o, places, {}, {}
        self.tasks, self.needs, self.kind = [], {}, {}

    def get(self, name):
        if name not in self.env:
            view, cls = self.places[name]
            self.env[name] = Value(view.load(), WIDE, None, 2**768 - 1) if cls == WIDE else Value(self.o.known(view), cls, None)
        return self.env[name]

    def task(self, name, kind, values):
        if name not in self.needs:
            self.tasks.append(name); self.needs[name], self.kind[name] = set(), kind
        self.needs[name] |= {v.task for v in values if v.task and v.task != name}
        return self.o.task(name)

    def linear(self, form, name, loose=True):
        """A linear form as one element."""
        if list(form.values()) == [1]:
            return self.get(*form)
        o, parts = self.o, [(1 if k > 0 else -1, self.get(v)) for v, k in form.items() for _ in range(abs(k))]
        parts.sort(key=lambda t: (-t[0], t[1].cls == T))
        with self.task(name, "linear", [v for _, v in parts]):
            (s, first), rest = parts[0], parts[1:]
            assert all(v.cls == T for _, v in rest) and (s > 0 or first.cls == T), f"{name}: {form}"
            w, cls = (first.words, first.cls) if s > 0 else (o.negative(first.words), T)
            rest.sort(key=lambda t: t[0])
            for s, v in rest:
                if s < 0:
                    w = o.minus(w, v.words)
                elif loose or cls == L:
                    w, cls = o.plus(w, v.words), L
                else:
                    w = o.plus_exact(w, v.words)
            return Value(o.keep(w), cls, name)

    def special(self, op, args, name):
        """half; and for y-coordinates of tables, stored as v = y + H with 2 H = delta - 1, so that the complement of v stands for -y."""
        o = self.o
        assert all(a.cls == (T if op == "half" else OFFSET) for a in args)
        with self.task(name, "linear", args):
            w = [a.words for a in args]
            if op == "sumh":                              # v + v' + 1 = y + y' + delta
                s, c = o.add(*w, 1)
                w = o.sub(s, o.delta_where(c, True))[0]
            else:
                w = o.half(*w) if op == "half" else o.minus(*w) if op == "difh" else o.sub(*w, C.words(H))[0]
            return Value(o.keep(w), T, name)

    def line(self, text, n):
        o, f = self.o, self.f
        sep = ":=" if ":=" in text else "=" if "=" in text else "~"
        dst, expr = (s.strip() for s in text.split(sep))
        tag = f"{dst}{n}"
        if call := re.fullmatch(r"(half|unh|difh|sumh)\((.*)\)", expr):
            return dst, self.special(call[1], [self.get(a.strip()) for a in call[2].split(",")], "l" + tag)
        products, lin = parse(expr)
        if not products and all(self.get(v).cls != WIDE for v in lin):
            return dst, self.linear(lin, "l" + tag, sep == "~")
        negate = bool(products) and products[0][0] < 0
        sign = -1 if negate else 1
        products = [(sign * k, self.linear(a, f"a{tag}{j}"), None if a == b else self.linear(b, f"b{tag}{j}")) for j, (k, a, b) in enumerate(products)]
        terms = [(sign * k, self.get(v)) for v, k in lin.items() if k]
        wide, twice, narrow = ([v for k, v in terms if v.cls == WIDE and k == 1], [v for k, v in terms if v.cls == WIDE and k == 2], [(k, v) for k, v in terms if v.cls != WIDE])
        assert all(k in (1, 2) and (b or k == 1) for k, a, b in products) and all(k in (1, 2) for k, v in terms if v.cls == WIDE), text
        doubled, squares, single = [x[1:] for x in products if x[0] == 2], [x[1] for x in products if not x[2]], [x[1:] for x in products if x[0] == 1 and x[2]]
        acc, top, bound, steps = None, 0, 0, []

        def gather(w, most):
            nonlocal acc, top, bound
            bound += most
            if acc is None:
                acc = w
            else:
                k = int(zero(acc[0]))
                high, c = o.add(acc[k:], w[k:])
                acc = w[:k] + high
                top = top + f.word(c) if bound >> 768 else top

        def work(*values):
            steps.append(Value(None, T, f"p{tag}_{len(steps)}"))
            return self.task(steps[-1].task, "product", list(values) + steps[-2:-1])
        doubled += [(v, None) for v in twice]             # a wide value in place of a product
        if doubled:                                       # 2 a b + c^2: the halves are summed, then doubled
            halved = [] if o.few else squares
            for a in halved:
                with work(a):
                    gather(o.pairs(a.words) + [0], a.most ** 2 // 2)
            for a, b in doubled:
                with work(a, *[b] * bool(b)):
                    gather(*(o.product(a.words, b.words), a.most * b.most) if b else (a.words, a.most))
                    if (a, b) == doubled[-1]:
                        *acc, c = o.twice(acc)
                        top, bound = top + top + c, 2 * bound
                        for x in halved:
                            acc, c = o.diagonal(acc, x.words)
                            top = top + f.word(c)
            squares = squares[len(halved):]
        for a in squares:
            half = next((x for x in narrow if x[0] == 2 and not o.few and a.most ** 2 + 2 * x[1].most < 1 << 768), None)
            if half:                                      # a^2 + 2 v: v joins the half of the square
                narrow.remove(half)
            with work(a, *half[1:] if half else []):
                gather(o.square(a.words, half and half[1].words), a.most ** 2 + (2 * half[1].most if half else 0))
        for a, b in single:
            with work(a, b):
                gather(o.product(a.words, b.words), a.most * b.most)
        if sep == ":=":
            assert not (wide or narrow or negate or bound >> 768), text
            return dst, Value(acc, WIDE, steps[-1].task, bound)
        with self.task("r" + tag, "reduce", steps[-1:] + wide + [v for _, v in narrow]):
            for v in wide:
                gather(v.words, v.most)
            low, below = 0, False
            for k, v in sorted(narrow, key=lambda t: -t[0]):
                if k < -1 or k < 0 and (below or o.rare is not None):             # one element may be subtracted as it is; others are negated first
                    assert v.cls == T, text
                    k, v = -k, Value(o.negative(v.words), T, None)
                for j in [2] * (k // 2) + [1] * (k % 2) if k > 0 else [-1]:
                    *w, t = o.twice(v.words) if j == 2 else v.words + [getattr(v, "top", 0)]
                    s, c = (o.add if j > 0 else o.sub)(acc[:6], w)
                    acc = s + acc[6:]
                    low = o.up(low + t, c) if j > 0 else o.down(low, c)
                    below |= j < 0
                    assert j > 0 or v.cls == T, text
            assert bound < 8 << 768 and sum(abs(k) for k, _ in narrow) < 8, text
            return dst, Value(o.keep(o.reduce(acc, top, low, negate, below)), T, "r" + tag)

    def run(self, program):
        rare = self.places.pop("rare", None)
        self.o.rare = {} if rare else None
        with self.f.wrapping():
            for n, text in enumerate(l for l in program.strip().split("\n") if l.strip()):
                dst, v = self.line(text, n)
                self.env[dst] = v
                if dst in self.places:
                    assert v.cls in (self.places[dst][1], T), text
                    self.new[dst] = v
            for dst, v in self.new.items():
                self.places[dst][0].store(v.words)
            if rare:
                total = rare[0]
                for x in self.o.rare.values():
                    total = total | x
                rare[0] = total
        return self.plan()

    def plan(self):
        """Phases: the product on the longest path that can start, beside the reductions and linear steps that are due."""
        cost = {"product": 5, "reduce": 4, "linear": 1.5}
        tail = {}
        for t in reversed(self.tasks):
            tail[t] = cost[self.kind[t]] + max((tail[u] for u in self.tasks if t in self.needs[u]), default=0)
        done, left, phases = set(), list(self.tasks), []
        while left:
            product = sorted((t for t in left if self.kind[t] == "product" and self.needs[t] <= done), key=lambda t: -tail[t])[:1]
            side, more = [], True
            while more:
                more = [t for t in left if self.kind[t] != "product" and t not in side and self.needs[t] <= done | set(side)]
                side += more
            phases.append(product + side)
            assert phases[-1]
            done |= set(phases[-1])
            left = [t for t in left if t not in done]
        return phases


def routine(m, name, doc, program, places, kit, plan=None, within=1, in_place=False, public=False, **params):
    """A function of the word-level language.  places(arguments) gives the names; kit: the field's class, its options, and options of the printer."""
    options = {k: dict(v) if isinstance(v, dict) else v for k, v in kit["printer"].items()}

    def body(f, *args):
        r = Routine(f, kit["words"](f), places(*args[:len(params)]))
        found = r.run(program)
        if os.environ.get("P384_PLANS"):
            print(name, found)
        options["ir_schedule"].update(plan=plan or found, within=options["ir_schedule"].get("within", within))
    body.__doc__ = doc
    g = m.fn(name=name, inline="never", in_place=in_place, public=public, **params, **kit.get("more", {}))(body)
    g.a64_options = options
    return g
