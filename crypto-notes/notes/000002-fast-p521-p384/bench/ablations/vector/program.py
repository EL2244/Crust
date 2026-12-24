"""A formula of the catalogue as products of linear forms, repeated as a loop.

Atoms are ("p", i, age): product i of the turn that lies age turns back, and ("x", name): an input that the loop only reads. A form is
{atom: integer}. The results X' of the formula are its inputs X in the next turn."""
import os
import random
import sys
from fractions import Fraction
from math import gcd

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "formulas")
os.environ.setdefault("FORMULA_ROOTS", os.path.join(os.path.dirname(os.path.abspath(__file__)), "more"))
sys.path.insert(0, os.path.join(ROOT, "tools"))
import formula as F


def plus(a, b, c=1):
    r = dict(a)
    for k, v in b.items():
        v = r.get(k, 0) + c * v
        if v:
            r[k] = v
        else:
            r.pop(k, None)
    return r


def times(a, c): return {k: v * c for k, v in a.items()}
def older(a, n=1): return {(k[0], k[1], k[2] + n) if k[0] == "p" else k: v for k, v in a.items()}
def frozen(a): return tuple(sorted(a.items()))


def primitive(a):
    """(content with sign, form without it)"""
    den = 1
    for v in a.values():
        den = den * Fraction(v).denominator // gcd(den, Fraction(v).denominator)
    c = 0
    for v in a.values():
        c = gcd(c, int(v * den))
    if a[min(a)] < 0:
        c = -c
    return Fraction(c, den), {k: int(v * den) // c for k, v in a.items()}


class Program:
    """ids: formulas run one after the other in each turn; feed renames results to inputs where the primes do not say it ("v.n": input v of formula n), and its entry "out" lists
    results that leave the loop ("all": every result of the last formula that does not come back)."""

    def __init__(self, ids, feed=None):
        self.id = "+".join(ids)
        self.products, self.named, self.marks, self.fs, self.spans, self.written = [], {}, [], [], [], []
        self.feed = dict(feed or {})
        env, self.read = None, set()                # read: the forms that the text names inside factors
        for n, fid in enumerate(ids):
            f = F.parse_formula(F.find_formula(fid), F.load_reps())
            self.fs.append(f)
            if env is None:
                self.ins = list(f.ins)
                env = {v: {("in", v): 1} for v in f.ins}
            else:
                env = {v: env[self.source(v, env, n)] if self.source(v, env, n) else {("x", self.outside(v, n)): 1} for v in f.ins}
            self.spans.append([len(self.products)] * 2)
            for line in f.real_lines():
                assert line["kind"] == "line", line
                self.round = line.get("round")
                env[line["var"]] = self.named[f"{line['var']}" + (f".{n}" if len(ids) > 1 else "")] = self.form(line["expr"], env)
        for s, t in zip(self.spans, self.spans[1:] + [[len(self.products)]]):
            s[1] = t[0]
        state = {v: env[self.source(v, env)] for v in self.ins if self.source(v, env)}
        self.state = list(state)

        def unroll(a, depth=0):
            out = {}
            for k, c in a.items():
                if k[0] != "in":
                    out = plus(out, {k: c})
                elif k[1] in state:
                    assert depth < 4, "an input passes through the loop for ever"
                    out = plus(out, older(unroll(state[k[1]], depth + 1)), c)
                else:
                    out = plus(out, {("x", k[1]): c})
            return out
        self.products = [(a, b, a == b) for a, b in ((unroll(a), unroll(b)) for a, b, _ in self.products)]
        out, fed = self.feed.get("out", []), {self.source(v, env) for v in state}
        self.outs = {v: unroll(env[v]) for v in ([v for v in self.fs[-1].outs if v not in fed] if out == "all" else out)}
        self.read.update(frozen(env[v]) for v in self.outs)
        back = {frozen(state[k[0][0][1]]) for k in self.read if len(k) == 1 and k[0][0][0] == "in" and k[0][0][1] in state}
        self.factors = [k for k, v in self.named.items() if frozen(v) in self.read | back]
        self.named = {k: unroll(v) for k, v in self.named.items()}
        self.results = {v: unroll(a) for v, a in state.items()}
        self.drop_unused()
        self.prune()
        # the factors themselves, for engines on which a sum has to be carried before it is multiplied
        newest = lambda f: older(f, -min([k[2] for k in f if k[0] == "p"], default=0))
        has_p = lambda f: any(k[0] == "p" for k in f)
        known, self.sums = {frozen(primitive(newest(f))[1]): n for n, f in self.named.items() if f and ("one",) not in f}, {}
        self.carried = []                           # (name or product, multiple)
        for j, (a, b, _) in enumerate(self.products):
            for side, f in (("a", a), ("b", b)):
                if len(f) > 1:
                    n = known.setdefault(frozen(primitive(newest(f))[1]), f"_{j}{side}")
                    self.sums.setdefault(n, newest(f))
                    x = n, abs(primitive(f)[0] / primitive(self.named.get(n, self.sums[n]))[0])
                elif has_p(f):
                    x = min(f)[1], abs(Fraction(f[min(f)]))
                if (len(f) > 1 or (has_p(f) and x[1] != 1)) and x not in self.carried:
                    self.carried.append(x)

    def source(self, v, env, n=0):
        s = self.feed.get(f"{v}.{n}", self.feed.get(v, v + "'"))
        return s if s in env else None

    @staticmethod
    def outside(v, n): return v if v in ("a", "b") else f"{v}{n}"

    def drop_unused(self):
        """Products on which no result rests are left out."""
        seen, todo = set(), [k[1] for f in list(self.results.values()) + list(self.outs.values()) for k in f if k[0] == "p"]
        read = {k[1] for a, b, _ in self.products for k in list(a) + list(b) if k[0] == "p" and k[2] > 0}
        todo = [j for j in todo if j in read or self.is_out(j)] + list(read)
        while todo:
            j = todo.pop()
            if j not in seen:
                seen.add(j)
                todo += [k[1] for f in self.products[j][:2] for k in f if k[0] == "p"]
        if len(seen) == len(self.products):
            return
        new = {j: i for i, j in enumerate(sorted(seen))}
        move = lambda f: {(k[0], new[k[1]], k[2]) if k[0] == "p" else k: c for k, c in f.items()}
        keep = lambda d: {n: move(f) for n, f in d.items() if all(k[0] != "p" or k[1] in new for k in f)}
        self.products = [(move(a), move(b), s) for j, (a, b, s) in enumerate(self.products) if j in new]
        self.marks, self.written = ([x for j, x in enumerate(v) if j in new] for v in (self.marks, self.written))
        self.spans = [[sum(j < x for j in new) for x in s] for s in self.spans]
        self.named, self.results, self.outs = keep(self.named), keep(self.results), keep(self.outs)
        self.factors = [n for n in self.factors if n in self.named]
        self.drop_unused()

    def is_out(self, j): return any(k[:2] == ("p", j) for f in self.outs.values() for k in f)

    def form(self, e, env):
        k = e[0]
        if k == "n": return {("one",): e[1]}
        if k == "v": return env[e[1]]
        if k == "+": return plus(self.form(e[1], env), self.form(e[2], env))
        if k == "-": return plus(self.form(e[1], env), self.form(e[2], env), -1)
        if k == "neg": return times(self.form(e[1], env), -1)
        if k == "br": return self.form(e[1], env)
        if k == "/": return times(self.form(e[1], env), Fraction(1, e[2]))
        if k == "^":
            a = self.form(e[1], env)
            self.read.update(frozen(env[v]) for v in F.variables(e[1]))
            r = self.mul(a, a)
            for _ in range(e[2] - 2):
                r = self.mul(r, a)
            return r
        assert k == "*", e
        r = None
        if sum(bool(F.variables(x)) for x in e[1]) > 1:
            self.read.update(frozen(env[v]) for x in e[1] for v in F.variables(x))
        for x in e[1]:
            x = self.form(x, env)
            r = x if r is None else self.mul(r, x)
        return r

    def mul(self, a, b):
        for x, y in ((a, b), (b, a)):
            if list(x) == [("one",)]:
                return times(y, x["one",])
        (ca, a), (cb, b) = primitive(a), primitive(b)
        self.products.append((a, b, a == b))
        self.marks.append(self.round), self.written.append(abs(ca * cb))
        return {("p", len(self.products) - 1, 0): ca * cb}

    def prune(self):
        whole = lambda f: {k: int(v) if v == int(v) else v for k, v in f.items()}
        self.products = [(whole(a), whole(b), s) for a, b, s in self.products]
        self.named, self.results, self.outs = ({k: whole(v) for k, v in d.items()} for d in (self.named, self.results, self.outs))
        # chains that feed nothing but themselves, such as Z: a known factor a turn does no harm there
        reads = [{k[1] for k in list(a) + list(b) if k[0] == "p"} for a, b, _ in self.products]
        self.aside = set()
        for v, f in self.results.items():
            grown = {k[1] for k in f if k[0] == "p"}
            while True:
                more = {j for j, r in enumerate(reads) if r & grown} - grown
                if not more:
                    break
                grown |= more
            others = {k[1] for w, h in list(self.results.items()) + list(self.outs.items()) if w != v for k in h if k[0] == "p"}
            if len(f) == 1 and not grown & others and not any(self.products[j][2] for j in grown):
                self.aside.add(next(iter(f))[1])
        self.fixed = {v for f in self.fs for v in ["a", "b"] + list(f.const)}
        self.external = sorted({k for a, b, _ in self.products for k in list(a) + list(b) if k[0] == "x"} |
                               {k for f in list(self.results.values()) + list(self.outs.values()) for k in f if k[0] == "x"})

    def simulate(self, p, turns, seed=None, lam={}):
        """Values of the atoms: {("x", name): value}, and one list of products a turn. The first turn starts from random inputs of the formula."""
        rnd = random.Random(str(seed))
        x = {k: rnd.randrange(p) for k in self.external}
        x["one",] = 1
        past = [[rnd.randrange(p) for _ in self.products] for _ in range(4)]
        for _ in range(turns):
            now = []
            past.append(now)
            for j, (a, b, _) in enumerate(self.products):
                c = lam.get(j, Fraction(1))         # the known factor a turn of a chain that stands aside
                now.append(self.value(a, x, past, p) * self.value(b, x, past, p) * c.numerator * pow(c.denominator, -1, p) % p)
        return x, past

    @staticmethod
    def value(form, x, past, p, at=-1):
        frac = lambda c: c if isinstance(c, int) else c.numerator * pow(c.denominator, -1, p)
        return sum(frac(c) * (past[at - k[2]][k[1]] if k[0] == "p" else x[k]) for k, c in form.items()) % p

    def check(self, p):
        """The normal form against the text of the formulas, on random inputs."""
        x, past = self.simulate(p, 3)
        env = {v: self.value(older(a), x, past, p) for v, a in self.results.items()}

        def ev(e):
            k = e[0]
            if k == "n": return e[1]
            if k == "v": return env[e[1]]
            if k == "+": return ev(e[1]) + ev(e[2])
            if k == "-": return ev(e[1]) - ev(e[2])
            if k == "neg": return -ev(e[1])
            if k == "br": return ev(e[1])
            if k == "/": return ev(e[1]) * pow(e[2], -1, p)
            if k == "^": return pow(ev(e[1]), e[2], p)
            r = 1
            for y in e[1]:
                r = r * ev(y) % p
            return r
        for n, f in enumerate(self.fs):
            if n:
                env = {v: env[self.source(v, env, n)] if self.source(v, env, n) else x.get(("x", self.outside(v, n)), 0) for v in f.ins}
            else:
                env.update({k[1]: v for k, v in x.items() if k[0] == "x" and k[1] in f.ins})
            for line in f.real_lines():
                env[line["var"]] = ev(line["expr"]) % p
        assert all(env[self.source(v, env)] == self.value(a, x, past, p) for v, a in self.results.items()), self.id


if __name__ == "__main__":
    for fid in sys.argv[1:]:
        q = Program(fid.split("+"))
        q.check(2**521 - 1)
        show = lambda a: " ".join(f"{c:+}*{k[1]}{chr(39) * k[2] if k[0] == 'p' else ''}" if isinstance(c, int) else f"+({c})*{k[1]}" for k, c in sorted(a.items()))
        print(fid, "state", q.state, "external", q.external)
        for i, (a, b, sq) in enumerate(q.products):
            print("  ", i, q.marks[i], "S" if sq else "M", show(a), "|", show(b))
        for k, v in q.named.items():
            print("  ", k, "=", show(v))
