#!/usr/bin/env python3
"""Schedules of scalar multiplications: build, check (untrusted) and print as Lean data. See SCHEDULE.md."""
import json, re, sys, textwrap
from fractions import Fraction
from math import gcd, lcm
from exact import Relation

ORDER = {
    "p521": 0x01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409,
    "p384": 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973,
}


def multiple(m, n=None):
    """an integer, a Fraction, or a string such as '2^520/149 - 1/63' (or 'n - 102' if n is given)"""
    if not isinstance(m, str):
        return Fraction(m)
    if n: m = m.replace("n", str(n))
    total = Fraction(0)
    for sign, term in re.findall(r"([+-]?)([^+-]+)", m.replace(" ", "")):
        v = Fraction(1)
        for op, f in re.findall(r"([*/]?)([^*/]+)", term):
            b, _, e = f.partition("^")
            f = Fraction(int(b, 0)) ** int(e or 1)
            v = v / f if op == "/" else v * f
        total += -v if sign == "-" else v
    return total


class Builder:
    """collects tables and steps; every method returns the index of what it made"""

    def __init__(self, name, curve, recoding, doc="", zero=False, exceptions=()):
        self.d = dict(name=name, doc=doc, curve=curve, recoding=recoding, zero=zero,
                      tables=[], steps=[], out=None)
        self.d["except"] = list(exceptions)

    def table(self, teeth):
        """teeth from the lowest to the top one"""
        s = [str(t) if isinstance(t, Fraction) else t for t in teeth]
        self.d["tables"].append({"top": s[-1], "low": s[:-1]})
        return len(self.d["tables"]) - 1

    def step(self, *s):
        self.d["steps"].append(list(s))
        return len(self.d["steps"]) - 1

    def look(self, tab, signs):
        return self.step("look", tab, signs[-1], list(signs[:-1]))

    def __getattr__(self, op):
        if op in ("neg", "dbl", "add", "sub", "dbladd", "quadadd", "add3", "col", "lin"):
            return lambda *a: self.step(op, *a)
        raise AttributeError(op)

    def tree(self, regs):
        """neighbours in pairs, level by level; an odd one waits"""
        while len(regs) > 1:
            regs = [self.add(a, b) for a, b in zip(regs[::2], regs[1::2])] + regs[len(regs) // 2 * 2:]
        return regs[0]

    def done(self, out=None, last_may_vanish=False):
        self.d["out"] = len(self.d["steps"]) - 1 if out is None else out
        if last_may_vanish:
            self.d["steps"][self.d["out"]].append("z")
        return self.d


def shape(s):
    """(result, combinations that must not vanish besides the result, may the result vanish)"""
    op, flags = s[0], [f for f in s[1:] if f in ("z", "opp")]
    a = [x for x in s[1:] if x not in ("z", "opp")]
    z = "z" in flags
    one = lambda *r: [[(1, i)] for i in r]
    if op == "look": return [], [], False
    if op == "neg": return [(-1, a[0])], [], True
    if op == "dbl": return [(2, a[0])], [], False
    if op == "add": return [(1, a[0]), (1, a[1])], one(*a) + [[(1, a[0]), (-1, a[1])]], z
    if op == "sub": return [(1, a[0]), (-1, a[1])], one(*a) + [[(1, a[0]), (1, a[1])]], z
    if op == "dbladd":
        r, t = a
        return [(2, r), (1, t)], one(r, t) + [[(1, r), (-1, t)]] + ([] if "opp" in flags else [[(1, r), (1, t)]]), z
    if op == "quadadd":
        r, t = a
        return [(4, r), (1, t)], [[(2, r)], [(1, t)], [(2, r), (-1, t)], [(4, r), (1, t)]], True
    if op == "add3":
        p, q, r = a
        return [(1, p), (1, q), (1, r)], one(p, q, r) + [[(1, p), (-1, q)], [(1, p), (1, q)], [(1, p), (1, q), (-1, r)]], z
    if op == "col":
        r, p, q = a
        return [(2, r), (1, p), (1, q)], one(r, p, q) + [[(1, r), (e, x)] for x in (p, q) for e in (-1, 1)] + [[(1, p), (-1, q)]], z
    if op == "lin": return [tuple(x) for x in a[0]], [[tuple(x) for x in l] for l in a[1]], True
    raise ValueError(op)


# Forms, as in ScheduleCheck.lean: (constant, groups); a group (c, s, m) is c * ((x >> s) & m).

def insert(f, g, l):
    c, s, m = g
    if f == 0: return [g] + l
    if c == 0 or m == 0: return l
    t = min(s, (c & -c).bit_length() - 1)
    c, s, m = c >> t, s - t, m << t
    j = next((j for j, h in enumerate(l) if h[1] == s and h[2] & m), None)
    if j is None:
        j = next((j for j, h in enumerate(l) if h[:2] == (c, s)), None)
        return l + [(c, s, m)] if j is None else l[:j] + [(c, s, l[j][2] + m)] + l[j + 1:]
    h = l[j]
    i = h[2] & m
    return insert(f - 1, (c + h[0], s, i), insert(f - 1, (c, s, m - i), insert(f - 1, (h[0], s, h[2] - i), l[:j] + l[j + 1:])))


def add_mul(a, f, g):
    """a f + g"""
    acc = g[1]
    for c, s, m in f[1]: acc = insert(16, (a * c, s, m), acc)
    return a * f[0] + g[0], acc


def value(f, x):
    return f[0] + sum(c * (x >> s & m) for c, s, m in f[1])


def part(a, flip, s, m, first=False):
    b = m & -m
    return 0 if first and m == b else a * b & -(a * b), a, flip, s, m, b


def push(lo, hi, g, tot, join, s, l):
    rem, must, may = s
    if (rem % g if g else rem) or rem > tot or must > hi or lo > may or must & may != must: return
    j = next((j for j, t in enumerate(l) if t[0] == rem), None) if join else None
    if j is not None: l[j] = (rem, must & l[j][1], may | l[j][2])
    elif join: l.append(s)
    else: l.insert(0, s)


def search(lo, hi, cap, ps, tot, st):
    while st and ps and len(st) - 1 <= 4200:
        g, acc = ps[0], []
        for h in ps[1:]:
            if g[0] <= h[0]: acc.insert(0, h)
            else: acc.insert(0, g); g = h
        _, a, flip, s, m, b = g
        w, B, tot = a * b, b << s, tot - a * b
        ps = ([part(a, flip, s, m - b)] if m != b else []) + acc
        d, join, new = gcd(*[p[1] * p[5] for p in ps]), len(st) - 1 >= cap, []
        w0, w1 = (w, 0) if flip else (0, w)
        for rem, must, may in st:
            if w0 <= rem: push(lo, hi, d, tot, join, (rem - w0, must, may & ~B), new)
            if w1 <= rem: push(lo, hi, d, tot, join, (rem - w1, must | B, may), new)
        st = new
    return st


class WrongResult(ValueError): "the result is wrong, or the schedule is far from a comb"


class Schedule:
    def __init__(self, d, n=None):
        self.d = d
        self.n = n = n or ORDER[d["curve"]]
        tabs = [(multiple(t["top"]), [multiple(x) for x in t["low"]]) for t in d["tables"]]
        self.den = D = lcm(*[x.denominator for top, low in tabs for x in [top] + low])
        assert gcd(D, n) == 1
        self.tables = [(int(top * D), [int(x * D) for x in low]) for top, low in tabs]
        r, zero = d["recoding"], d.get("zero", False)
        self.kind = "triple" if r["kind"] == "odd" and "triple" in r else r["kind"]
        self.k0, self.gamma, self.p = 0 if zero else 1, 0, 0
        if self.kind in ("odd", "triple", "high", "avoid"):
            L = self.digits = r["digits"]
            assert n < 1 << L
            self.lo, self.hi = 1 << L - 1, (1 << L - 1) + (n - (1 if zero else 3)) // 2
            self.alpha, self.beta = 2 * D, D * (1 - (1 << L))
            if self.kind == "high": self.lo, self.hi = self.lo + (n - 1) // 2 + self.k0, self.lo + n - 1
            if self.kind == "avoid":
                self.bad = int(multiple(r["bad"], n))
                assert 0 <= self.bad < n
                self.hi = self.lo + (2 * n - self.bad) // 2
            assert self.hi < 1 << L
            if self.kind == "triple":
                self.p = p = r["triple"]
                self.gamma, self.lo, self.hi = D << p + 1, self.lo - (1 << p), self.hi + (1 << p)
                assert self.hi < 1 << L
        elif self.kind == "shift":
            L, c = self.digits, self.c = r["digits"], int(multiple(r["c"]))
            assert c >= 0 and c % 2 == 0 and c + n <= 1 << L
            self.lo, self.hi = ((1 << L) - c - n) // 2 + (0 if zero else 1), (n - 2 + (1 << L) - c) // 2
            self.alpha, self.beta = 2 * D, D * (1 - (1 << L) + c)
        else:
            self.c = c = r["c"] if self.kind == "offset" else ((1 << r["digits"]) - 1 - n) // 2
            if isinstance(c, str): self.c = c = int(multiple(c))
            assert c >= 0
            self.lo, self.hi = c + (0 if zero else 1), c + n - 1
            self.alpha, self.beta = D, -D * c

    def goal(self, x):
        """the multiple of H that has to come out"""
        return self.alpha * x + self.beta + (self.gamma if x >> self.p & 1 else -self.gamma)

    def possible(self, x):
        """necessary for x to be the recoding of a scalar"""
        K = self.goal(x) // self.den
        if self.kind == "avoid": return K != self.bad and (K + 2 * self.k0 <= self.n or K + self.bad == 2 * self.n)
        return self.kind != "triple" or 1 <= K <= self.n - 2 * self.k0

    def scalars(self, x):
        """the k that are recoded as x"""
        K = self.goal(x) // self.den % self.n
        return sorted({k for k in (K, -K % self.n) if self.recode(k) == x and k >= self.k0})

    def recode(self, k):
        if self.kind == "shift": return k + (1 << self.digits) - self.c - (0 if k & 1 else self.n) >> 1
        if self.kind in ("half", "offset"): return k + self.c
        K = k if k & 1 else self.n - k
        if self.kind == "high": K = 2 * self.n - k if k & 1 else self.n + k
        if self.kind == "avoid" and K == self.bad: K = 2 * self.n - K
        s = K >> 1 | 1 << self.digits - 1
        return s if self.kind != "triple" else s + (1 << self.p) if s >> self.p & 1 else s - (1 << self.p)

    def ranges(self, exact=False):
        """the interval of x, cut in two at its highest differing bit if that fixes more of the top bits (exact: as Recoding.ranges)"""
        fix = lambda a, b: (a ^ b).bit_length()
        t = fix(self.lo, self.hi)
        if self.lo ^ self.hi < 2 * self.n if exact else t <= self.n.bit_length() and self.kind != "triple": return [(self.lo, self.hi, t)]
        mid = self.hi >> t - 1 << t - 1
        return [(self.lo, mid - 1, fix(self.lo, mid - 1)), (mid, self.hi, fix(mid, self.hi))]

    def sel(self, s, c, lo, fix):
        if s in ("+", "-"): return (c if s == "+" else -c), []
        if isinstance(s, str): s, c = int(s[1:]), -c
        return (-c, [(2 * c, s, 1)]) if s < fix else (c if lo >> s & 1 else -c, [])

    def zeros(self, f, lo, hi, fix):
        """as Form.zeros in ScheduleCheck.lean: all x of the range with n | f(x), or None"""
        n, (const, groups) = self.n, f
        ps = [part(abs(c), c < 0, s, m, True) for c, s, m in groups]
        tot, neg = sum(abs(c) * m for c, s, m in groups), sum(-c * m for c, s, m in groups if c < 0)
        d = (neg - const) % n
        cnt = max(tot + n - d, 0) // n
        if cnt > 4096: return None
        must, g, st = lo >> fix << fix, gcd(*[p[1] * p[5] for p in ps]), []
        for j in range(cnt): push(lo, hi, g, tot, False, (d + j * n, must, must | (1 << fix) - 1), st)
        for cap in (0, 64):
            ends = [(max(mu, lo), min(ma, hi)) for _, mu, ma in search(lo, hi, cap, ps, tot, st)]
            if all(v + 1 - u <= 64 for u, v in ends):
                return [x for u, v in ends for x in range(u, v + 1) if value(f, x) % n == 0]
        return None

    def relations(self, exact=False):
        """[(lo, hi, fix, step, relation, form)]; raises if the result is wrong"""
        rels = []
        assert 0 <= self.d["out"] < len(self.d["steps"]), "out"
        for lo, hi, fix in self.ranges(exact):
            regs, known = [], set()
            def comb(parts):
                f = (0, [])
                for a, g in reversed(parts): f = add_mul(a, g, f)
                return f
            for i, s in enumerate(self.d["steps"]):
                out, forbid, z = shape(s)
                assert all(0 <= r < i for l in [out] + forbid for _, r in l), ("register", i)
                assert "z" not in s[1:] or i == self.d["out"], ("z before the last step", i)
                for l in forbid:
                    if not (len(l) == 1 and l[0][0] == 1 and l[0][1] in known):
                        rels.append((lo, hi, fix, i, l, comb([(a, regs[r]) for a, r in l])))
                if s[0] == "look":
                    assert 0 <= s[1] < len(self.tables), ("table", i)
                    top, low = self.tables[s[1]]
                    assert len(low) == len(s[3]), ("teeth", i)
                    f = comb([(1, self.sel(b, c, lo, fix)) for b, c in zip([s[2]] + s[3], [top] + low)])
                else:
                    f = comb([(a, regs[r]) for a, r in out])
                if len(f[1]) > 64: raise WrongResult("step %d has more than 64 groups of bits; Lean's checkers would be slow" % i)
                if not z: rels.append((lo, hi, fix, i, "result", f)); known.add(i)
                regs.append(f)
            goal = add_mul(self.alpha, (lo >> fix << fix, [(1, 0, (1 << fix) - 1)]), add_mul(1, self.sel(self.p, self.gamma, lo, fix), (self.beta, [])))
            const, groups = add_mul(-1, goal, regs[self.d["out"]])
            if const % self.n or any(sum(c << p - s for c, s, m in groups if s <= p and m >> p - s & 1) % self.n for p in range(fix)):
                raise WrongResult("the result is not the scalar")
        return rels

    def check(self):
        """the search of ScheduleCheck.lean: [(step, relation, x)], x = None where it gives up"""
        bad = []
        for lo, hi, fix, i, rel, f in self.relations():
            z = self.zeros(f, lo, hi, fix)
            bad.extend([(i, rel, None)] if z is None else [(i, rel, x) for x in z])
        return bad

    def decide(self, cap=16):
        """the exact test of ExactCheck.lean: [(step, relation, 'exact' | 'many' | 'outside', the x found)] for the relations that can hold"""
        u = self.den // gcd(self.den, 1 << 64)
        res = [(i, rel) + Relation(f, self.n, u).zeros(lo, hi, fix, cap) for lo, hi, fix, i, rel, f in self.relations(True)]
        return [r for r in res if r[2] != "exact" or r[3]]

    def brute(self):
        """for small orders: the exceptional x, one by one"""
        n, bad = self.n, set()
        for x in range(self.lo, self.hi + 1):
            sg = lambda s: 1 if s == "+" else -1 if s == "-" else -sg(int(s[1:])) if isinstance(s, str) else 2 * (x >> s & 1) - 1
            regs = []
            for s in self.d["steps"]:
                out, forbid, z = shape(s)
                if s[0] == "look":
                    top, low = self.tables[s[1]]
                    v = sum(sg(b) * c for b, c in zip([s[2]] + s[3], [top] + low))
                else: v = sum(a * regs[r] for a, r in out)
                if any(sum(a * regs[r] for a, r in l) % n == 0 for l in forbid) or not z and v % n == 0: bad.add(x)
                regs.append(v)
            assert (regs[self.d["out"]] - self.goal(x)) % n == 0
        return bad

    def lean(self, miss=None):
        """the Lean file; miss: a scalar that breaks the schedule, which is then certified for its value only"""
        d, name = self.d, self.d["name"]
        def num(v):
            if v < 0: return "-" + num(-v)
            t = (v & -v).bit_length() - 1
            if v < 1 << 16 or t < 8: return str(v) if v < 1 << 64 else hex(v)
            return ("%s * " % num(v >> t) if v >> t > 1 else "") + ("(2 : Int) ^ (%d : Nat)" if len(self.tables) > 20 else "2 ^ %d") % t
        sel = lambda s: ".one" if s == "+" else ".zero" if s == "-" else ".nbit " + s[1:] if isinstance(s, str) else ".bit %d" % s
        lin = lambda l: "[" + ", ".join("(%d, %d)" % tuple(x) for x in l) + "]"
        def step(s):
            op, a, fl = s[0], [x for x in s[1:] if x not in ("z", "opp")], lambda f: "true" if f in s[1:] else "false"
            if op == "look": return ".look %d (%s) [%s]" % (s[1], sel(s[2]), ", ".join(map(sel, s[3])))
            if op == "lin": return ".lin %s [%s]" % (lin(a[0]), ", ".join(map(lin, a[1])))
            if op == "quadadd": return ".lin %s [%s]" % (lin(shape(s)[0]), ", ".join(map(lin, shape(s)[1])))
            args = " ".join(map(str, a))
            if op in ("neg", "dbl"): return ".%s %s" % (op, args)
            if op == "dbladd": return ".dblAdd %s %s %s" % (args, fl("opp"), fl("z"))
            return ".%s %s %s" % (op, args, fl("z"))
        par, n = "params" + d["curve"][1:], self.n
        exc = sorted({self.recode(int(multiple(k, self.n))) for k in d.get("except", [])})
        o = ["import NistP.Spec.Params", "import NistP.Scalar.CombWf", "",
             "/-! Generated by tools-schedule/schedule.py. -/", "namespace NistP.Sched", ""]
        chunks = [d["steps"][i:i + 64] for i in range(0, len(d["steps"]), 64)]
        for i, c in enumerate(chunks):
            o += ["def %s.steps%d : List Step := [" % (name, i), ",\n".join("  " + step(s) for s in c) + "]", ""]
        o += ["/-- Table entries are multiples of %s. -/" % ("the base point" if self.den == 1 else "G/%d" % self.den), "def %s : Schedule where" % name, "  tables := [",
              ",\n".join("    ⟨%s, [%s]⟩" % (num(t), ", ".join(map(num, l))) for t, l in self.tables) + "]",
              "  steps := " + " ++ ".join("%s.steps%d" % (name, i) for i in range(len(chunks))), "  out := %d" % d["out"], ""]
        found = set() if miss else {x for _, _, x in self.check()}
        assert None not in found, "undecided"
        ghost = sorted(x for x in found if not self.possible(x))
        assert found <= set(exc + ghost), "exceptional scalars that are not listed"
        assert set(exc) <= found, "listed scalars that are not exceptional"
        o += ["def %s.recoding : Recoding := %s" % (name, self.recoding(par)), "",
              "/-- The recoded scalars that are exceptional. -/", "def %s.except : List Nat := [%s]" % (name, ",\n  ".join(map(hex, exc))), ""]
        sched = name + (".relax" if miss else "")
        o += ["/-- Exceptional numbers of the ranges that are the recoding of no scalar. -/",
              "def %s.unreached : List Nat := [%s]" % (name, ",\n  ".join(map(hex, ghost))), ""]
        R = self.ranges()
        for j, (lo, hi, fix) in enumerate(R):
            o += ["def %s.range%d : Range :=\n  ⟨%s,\n   %s, %d⟩" % (name, j, hex(lo), hex(hi), fix), "",
                  "theorem %s.check%d : %s.accepts %s.n %s.range%d" % (name, j, sched, par, name, j),
                  "    (%s.recoding.goal %d) (%s.except ++ %s.unreached) = true := by" % (name, self.den, name, name),
                  "  decide +kernel", ""]
        o += ["theorem %s.certified :\n    %s :=" % (name, self.statement("Certified %s %s.n" % (sched, par))),
              "  ⟨by decide +kernel, by decide, [%s], %s.unreached,\n    by decide +kernel, by decide +kernel, by" % (", ".join("%s.range%d" % (name, j) for j in range(len(R))), name),
              "    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]",
              "    exact %s⟩" % ("%s.check0" % name if len(R) == 1 else "⟨%s⟩" % ", ".join("%s.check%d" % (name, j) for j in range(len(R)))), ""]
        if miss: o += ["/-- A scalar that meets an exceptional step. -/", "def %s.bad0 : Nat :=\n  %s" % (name, hex(miss)), ""]
        o += ["theorem %s.side : sideOk %s %s.n %s.recoding %d" % (name, name, par, name, self.den),
              "    %s.except %s = true := by" % (name, "[%s.bad0]" % name if miss else self.listed(par)), "  decide +kernel", ""]
        return "\n".join(o + ["end NistP.Sched"])

    def recoding(self, par):
        L = self.d["recoding"].get("digits")
        if self.kind == "half": return ".offset ((2 ^ %d - 1 - %s.n) / 2)" % (L, par)
        if self.kind == "offset": return ".offset " + hex(self.c)
        more = {"triple": self.p, "shift": getattr(self, "c", 0), "avoid": getattr(self, "bad", 0)}.get(self.kind)
        return ".%s %d" % (self.kind, L) + ("" if more is None else " " + self.number(more, par))

    def number(self, k, par):
        return str(k) if k < 1 << 20 else "(%s.n - %d)" % (par, self.n - k) if 0 <= self.n - k < 1 << 20 else hex(k)

    def exceptional(self):
        """all scalars that are recoded as the listed ones are"""
        return sorted({j for k in self.d.get("except", []) for j in self.scalars(self.recode(int(multiple(k, self.n))))})

    def listed(self, par):
        return "[" + ",\n      ".join(self.number(k, par).strip("()") for k in self.exceptional()) + "]"

    def doc(self):
        teeth, runs = [len(l) + 1 for _, l in self.tables], []
        for t in teeth:
            if runs and runs[-1][0] == t: runs[-1][1] += 1
            else: runs.append([t, 1])
        ops = {s[0] + ("opp" if "opp" in s else "") for s in self.d["steps"]}
        fused = [t for o, t in (("dbladd", "2R + T by way of R + T"), ("dbladdopp", "2R + T by a formula that is also right for T = -R"),
                                ("quadadd", "4R + T by one formula"), ("col", "2R + A + B as (R + A) + (R + B)")) if o in ops]
        return "%s (Teeth of the tables: %s; %d table lookups, %d steps%s.)" % (
            self.d.get("doc", "").strip(), ", ".join("%d" % t if c == 1 else "%d × %d" % (c, t) for t, c in runs),
            sum(s[0] == "look" for s in self.d["steps"]), len(self.d["steps"]), "; fused steps: " + ", ".join(fused) if fused else "")

    def last(self, module):
        """(Lean file, headline) for: only the last addition can be exceptional, with equal operands; None if that isn't so"""
        d, name = self.d, self.d["name"]
        s = d["steps"][-1]
        if s[0] != "add" or len(s) != 3 or d["out"] != len(d["steps"]) - 1: return None
        a, b = s[1:]
        W = Schedule(dict(d, steps=d["steps"][:-1] + [["lin", [[1, a], [1, b]], [[[1, a]], [[1, b]], [[1, a], [1, b]]]]]), self.n)
        found = {x for _, _, x in W.check()}
        if any(x is None or self.possible(x) for x in found): return None
        C, par, R = d["curve"].upper(), "params" + d["curve"][1:], range(len(self.ranges()))
        o = ["import NistP.Scalar.CombLast", "import " + module, "", "/-! Generated by tools-schedule/regen.py. -/", "namespace NistP.Sched", ""]
        for j in R:
            o += ["theorem %s.last%d : (%s.weakLast %d %d).accepts %s.n" % (name, j, name, a, b, par),
                  "    %s.range%d (%s.recoding.goal %d) ([] ++ %s.unreached) = true := by" % (name, j, name, self.den, name), "  decide +kernel", ""]
        o += ["theorem %s.certifiedLast :\n    Certified (%s.weakLast %d %d) %s.n %s.recoding %d %d [] :=" % (name, name, a, b, par, name, self.den, self.k0),
              "  ⟨by decide +kernel, by decide, [%s], %s.unreached,\n    by decide +kernel, by decide +kernel, by" % (", ".join("%s.range%d" % (name, j) for j in R), name),
              "    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]",
              "    exact %s⟩" % ("%s.last0" % name if len(R) == 1 else "⟨%s⟩" % ", ".join("%s.last%d" % (name, j) for j in R)), "",
              "theorem %s.lastStep : %s.steps.getLast? = some (.add %d %d) := by\n  decide +kernel" % (name, name, a, b), "", "end NistP.Sched", ""]
        return "\n".join(o), "\n".join([
            wrap("/-- STATUS: Schedule `%s`: for all %d ≤ k < n only the last addition can be exceptional; its operands are finite and "
                 "not opposite, and where it is exceptional they are equal. -/" % (name, self.k0)),
            "theorem %s.onlyLast : OnlyLast %s %s\n    (%s) %d %d %d :=" % (name, C, name, self.recoding(par), self.k0, a, b),
            "  Certified.onlyLast %s %s.certifiedLast %s.lastStep" % (C, name, name), ""])

    def exact(self, module, miss=False):
        """(Lean file, statement) for the exact test on the schedule that the module defines"""
        name, par = self.d["name"], "params" + self.d["curve"][1:]
        call = "%s.exceptions %s.n (%s) %d %d" % (name, par, self.recoding(par), self.den, self.k0)
        st = "(%s 2).refuses = true" % call if miss else "%s =\n    .exact %s" % (call, self.listed(par))
        side = [] if miss else ["theorem %s.sideExact :\n    sideExact %s %s.n (%s) %d %s = true := by\n  decide +kernel" % (name, name, par, self.recoding(par), self.den, self.listed(par)), ""]
        return "\n".join(["import NistP.Scalar.ExactScalars", "import " + module, "", "/-! Generated by tools-schedule/regen.py. -/", "namespace NistP.Sched", "",
                          "theorem %s.exact :\n    %s := by\n  decide +kernel" % (name, st), ""] + side + ["end NistP.Sched", ""]), st

    def statement(self, head):
        name = self.d["name"]
        return "%s %s.recoding %d %d %s.except" % (head, name, self.den, self.k0, name)

    def headline(self, miss=False):
        name, C, e = self.d["name"], self.d["curve"].upper(), len(self.exceptional())
        par = "params" + C[1:]
        head = "/-- STATUS: Schedule `%s`: %s " % (name, self.doc())
        if miss:
            return "\n".join([
                wrap(head + "A near miss: with the group law the schedule gives [k]G for all 1 ≤ k < n, but the scalar `%s.bad0` meets an exceptional step. -/" % name),
                "theorem %s.spec : NearMiss %s %s\n    (%s) %d %s.bad0 :=" % (name, C, name, self.recoding(par), self.den, name),
                "  %s.certified.nearMiss %s %s.side" % (name, C, name), ""])
        var = "_mul" in name
        assert not var or self.den == 1
        text = "With the group law the schedule gives %s for all %d ≤ k < n%s, and no step is exceptional%s.%s -/" % (
            "[k]P for every finite point P and" if var else "[k]G", self.k0,
            " (after the negation that the recoding asks for)" if self.d["recoding"]["kind"] in ("odd", "high", "avoid") else "",
            " unless k is one of the %d listed scalars, which do meet an exceptional step and have to be handled apart" % e if e > 1 else
            " unless k is the listed scalar, which does meet an exceptional step and has to be handled apart" if e else "",
            (" For k = 0 the last step adds opposite points, and its formula has to return the point at infinity." if self.k0 == 0 else "")
            + (" Making the tables is not part of it." if var else ""))
        D = "" if var else " %d" % self.den
        low, kind = ("variable", "Variable") if var else ("fixed", "Fixed")
        return "\n".join([
            "theorem %s.%sBase : %sBase %s %s\n    %s.recoding%s %d %s.except :=" % (name, low, kind, C, name, name, D, self.k0, name),
            "  Certified.%sBase %s %s.certified" % (low, C, name), "",
            wrap(head + text),
            "theorem %s.spec : %sSpec %s %s\n    (%s)%s %d\n    %s :=" % (name, kind, C, name, self.recoding(par), D, self.k0, self.listed(par)),
            "  %s.certified.%sSpec %s %s.side" % (name, low, C, name), ""])


def wrap(text):
    return "\n".join(textwrap.wrap(text, 100, break_long_words=False, break_on_hyphens=False))


if __name__ == "__main__":
    if len(sys.argv) != 3 or sys.argv[1] not in ("check", "lean"): sys.exit(__doc__)
    S = Schedule(json.load(open(sys.argv[2])))
    if sys.argv[1] == "lean": print(S.lean())
    else:
        try:
            for cap in (16, 256, 4096):      # numbers that stand for no scalar can fill a short list
                res = S.decide(cap)
                if all(v != "many" or any(map(S.scalars, xs)) for _, _, v, xs in res): break
        except WrongResult as e: sys.exit("%s: REFUSED, %s" % (S.d["name"], e))
        listed = {S.recode(int(multiple(k, S.n))) for k in S.d.get("except", [])}
        if any(v == "outside" for _, _, v, _ in res):      # not a comb: the search may still settle it
            old = S.check()
            res = [r for r in res if r[2] != "outside"] + [(i, rel, "exact" if x is not None else "undecided", [x] * (x is not None)) for i, rel, x in old
                                                           if (i, rel, "outside", []) in res]
        ok = True
        for i, rel, v, xs in res:
            ks = [k for x in xs for k in S.scalars(x)]
            if v == "exact" and not ks: continue
            print("step", i, S.d["steps"][i], "relation", rel, v if v == "undecided" else "k = " + ", ".join(map(hex, ks[:2 if v == "many" else None])) + ", and more" * (v == "many"))
            ok = ok and v == "exact" and all(x in listed for x in xs if S.scalars(x))
        for x in listed - {x for r in res for x in r[3]} if ok else []: print("listed, but not exceptional:", hex(S.scalars(x)[0])); ok = False
        print(S.d["name"], len(S.d["steps"]), "steps, H = G/%d:" % S.den, "accepted" if ok else "REFUSED")
        sys.exit(0 if ok else 1)
