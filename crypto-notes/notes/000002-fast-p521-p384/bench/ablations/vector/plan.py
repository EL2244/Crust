"""Plans: which multiplication is made in which round and slot, on top of what, which sums are carried, and how factors are put together.

A plan is costed at the level of elements (price) and searched by annealing (search); realise.py turns it into a graph."""
import math
import random
from fractions import Fraction
from functools import reduce
from emit import CORES, pipe_bound
from moves import Tools, build, partials, perm_tables, term

SCALES = [Fraction(a, b) * s for a, b in ((1, 1), (2, 1), (1, 2), (3, 1), (4, 1), (1, 4), (1, 3), (6, 1), (8, 1), (1, 8), (3, 2), (2, 3), (12, 1), (16, 1), (1, 16)) for s in (1, -1)]
BAD = 1e6
ROUND = 128                                         # atoms of the kernel are numbers: (3 - age) AGE + round ROUND + product; inputs are negative
AGE = ROUND * ROUND


class Infeasible(Exception):
    pass


class Plan:
    """time[j], slot[j]: where product j is made (time modulo rounds is the round); goal[j], scale[j]: the accumulator of j ends as scale times the
    named value goal; swap, split, alt: which factor takes which role, sign and multiple, and which way to write it; carry[r]: the products of
    round r are offered carried; extra[r]: further carried vectors, a named value and scale a slot; bias: factors that get a multiple of p."""
    fields = "rounds time slot goal scale swap split alt carry extra bias plain join loads mad".split()

    def copy(self):
        q = Plan()
        for f in self.fields:
            v = getattr(self, f)
            setattr(q, f, [[[z and list(z) for z in y] for y in x] for x in v] if f == "extra" else list(v) if isinstance(v, list) else set(v) if isinstance(v, set) else v)
        return q

    def dump(self): return {f: sorted(v) if isinstance(v, set) else repr(v) if f in ("scale", "extra") else v for f in self.fields for v in [getattr(self, f)]}

    @staticmethod
    def load(d):
        q = Plan()
        for f in q.fields:
            v = d[f]
            setattr(q, f, eval(v, {"Fraction": Fraction}) if f in ("scale", "extra") else {tuple(x) for x in v} if f == "bias" else set(v) if f in ("plain", "join") else v)
        return q


def fz(a): return tuple(sorted(a.items()))


def lin(a, b, c):
    r = dict(a)
    for k, v in b.items():
        v = r.get(k, 0) + c * v
        if v:
            r[k] = v
        else:
            r.pop(k, None)
    return r


class Form(dict):
    """A form that is kept once, with what has been derived from it."""
    __slots__ = ("id", "mask", "val", "made")


class Vec:
    """kind: W products, N carried, T a sum on the way, X inputs; forms: one a slot."""
    __slots__ = ("kind", "key", "forms", "wide", "vals", "age", "used")

    def __init__(self, kind, key, forms, wide, age=0):
        self.kind, self.key, self.forms, self.wide, self.age, self.vals, self.used = kind, key, forms, wide, age, None, False


class Planner:
    def __init__(self, prog, eng, core):
        self.prog, self.eng, self.core, self.E = prog, eng, core, eng.slots
        self.eager = bool(prog.feed.get("eager"))   # every product is carried by itself
        self.k = len(prog.products)
        self.ext = {x: -1 - i for i, x in enumerate(prog.external)}
        if eng.bare or eng.tight:                   # sums inside factors that the text does not name may have to be carried
            prog.named.update({n: f for n, f in prog.sums.items() if n not in prog.named})
            prog.factors = list({**dict.fromkeys(prog.factors), **prog.sums})
        self.names = [None] + [n for n, f in prog.named.items() if f and all(k[0] != "one" for k in f)]
        self.goals = [[None] + [n for n in self.names[1:] if not self.eager and ("p", j, 0) in prog.named[n] and len(prog.named[n]) > 1] for j in range(self.k)]
        self.within = [[n for n in self.names[1:] if any(a[:2] == ("p", j) for a in prog.named[n]) and len(prog.named[n]) > 1] for j in range(self.k)]
        self.deps = [sorted({x[1:] for x in list(a) + list(b) if x[0] == "p"}) for a, b, _ in prog.products]
        self.pr = eng.prices(core)
        t = CORES[core]
        self.table, self.times = (t[1], t[2]) if eng.lanes == 8 else (t[0], 1)
        self.reps_memo, self.build_memo, self.newest, self.kits, self.whole_memo = {}, {}, {}, {}, {}
        self.kept, self.bits, self.shapes, self.forms, self.hand, self.alone = {}, {}, {}, [], {}, [{("p", j, 0): 1} for j in range(self.k)]
        per = lambda c: self.times / len(self.table[c][0])
        self.unit = dict(alu=per("alu"), perm=max(per("alu"), 0.6 * per("perm")), mul=per(eng.mul_class), shift=per(eng.scale_class),
                         bcast=per(eng.bcast_class) if eng.bcast_class in self.table else 0)
        self.lat = dict(alu=self.table["alu"][1], perm=self.table["perm"][1], mul=4, shift=self.table["shift"][1], load=t[6])
        self.off = {}
        self.late, self.effort, self.strict = 0.0, 150, 0
        units = lambda role: min(m / 2**w for row, ws in zip(eng.most(role), eng.width) for m, w in zip(row, ws) if w)
        self.most = {r: units(r) for r in "abs"}
        self.room = 2**(52 - max(w for row in eng.width for w in row if w))
        self.floor = max(0, 6 * -(-self.k // self.E) * pipe_bound(self.pr["mul"], core, eng.lanes) - 2 * BAD)      # what can't be built is more expensive than what is too large
        self.stair = eng.stair_height() if hasattr(eng, "stair_height") else 0

    # ---- forms in the atoms of the kernel: (product, age in turns of the kernel)
    def keep(self, d):
        key = fz(d)
        f = self.kept.get(key)
        if f is None:
            f = self.kept[key] = Form(d)
            f.id, f.mask, f.val, f.made = len(self.kept), sum(1 << self.bits.setdefault(a, len(self.bits)) for a in d), [None, None], {}
        return f

    def kernel_form(self, plan, f, shift):
        memo, key = self.shapes.setdefault((plan.rounds, *plan.time), {}), (id(f), shift)
        if key not in memo:
            R, out = plan.rounds, {}
            for k, c in f.items():
                if k[0] == "x":
                    out[self.ext[k]] = c
                else:
                    age = k[2] + shift - plan.time[k[1]] // R
                    if age < 0 or age > 3:
                        out = None
                        break
                    out[(3 - age) * AGE + (plan.time[k[1]] % R) * ROUND + k[1]] = c
            memo[key] = out and self.keep(out)
        return memo[key]

    def aged(self, f, n=1):
        """f, n turns later; None if that is too old."""
        if ("age", n) not in f.made:
            f.made["age", n] = None if any(0 <= k < AGE * n for k in f) else self.keep({k - AGE * n if k >= 0 else k: c for k, c in f.items()})
        return f.made["age", n]

    def scaled(self, f, c):
        key = c.numerator, c.denominator
        if key not in f.made:
            f.made[key] = self.keep({k: int(x) if x.denominator == 1 else x for k, v in f.items() for x in [v * c]})
        return f.made[key]

    @staticmethod
    def atom(plan, j): return 3 * AGE + (plan.time[j] % plan.rounds) * ROUND + j

    def latest(self, plan, name, r):
        """The newest instance of a named value or a product that is at hand after round r."""
        memo, f = self.shapes.setdefault((plan.rounds, *plan.time), {}), self.prog.named[name] if isinstance(name, str) else self.alone[name]
        if (name, r) not in memo:
            memo[name, r] = next((h for shift in range(-3, 6) for h in [self.kernel_form(plan, f, shift)] if h is not None and max(h) < 3 * AGE + (r + 1) * ROUND), None)
        return memo[name, r]

    # ---- ways to write a form as a sum of values at hand
    def reps(self, f, vals):
        """vals: {number: form}. Lists of (number, factor), fewest terms first."""
        key = (f.id, tuple(sorted(vals)))
        if key in self.reps_memo:
            return self.reps_memo[key]
        lead = {}
        order = lambda u: (fz(vals[u]), self.forms[u][1])          # nothing may depend on the numbers, which depend on what was met before
        for u in sorted(vals, key=order):
            h = vals[u]
            lead.setdefault(max(h), []).append(({u: Fraction(1)}, h))
        for a in sorted(lead, reverse=True):
            base = [x for x in lead[a] if len(x[0]) == 1]
            for i, (cu, h) in enumerate(base):
                for cv, g in base[i + 1:]:
                    c = Fraction(h[a]) / g[a]
                    d = lin(h, g, -c)
                    if d:
                        lead.setdefault(max(d), []).append((lin(cu, cv, -c), d))
        out = {}

        def go(rest, rep, depth):
            if not rest:
                out[fz(rep)] = rep
            elif depth < 10 and len(out) < 40:
                a = max(rest)
                for cu, h in sorted(lead.get(a, ()), key=lambda x: rest[a] % x[1][a] != 0):
                    c = Fraction(rest[a]) / h[a]
                    new = lin(rep, cu, c)
                    if len(new) <= 9:
                        go(lin(rest, h, -c), new, depth + 1)
        go(f, {}, 0)
        res = self.reps_memo[key] = [{u: x[u] for u in sorted(x, key=order)} for x in sorted(out.values(), key=len)]
        return res

    def value(self, form, wide):
        if form.val[wide] is None:
            form.val[wide] = len(self.forms)
            self.forms.append((form, wide))
        return form.val[wide]

    def ageless(self, u):
        """The number of the newest instance of a value."""
        if u not in self.newest:
            f, wide = self.forms[u]
            self.newest[u] = self.value(self.aged(f, max(f) // AGE - 3), wide) if max(f) >= 0 else u
        return self.newest[u]

    def tools(self, plan):
        e, key = self.eng, (plan.loads, plan.mad, self.late)
        if key not in self.kits:
            if not hasattr(self, "tables"):
                per = lambda c: (max(self.unit["alu"], 0.6 * self.times / len(self.table[c][0])), self.table[c][1])
                self.tables = perm_tables(self.E, lambda i: per(e.perm_class(("pm", 0, i))) if not e.perm_ok or e.perm_ok(i) else None,
                                          lambda i: per(e.perm_class(("p2", 0, 1, i))) if not e.perm2_ok or e.perm2_ok(i) else None) if 1 < self.E <= 4 else None
            self.kits[key] = Tools(self.E, e.nreg, e.isa != "avx2", bool(plan.loads and e.loads), not plan.loads or plan.loads == 2 or not e.loads, bool(plan.mad and e.mad) * (1 + e.free_mad), self.late,
                                   self.unit, self.lat, self.tables, e.mad_in, e.signed, pipe_bound(e.into_wide, self.core, e.lanes) if e.into_wide else 0, e.raw)
        return self.kits[key]

    # ---- the script of a plan
    def script(self, plan):
        prog, eng, E, R = self.prog, self.eng, self.E, plan.rounds
        where_of = [[None] * E for _ in range(R)]
        for j in range(self.k):
            where_of[plan.time[j] % R][plan.slot[j]] = j
        W, N, goal = [], [], {}
        for r in range(R):
            forms = []
            for j in where_of[r]:
                if j is None:
                    forms.append(None)
                    continue
                a = self.atom(plan, j)
                f = self.kernel_form(plan, self.alone[j] if plan.goal[j] is None else prog.named[plan.goal[j]], plan.time[j] // R)
                if f is None or any(k >= 3 * AGE + r * ROUND and k != a for k in f):
                    raise Infeasible(1.5)
                goal[j] = self.scaled(f, plan.scale[j])
                forms.append(goal[j])
            W.append(Vec("W", ("W", r), forms, True))
            row = [Vec("N", ("N", r, 0), forms, False)] if plan.carry[r] else []
            for n, x in enumerate(plan.extra[r]):
                fs = []
                for y in x:
                    h = y and self.latest(plan, y[0], r)
                    fs.append(h and self.scaled(h, y[1]))
                if any(fs):
                    row.append(Vec("N", ("N", r, n + 1), fs, False))
            N.append(row)
        have, vecs, where, avail = [], [], {}, [0]

        def offer(v):
            v.vals = [None if f is None else self.value(f, v.wide) for f in v.forms]
            for s, u in enumerate(v.vals):
                if u is not None:
                    where.setdefault(u, []).append((len(vecs), s))
                    avail[0] ^= 0 if len(where[u]) > 1 else (u + 1) * 0x9e3779b97f4a7c15 % (2**61 - 1) * (u + 7) % (2**61 - 1)
            vecs.append(v), have.append(v.vals)
        xs = [n for x, n in self.ext.items() if x[1] not in prog.fixed]
        for x, n in self.ext.items():               # constants of the curve, in all slots
            if x[1] in prog.fixed:
                offer(Vec("X", ("X", n), [self.keep({n: 1})] * E, False))
        for i in range(0, len(xs), E):
            offer(Vec("X", ("X", i // E), [self.keep({x: 1}) for x in xs[i:i + E]] + [None] * (E - len(xs[i:i + E])), False))
        for age in (1, 2):
            for r in range(R):
                for v in [W[r]] + N[r]:
                    fs = [f and self.aged(f, age) for f in v.forms]
                    if all(f is None or h is not None for f, h in zip(v.forms, fs)):
                        offer(Vec(v.kind, v.key, fs, v.wide, age))
        sums, starts = {}, []
        sore = []                                   # products with a factor that has to be negated
        tools, steps, lam, used, biased, signs, ageless = self.tools(plan), [], {}, set(), set(), set(), self.ageless

        def ways_for(f, wide):
            """Ways to write f with the values at hand."""
            key = (f.id, wide, avail[0])
            if key not in self.hand:
                mask, near = f.mask, [(u, h) for u in where for h, w in [self.forms[u]] if wide or not w]
                more = reduce(lambda m, x: m | x[1].mask if x[1].mask & mask else m, near, mask)
                self.hand[key] = self.reps(f, {u: h for u, h in near if h.mask & more})
            return self.hand[key]

        def rank(rep):
            c = 0
            for u, x in rep.items():
                at = where[u]
                v = vecs[at[0][0]] if len(at) == 1 else min((vecs[i] for i, _ in at), key=lambda v: (v.key not in used, v.age))
                c += (1 + (abs(x) != 1) + (x < 0) * 0.2) * (eng.nwide / eng.nreg if v.wide else 1) + (v.kind == "N" and v.key not in used) * 0.5 + (v.age > 1) * 0.3
            return c

        def whole(rep):
            """(k, rep times k) with the least k > 0 that makes all factors whole."""
            if id(rep) not in self.whole_memo:      # the ways are kept for good, so their identities stand
                den = reduce(math.lcm, (c.denominator for c in rep.values()))
                k = Fraction(den, reduce(math.gcd, (int(c * den) for c in rep.values())))
                self.whole_memo[id(rep)] = k, {u: int(c * k) for u, c in rep.items()}
            return self.whole_memo[id(rep)]

        def make(target, kind, key, bias=False):
            """A vector of sums; its number among the vectors."""
            vals = {u for s in target if s for u in s}
            near = sorted({i for u in vals for i, _ in where[u]} | {i for i, v in enumerate(vecs) if v.kind == "T" and (kind == "wide" or not (v.wide or v.key[2] == "w")) and (kind == "factor" or v.key[2] != "f")
                                                                   and any(x is not None and not vals.isdisjoint(term(x)) for x in have[i])})
            name = {}                               # values by their first place in the target, so that like builds are searched once
            aim = tuple(s if s is None else tuple(sorted([(name.setdefault(u, len(name)), c) for u, c in s.items()])) for s in target)
            other = lambda x: None if x is None else name.get(x) if isinstance(x, int) else tuple(sorted((name[u], c) for u, c in x)) if all(u in name for u, _ in x) else None
            sub = [(tuple(map(other, have[i])), vecs[i].wide, vecs[i].kind == "X", vecs[i].age, i) for i in near]
            sub = sorted((x for x in sub if any(y is not None and y != () for y in x[0])), key=lambda x: (x[3], str(x[:3])))
            near = [x[4] for x in sub]
            memo = (aim, kind, bias, tuple(x[:3] for x in sub), plan.loads, plan.mad, self.effort)
            if memo not in self.build_memo:
                tools.wides = {n for n, x in enumerate(sub) if x[1]}
                self.build_memo[memo] = build([s if s is None else dict(s) for s in aim], [x[0] for x in sub], [eng.nwide if x[1] else eng.nreg for x in sub],
                                              {n for n, x in enumerate(sub) if x[2]}, [eng.nwide if self.forms[u][1] else eng.nreg for u in name], tools, kind, bias, self.effort)
            got = self.build_memo[memo]
            if got is None:
                raise Infeasible(1)
            _, lat, base, st = got
            out = lambda x: x if x[0] in ("zero", "const") else (x[0], near[x[1]], near[x[2]], x[3]) if x[0] == "p2" else (x[0], near[x[1]]) + tuple(x[2:])
            base, st = out(base), [(s[0], out(s[1]), out(s[2])) + s[3:] if s[0] == "new" else s if s[0] == "shl" else (s[0], out(s[1])) + s[2:] for s in st]
            low = False
            for x in [base] + [s[1] for s in st if s[0] != "shl"] + [s[2] for s in st if s[0] == "new"]:
                for i in (x[1:3] if x[0] == "p2" else x[1:2]):
                    used.add(vecs[i].key)
                    vecs[i].used = True
                    low = low or (vecs[i].kind == "T" and vecs[i].key[2] == "f")
            if base[0] == "id" and not st:
                return base[1]
            first, wide, flag = len(vecs), vecs[base[1]].wide if len(base) > 1 else False, "f" if low else "w" if eng.raw and kind == "wide" else ""
            parts = partials(base, st, have) or [[term(x) for x in target]]
            lead = len(parts) - len(st)
            for n, part in enumerate(parts):
                s = st[n - lead] if n >= lead else None
                if s and s[0] != "shl":
                    wide = wide or any(vecs[i].wide for x in ([s[1], s[2]] if s[0] == "new" else [s[1]]) for i in (x[1:3] if x[0] == "p2" else x[1:2]))
                if s and s[0] == "mad" and eng.packed:
                    wide = True
                elif s and s[0] == "mad" and min(s[2]) < 0 and not eng.free_mad:
                    flag = "f"
                v = Vec("T", (key, n, flag), None, wide)
                vecs.append(v), have.append([None] * E if bias else [x if x is None else fz(x) for x in part])
            steps.append(("build", key, kind, base, st, first, lead, lat, target, bias))
            return len(vecs) - 1

        for r in range(R):
            row = where_of[r]
            ways = {}
            for s, j in enumerate(row):
                if j is not None:
                    pair = []
                    for side, f in enumerate(prog.products[j][:2]):
                        h = self.kernel_form(plan, f, plan.time[j] // R)
                        if h is None or max(h) >= 3 * AGE + r * ROUND:
                            raise Infeasible(3)
                        reps = ways_for(h, False)
                        if not reps:
                            raise Infeasible(2)
                        reps = sorted((whole(x) for x in reps[:12]), key=lambda x: rank(x[1]) + 0.01 * (x[0] != 1))
                        n = min(plan.alt[j] >> 2 * side & 3, len(reps) - 1)
                        pair.append(reps[n:] + reps[:n])
                    want = Fraction(goal[j][self.atom(plan, j)])
                    both = [(a, a) for a in pair[0]] if prog.products[j][2] else ((a, b) for a in pair[0][:5] for b in pair[1][:5])
                    ways[s] = next((x for x in both if j in prog.aside or (want / (x[0][0] * x[1][0])).denominator == 1), None)
                    if ways[s] is None:
                        raise Infeasible(1)
            mult, square = {}, r not in plan.plain
            for s, (a, b) in ways.items():
                j = row[s]
                m = Fraction(goal[j][self.atom(plan, j)]) / (a[0] * b[0])
                if eng.bare:                        # the multiple at which both factors stand as they are
                    plainly = (1 if max(a[1].values()) > 0 else -1) * (1 if max(b[1].values()) > 0 else -1)
                    self.off[j] = m / plainly
                if j in prog.aside and eng.bare:
                    lam[j], m = plainly / m, Fraction(plainly)
                elif j in prog.aside:
                    lam[j], m = 1 / m, Fraction(1)
                if m.denominator != 1 or abs(m) > 36:
                    raise Infeasible(1)
                mult[s] = m = int(m)
                square = square and prog.products[j][2] and m in (1, 4, 9, 16)
            A, B = [None] * E, [None] * E
            for s, (a, b) in sorted(ways.items(), key=lambda x: prog.products[row[x[0]]][2]):
                j, m = row[s], mult[s]
                shape = lambda y, sg: fz({ageless(u): c * sg for u, c in y[1].items()})
                harm = lambda y, sg: sum(c * sg < 0 for c in y[1].values()) * (not eng.tight) + 9 * all(c * sg < 0 for c in y[1].values()) - 5 * (shape(y, sg) in signs and not eng.tight)
                other = 1 if m > 0 else -1
                sign = 1 if harm(a, 1) + harm(b, other) <= harm(a, -1) + harm(b, -other) else -1
                sign *= -1 if plan.split[j] & 1 else 1
                signs.update((shape(a, sign), shape(b, sign * other)))
                if square:
                    ma = mb = sign * math.isqrt(m)
                else:
                    ds = [d for d in range(1, abs(m) + 1) if m % d == 0]
                    ma = sign * ds[(plan.split[j] >> 1) % len(ds)]
                    mb = m // ma
                A[s], B[s] = ({u: c * x for u, c in y[1].items()} for x, y in ((ma, a), (mb, b)))
                if plan.swap[j] != (eng.tight and sum(map(abs, A[s].values())) < sum(map(abs, B[s].values()))):
                    A[s], B[s] = B[s], A[s]
            made = []
            for side, F in enumerate((A, B)[:2 - square]):
                k = sum(1 << s for s, f in enumerate(F) if f and (eng.forces_bias(f) or (r, side) in plan.bias and (eng.signed or min(f.values()) < 0 or self.stair and side)))
                sore += [row[s] for s, f in enumerate(F) if f and eng.forces_bias(f)]
                made.append(make(F, "factor", ("ab"[side], r), k))
                if k:                               # the slots that keep the constant
                    lost = reduce(lambda x, t: x | (t[2] if t[0] == "set" else t[4] if t[0] == "new" else 0), steps[-1][4], 0)
                    biased.update((r, side, s) for s in range(E) if not lost >> s & 1)
            ia, ib = made[0], made[-1]
            S = [None] * E
            for s, j in enumerate(row):
                if j is not None:
                    if "rest" not in goal[j].made:
                        goal[j].made["rest"] = self.keep({k: c for k, c in goal[j].items() if k != max(goal[j])})
                    rest = goal[j].made["rest"]
                    S[s] = self.pick(rest, ways_for, rank, plan.alt[j] >> 4 & 3) if rest else {}
            starts.append(S)
            start = make(S, "wide", ("s", r)) if any(S) else None
            steps.append(("product", r, ia, ib, square, start, A, B, len(vecs)))
            offer(W[r])
            for v in N[r]:
                if v.key[2] == 0:
                    steps.append(("carry", v.key, len(vecs) - 1, len(vecs)))
                    offer(v)
            for v in N[r]:
                if v.key[2]:
                    keep = set(used)
                    sums[v.key] = [f and self.pick(f, ways_for, rank, 0) for f in v.forms]
                    src = make(sums[v.key], "wide", ("c",) + v.key[1:])
                    used &= keep
                    steps.append(("carry", v.key, src, len(vecs)))
                    offer(v)
        outs = list(prog.outs.items())
        for i in range(0, len(outs), E):            # results that leave the loop, as values that a later product could take
            F = []
            for name, f in outs[i:i + E]:
                h = next((h for shift in range(-3, 6) for h in [self.kernel_form(plan, f, shift)] if h is not None), None)
                if h is None:
                    raise Infeasible(2)
                reps = [x for x in ways_for(h, False) if all(c.denominator == 1 for c in x.values())]
                if not reps:
                    raise Infeasible(2)
                F.append((h, {u: int(c) for u, c in min(reps, key=rank).items()}))
            k = 0 if eng.signed else sum(1 << s for s, (_, f) in enumerate(F) if min(f.values()) < 0)
            at = make([f for _, f in F] + [None] * (E - len(F)), "narrow", ("o", i), k)
            steps.append(("out", i // E, at, [h for h, _ in F] + [None] * (E - len(F)), [f for _, f in F]))
        return dict(steps=steps, vecs=vecs, have=have, lam=lam, where_of=where_of, goal=goal, biased=biased, sore=sore, sums=sums, starts=starts)

    def pick(self, f, ways_for, rank, alt):
        ways = ways_for(f, not self.eager)
        if id(ways) not in self.whole_memo:
            self.whole_memo[id(ways)] = [{u: int(c) for u, c in x.items()} for x in ways if all(c.denominator == 1 and abs(c) <= 100 for c in x.values())]
        reps = sorted(self.whole_memo[id(ways)], key=rank)
        if not reps:
            raise Infeasible(1.2)
        return reps[min(alt, len(reps) - 1)]

    # ---- which steps count, and which rounds go on in the accumulators of an earlier one
    def prune(self, plan, sc):
        vecs, steps = sc["vecs"], sc["steps"]
        made = {}
        for n, s in enumerate(steps):
            if s[0] == "build":
                for i in range(s[5], s[5] + s[6] + len(s[4]) if s[4] or s[6] else s[5] + 1):
                    made[i] = n
            elif s[0] != "out":
                made[s[-1]] = n
        now = {v.key: i for i, v in enumerate(vecs) if v.age == 0 and v.kind != "T"}
        reads = lambda x: [] if x[0] in ("zero", "const") else list(x[1:3]) if x[0] == "p2" else [x[1]]
        live, uses, todo = set(), {}, [n for n, s in enumerate(steps) if s[0] in ("product", "out")]
        while todo:
            n = todo.pop()
            if n in live:
                continue
            live.add(n)
            s = steps[n]
            src = ([s[2], s[3]] + [s[5]] * (s[5] is not None) if s[0] == "product" else [s[2]] if s[0] in ("carry", "out") else
                   reads(s[3]) + [i for t in s[4] if t[0] != "shl" for x in ([t[1], t[2]] if t[0] == "new" else [t[1]]) for i in reads(x)])
            for i in src:
                uses.setdefault(vecs[i].key, []).append((n, i))
                i = now.get(vecs[i].key, i) if vecs[i].age else i
                if i in made:
                    todo.append(made[i])
        sc["steps"] = [s for n, s in enumerate(steps) if n in live]
        sc["uses"], sc["joined"] = uses, {}
        sc["alone"] = {k[1] for k, u in uses.items() if k[0] == "W" and len(u) == 1 and steps[u[0][0]][0] == "carry" and not vecs[u[0][1]].age}     # only carried
        for s in sc["steps"]:
            if s[0] == "product" and s[5] is not None and self.eng.passes and s[1] in plan.join:
                v = vecs[s[5]]
                if v.kind == "W" and v.age == 0 and len(uses[v.key]) == 1:
                    sc["joined"][v.key[1]] = s[1]
        # each carried sum needs constants that no other has spoken for; helped: those that get their own (free: in place of a start from 0)
        basis, sc["helped"] = {}, {}
        for s in sorted((s for s in sc["steps"] if s[0] == "carry"), key=lambda s: s[1][2] > 0):
            for f in sc["sums"].get(s[1]) or [u is not None and {u: 1} for u in vecs[s[2]].vals]:
                if f:
                    row = reduce(lambda r, x: lin(r, {self.ageless(x[0]): Fraction(x[1])}, 1) if self.forms[x[0]][1] else r, f.items(), {})
                    while row and max(row) in basis:
                        row = lin(row, basis[max(row)], -row[max(row)])
                    if row:
                        basis[max(row)] = {u: c / row[max(row)] for u, c in row.items()}
                    elif self.eng.one > 1:          # double-precision floating point: free but for raw limbs
                        sc["helped"][("c",) + s[1][1:]] = not self.eng.raw
                    elif any(c < 0 or self.forms[u][1] for u, c in f.items()):
                        b = steps[made[s[2]]] if s[2] in made else s
                        sc["helped"][("c",) + s[1][1:]] = b[0] == "build" and b[1] == ("c",) + s[1][1:] and b[3] == ("zero",) and \
                            not any(t[0] in ("set", "new") for t in b[4]) and (b[4][0][0] not in ("add", "addx") or b[4][0][2] != 2**self.E - 1)
        return sc

    # ---- sizes of factors, in units of a limb, with raises chosen greedily (realise.py solves this exactly)
    def sizes(self, plan, sc):
        eng, h = self.eng, self.stair
        ops = [(s[1], side, j, f, "s" if s[4] else "ab"[side]) for s in sc["steps"] if s[0] == "product" for side in (0, 1) for j, f in enumerate(s[6 + side]) if f and not (s[4] and side)]
        base = self.ageless
        ops = [(r, side, j, [(base(u), c) for u, c in f.items()], role) for r, side, j, f, role in ops]
        if eng.banded:
            return eng.bands(ops, sc)
        if eng.tight:
            return eng.judge(ops, sc, self)
        flat, stair, size, bad = {}, {}, {}, 0
        if not eng.signed:
            for _ in range(10):
                again = False
                for r, side, j, f, role in ops:
                    if (r, side, j) in sc["biased"]:
                        continue
                    top = max(f, key=lambda x: x[1])
                    width = sum(abs(c) for _, c in f)
                    sg = sum(c * stair.get(u, 0) for u, c in f)
                    short = (width if role == "b" and h else 0) - sg
                    low = sum(c * flat.get(u, 0) + min(c, 0) for u, c in f) + min(sg, 0) * h
                    if (short > 0 and role == "b" and h) or low < 0:
                        if top[1] < 0:
                            return size, 3
                        again = True
                        if short > 0 and role == "b" and h:
                            stair[top[0]] = stair.get(top[0], 0) - (-short // top[1])
                        elif low < 0:
                            flat[top[0]] = flat.get(top[0], 0) - (low // top[1])
                if not again:
                    break
            else:
                bad += 1
        eps = 2 * eng.slack
        for r, side, j, f, role in ops:
            width = sum(abs(c) for _, c in f)
            low = sum(c * flat.get(u, 0) + min(c, 0) for u, c in f)
            sg = sum(c * stair.get(u, 0) for u, c in f)
            if (r, side, j) in sc["biased"]:
                short = low < 0 or (role == "b" and h and sg < width)       # a multiple of p has whole units only
                low, sg = max(low, 0) + short, max(sg, width * (0.7 if width > 1 else 1) + 0.25 * short if role == "b" and h else 0)
            hi = width * (1 + eps) * eng.signed_share if eng.signed else low + width * (1 + eps) + max(sg, 0) * h * (0.45 if role == "a" else 1)
            size[r, side, j] = hi
            if role == "s":
                size[r, 1, j] = hi
            most = self.most[role] / (2 if role == "s" and eng.halved_when_joined and (r in sc["joined"] or r in sc["joined"].values()) else 1)
            bad += max(0, hi / (most * 0.85**self.strict) - 1) if hi > 1.2 else 0
        bad += sum(max(0, sum(map(abs, f.values())) - 3) for s in sc["steps"] if s[0] == "out" for f in s[4])
        if eng.one == 1:                            # sums of columns have to stay within a word
            spread, unit = {}, 2.0**(max(w for row in eng.width for w in row if w) - 63)
            total = lambda f: sum(abs(c) * spread.get(base(u), 0.02 if self.forms[u][1] else unit) for u, c in f.items())
            for _ in range(2):
                for s in sc["steps"]:
                    if s[0] == "product":
                        alpha, beta = self.pr["column", s[4]]
                        for j, u in enumerate(sc["vecs"][s[-1]].vals):
                            if u is not None:
                                spread[base(u)] = alpha + beta * size[s[1], 0, j] * size[s[1], 1, j] + total(sc["starts"][s[1]][j])
            for s in sc["steps"]:
                if s[0] == "carry":
                    bad += sum(max(0, total(f) / eng.wide_limit - 1) for f in sc["sums"].get(s[1]) or [{u: 1} for u in sc["vecs"][s[2]].vals if u is not None] if f)
        if eng.mul_class == "mul":                  # a multiple by the multiplier has to stay within its 52 bits
            have = sc["have"]
            for s in sc["steps"]:
                for t in s[4] if s[0] == "build" else ():
                    if t[0] == "mad":
                        x = t[1]
                        row = have[x[1]] if x[0] == "id" else [have[x[1]][x[2]]] * self.E if x[0] == "bc" else \
                            [None if i is None else (have[x[1]] + have[x[2]] if x[0] == "p2" else have[x[1]])[i] for i in x[-1]]
                        for c, u in zip(t[2], row):
                            if c > 0:
                                bad += max(0, c * (1 + eps + flat.get(base(u), 0) + h * stair.get(base(u), 0)) / self.room - 1)
        bad += sum(max(0, x + h * stair.get(u, 0) - 14) for u, x in flat.items()) + eng.excess(size, plan, sc, self)
        return size, bad

    def price(self, plan, detail=False):
        try:
            sc = self.prune(plan, self.script(plan))
        except Infeasible as x:
            return (BAD * (1 + x.args[0]) + self.floor, None) if not detail else None
        eng, pr, vecs, c = self.eng, self.pr, sc["vecs"], {}

        def pay(d, n=1):
            for k, v in d.items():
                c[k] = c.get(k, 0) + n * v
        wd = lambda i: eng.nwide if vecs[i].wide else eng.nreg
        stored, seen, masks, src = set(), set(), set(), set()

        def source(x):
            if x in src or x[0] in ("zero", "const", "id"):
                return
            src.add(x)
            if x[0] == "bc":
                pay({eng.bcast_class: wd(x[1])})
                if vecs[x[1]].kind != "X" and vecs[x[1]].key not in stored:
                    stored.add(vecs[x[1]].key)
                    pay({"store": wd(x[1])})
            else:
                pay({eng.perm_class(x): wd(x[1])})
        full = 2**self.E - 1
        for s in sc["steps"]:
            if s[0] == "build":
                source(s[3])
                for n, t in enumerate(s[4]):
                    w = wd(s[5] + s[6] + n) if t[0] == "shl" else wd(t[1][1]) if t[0] != "new" else max(wd(t[1][1]), wd(t[2][1]))
                    if t[0] == "shl":
                        pay({"alu" if set(t[1]) <= {0, 1} and len(set(t[1])) == 1 else eng.scale_class: w})
                        continue
                    source(t[1])
                    if eng.packed and vecs[s[5] + s[6] + n].wide:       # narrow vectors are unpacked where they meet wide ones
                        before = s[5] + s[6] + n - 1 if n or s[6] else s[3][1] if len(s[3]) > 1 else None
                        pay(eng.into_wide, (before is not None and not vecs[before].wide) + sum(not vecs[x[1]].wide for x in t[1:2 + (t[0] == "new")]))
                    if t[0] == "new":
                        source(t[2]), pay({eng.add_class: w}), masks.add(t[4])
                    elif t[0] == "mad":
                        pay({eng.add_class if eng.packed else eng.mul_class: w})
                    elif t[0] == "set":
                        masks.add(t[2])
                        pay({"alu": w * (t[1][0] != "pm" or eng.isa == "avx2")})
                    else:
                        masks.add(t[2])
                        pay({eng.add_class: w})
                        pay({"alu": w * (t[2] != full and eng.isa == "avx2")})
                        if len(t) > 3 and (t[1], t[3]) not in src:
                            src.add((t[1], t[3]))
                            pay({eng.add_class if set(t[3]) == {1} else eng.scale_class: w})
            elif s[0] == "product":
                if s[4]:
                    pay(pr["sqr"])
                    if (s[2], "a") in seen or (s[2], "s") in seen:
                        pay(pr["sa"], -1)
                    if (s[2], "b") in seen:
                        pay(pr["sb"], -1)
                    seen.add((s[2], "s"))
                else:
                    pay(pr["mul"])
                    for i, role in ((s[2], "a"), (s[3], "b")):
                        if (i, role) not in seen and not (vecs[i].kind == "X" and vecs[i].key[1] < 0):
                            pay(pr[role])
                            if (i, "s") in seen:
                                pay(pr["s" + role], -1)
                        seen.add((i, role))
                if s[5] is not None:
                    v = vecs[s[5]]
                    if v.kind == "W" and sc["joined"].get(v.key[1]) == s[1] and not v.age:
                        q = next(x for x in sc["steps"] if x[0] == "product" and x[1] == v.key[1])
                        pay(pr["save" + "".join(sorted("ms"[x[4]] for x in (s, q)))], -1)
                    else:
                        pay(pr[("start" if v.wide else "startn") + "s" * s[4]])
            elif s[0] == "out":
                pay({"store": eng.nreg})
            else:
                pay(pr["carry" if vecs[s[2]].wide else "carryn"])
                if eng.two_forms and vecs[s[2]].kind == "W" and vecs[s[2]].key[1] in sc["alone"]:
                    r = vecs[s[2]].key[1]
                    group = [r] + [a for a, b in sc["joined"].items() if b == r]
                    pay(pr["alones" if all(x[4] for x in sc["steps"] if x[0] == "product" and x[1] in group) else "alonem"], -1)
        pay({"alu": eng.nwide * sum(vecs[s[2]].wide and ("c",) + s[1][1:] in sc["helped"] for s in sc["steps"] if s[0] == "carry") if eng.tight else
             eng.nreg * sum(not free for free in sc["helped"].values())})
        size, bad = self.sizes(plan, sc)
        bad = bad if bad > 1e-4 else 0
        if eng.shifted and size:                    # merges that the size of the factors takes from the multiplier, or gives to it
            for s in sc["steps"]:
                if s[0] == "product" and s[1] not in sc["joined"]:
                    group, r = [s], s[1]
                    while r in sc["joined"].values():
                        r = next(a for a, b in sc["joined"].items() if b == r)
                        group.append(next(x for x in sc["steps"] if x[0] == "product" and x[1] == r))
                    n = max(eng.shifted([(size.get((x[1], 0, j), 0), size.get((x[1], 1, j), 0), x[4]) for x in group]) for j in range(self.E))
                    n -= sum(eng.shifted([(eng.typical, eng.typical, x[4]) for x in group[i:i + 2]]) for i in range(max(1, len(group) - 1)))
                    n += sum(eng.shifted([(eng.typical, eng.typical, x[4])]) for x in group[1:-1])
                    pay({"alu": n, "shift": n, "mul": -n})
        masks.discard(full)
        P = max(pipe_bound(c, self.core, eng.lanes), (sum(c.values()) * 1.12) / CORES[self.core][5])
        own = lambda d: pipe_bound(d, self.core, eng.lanes)
        if not hasattr(self, "own"):
            self.own = {k: own(pr[k]) for k in ("mul", "sqr", "carry", "carryn")}
        reads = lambda x: [] if x[0] in ("zero", "const") else list(x[1:3]) if x[0] == "p2" else [x[1]]
        past, ends, lat = [{}, {}], [], self.lat
        for turn in range(5):
            at, now, early = {}, {}, {}
            when = lambda i: at[i] if i in at else past[-vecs[i].age].get(vecs[i].key, 0) if vecs[i].age else -999
            for s in sc["steps"]:
                if s[0] == "build":
                    got = lambda x: max([when(i) for i in reads(x)], default=-999) + (0 if x[0] == "id" else lat["load"] if x[0] == "bc" else lat["perm"])
                    t = got(s[3])
                    if s[6]:
                        at[s[5]] = t
                    for k, y in enumerate(s[4]):
                        if y[0] != "shl":
                            t = max(t, got(y[1]) + lat["alu"] * (len(y) > 3 and y[0] != "new") - lat["alu"] * (y[0] == "set" and y[1][0] == "pm"), got(y[2]) if y[0] == "new" else -999)
                        t += lat["mul" if y[0] == "mad" else "alu"]
                        at[s[5] + s[6] + k] = t
                    continue
                if s[0] == "out":
                    continue
                if s[0] == "product":
                    kind = "sqr" if s[4] else "mul"
                    t = max(when(s[2]) + max(pr["lsqr" if s[4] else "la"], self.own[kind]), when(s[3]) + max(pr["lsqr" if s[4] else "lb"], self.own[kind]))
                    if s[5] is not None:
                        v = vecs[s[5]]
                        joined = v.kind == "W" and not v.age and sc["joined"].get(v.key[1]) == s[1]
                        t = max(t, when(s[5]) + (max(self.own[kind], pr["lmm"] - pr["lmul"]) if joined else pr["lstart"]))
                else:
                    t = when(s[2]) + max(pr["lcarry"], 0.5 * self.own["carry"])
                at[s[-1]] = now[vecs[s[-1]].key] = t
            past.append(now)
            ends.append(max(now.values()))
        L = (ends[-1] - ends[1]) / 3
        T = (P**6 + L**6)**(1 / 6) + 0.12 * self.unit["alu"] * sum(c.values()) + 2 * max(0, len(masks) + eng.masks - 7) + ((50 + 200 * bad) * max(1, P / 300) if bad else 0)
        if detail:
            return dict(T=T, P=P, L=L, counts=c, size=size, bad=bad, script=sc, masks=len(masks))
        return T, (P, L, bad, sc["sore"])

    # ---- search
    def offsets(self, res, R):
        """The earliest times with the given residues modulo R, or None."""
        time = list(res)
        for _ in range(3 * self.k):
            moved = False
            for j, deps in enumerate(self.deps):
                need = max([time[i] - R * age + 1 for i, age in deps], default=0)
                if time[j] < need:
                    time[j] += -(-(need - time[j]) // R) * R
                    moved = True
                    if time[j] >= 3 * R:
                        return None
            if not moved:
                return time
        return None

    def packings(self, R, count=24, tries=60000):
        """Ways to put the multiplications into R rounds, those with the cheapest rounds first."""
        k, E, sq = self.k, self.E, [x[2] for x in self.prog.products]
        own = lambda d: pipe_bound(d, self.core, self.eng.lanes)
        cm, cs = own({c: self.pr["mul"].get(c, 0) + self.pr["a"].get(c, 0) + self.pr["b"].get(c, 0) for c in self.pr["mul"]}), own(self.pr["sqr"])
        found, rnd = {}, random.Random(R)

        def see(res):
            time = self.offsets(res, R)
            if time and len(set(res)) == R:
                key = min(tuple((x - s) % R for x in res) for s in range(R))
                cost = sum(cs if all(sq[j] for j in range(k) if res[j] == r) else cm for r in range(R)) + 0.01 * cm * sum(t // R for t in time)
                if key not in found or cost < found[key][0]:
                    found[key] = cost, time
                return cost
        marks = [m for m in self.prog.marks if m is not None]
        if len(marks) == k and all(f.lanes and f.lanes <= E for f in self.prog.fs) and sum(f.rounds_text for f in self.prog.fs) == R:
            base, res = 0, []
            for f, (lo, hi) in zip(self.prog.fs, self.prog.spans):
                n = f.rounds_text
                res += [base + (m - 1) % n for m in marks[lo:hi]]
                base += n
            see(res)
            found = {key: (c - 0.05 * cm, t) for key, (c, t) in found.items()}
        early = [0] * k                             # the earliest times if rounds had room for all
        for n in range(3 * k):
            new = [max([0] + [early[i] - R * age + 1 for i, age in deps]) for deps in self.deps]
            if new == early:
                break
            early = new
        else:
            return []
        after = [[(j, age) for j, deps in enumerate(self.deps) for i2, age in deps if i2 == i] for i in range(k)]
        below = [0] * k
        for j in reversed(range(k)):
            below[j] = max([below[i] + 1 for i, age in after[j] if age == 0 and i > j], default=0)

        def listed():
            """Products one by one, those with the longest tail first, each as early as there is room."""
            time, load = {}, [0] * R
            while len(time) < k:
                ready = [j for j in range(k) if j not in time and all(age or i in time for i, age in self.deps[j])]
                j = max(ready, key=lambda j: below[j] - early[j] + 2.5 * rnd.random())
                lo = max([early[j]] + [time[i] - R * age + 1 for i, age in self.deps[j] if i in time]) + (rnd.random() < 0.15)
                hi = min([lo + R - 1] + [time[i] + R * age - 1 for i, age in after[j] if i in time])
                t = next((t for t in range(lo, hi + 1) if load[t % R] < E), None)
                if t is None:
                    return None
                time[j], load[t % R] = t, load[t % R] + 1
            return [time[j] % R for j in range(k)]
        for _ in range(tries // (20 * k)):          # a list schedule, then a walk among packings
            res = next((x for x in (listed() for _ in range(40)) if x), None)
            cost = res and see(res)
            for _ in range(20 * k if cost else 0):
                new, j = list(res), rnd.randrange(k)
                new[j] = rnd.randrange(R)
                same = [i for i in range(k) if i != j and res[i] == new[j]]
                if len(same) == E:
                    new[rnd.choice(same)] = res[j]
                c = see(new)
                if c and c <= cost + 0.3 * cm * rnd.random()**3:
                    res, cost = new, c
        return [t for _, t in sorted(found.values())[:count]]

    def first(self, rounds, loads, mad, time=None):
        """As the text has it: the values that it names inside factors are carried as soon as they are complete."""
        k, q = self.k, Plan()
        if time is None:
            time = list(range(k)) if self.E == 1 else (self.packings(rounds, 1, 6000) or [None])[0]
            if time is None:
                return None
        q.rounds, q.loads, q.mad, q.time, q.slot = rounds, loads, mad, list(time), [0] * k
        for r in range(rounds):
            here = [j for j in range(k) if time[j] % rounds == r]
            for j, s in zip(here, random.sample(range(self.E), len(here))):
                q.slot[j] = s
        q.goal, q.scale, q.swap, q.split, q.alt = [None] * k, [Fraction(1)] * k if self.eng.tight else list(self.prog.written), [False] * k, [0] * k, [0] * k
        q.carry, q.extra, q.plain, q.join = [True] * rounds, [[] for _ in range(rounds)], set(), set(range(rounds))
        q.bias = set() if self.eng.signed or not self.eng.biases else {(r, s) for r in range(rounds) for s in (0, 1)}
        for n, c in self.prog.carried if self.eng.bare else [(n, Fraction(1)) for n in self.prog.factors]:
            f = {("p", n, 0): 1} if isinstance(n, int) else self.prog.named[n]
            last = max((time[a[1]] - rounds * a[2] for a in f if a[0] == "p"), default=-1 if self.eng.bare else None)
            if isinstance(n, int) or ((len(f) > 1 or self.eng.tight and abs(max(f.values())) != 1) and last is not None and n in self.names):
                row = q.extra[last % rounds]
                if not row or None not in row[-1]:
                    row.append([None] * self.E)
                row[-1][row[-1].index(None)] = [n, c]
        for _ in range(3 * k * self.eng.bare):
            self.off = {}
            self.price(q)
            j = next((j for j, m in self.off.items() if m != 1 and j not in self.prog.aside), None)
            if j is None:
                break
            q.scale[j] /= self.off[j]
        for j in [j for j in range(k) if self.eng.tight and self.prog.written[j] != 1] * 2:         # the multiples of the text, where they help
            n = q.copy()
            n.scale[j] = self.prog.written[j]
            q = n if self.price(n)[0] < self.price(q)[0] else q
        return q

    def fits(self, q):
        R = q.rounds
        return all(q.time[x[1]] - R * x[2] < q.time[j] for j, (a, b, _) in enumerate(self.prog.products) for x in list(a) + list(b) if x[0] == "p") and \
            len({t % R for t in q.time}) == R

    def flip(self, q, j):
        """Turns the sign of what the accumulator of j holds, with the lone products that it stands on."""
        q.scale[j] = -q.scale[j]
        for a in self.prog.named[q.goal[j]] if q.goal[j] else ():
            if a[0] == "p" and a[1] != j and not q.goal[a[1]] and random.random() < 0.7:
                q.scale[a[1]] = -q.scale[a[1]]

    def change(self, q, sore=()):
        q, k, R, E = q.copy(), self.k, q.rounds, self.E
        j, r, x = random.randrange(k), random.randrange(R), random.random()
        if sore and random.random() < 0.15:         # a negation: turn the product, its split, or a value that it reads
            j, y = random.choice(sore), random.random()
            if y < 0.4:
                self.flip(q, j)
            elif y < 0.55:
                q.split[j] ^= 1
            elif y < 0.8 and self.deps[j]:
                self.flip(q, random.choice(self.deps[j])[0])
            else:
                near = [x for i, _ in self.deps[j] for row in q.extra[q.time[i] % R] for x in row if x]
                if not near:
                    return None
                x = random.choice(near)
                x[1] = -x[1]
            return q
        if x < 0.16:
            t, s = q.time[j] + random.choice((-1, 1, 0, 0, 0, 0, 0, 0, -2, 2) if E > 1 else (-1, 1, -2, 2, -3, 3)), random.randrange(E)
            other = [i for i in range(k) if i != j and q.time[i] % R == t % R and q.slot[i] == s]
            if t < 0 or t >= 3 * R:
                return None
            if other:
                i = other[0]
                q.time[i], q.slot[i] = q.time[i] + q.time[j] - t, q.slot[j]
                if q.time[i] < 0:
                    return None
            was = q.time[j] % R
            q.time[j], q.slot[j] = t, s
            if not self.fits(q):
                return None
            if E == 1:                              # what belongs to the round of a product goes with it
                turn = {was: t % R, t % R: was}
                for f in (q.carry, q.extra):
                    f[was], f[t % R] = f[t % R], f[was]
                q.bias, q.plain, q.join = {(turn.get(a, a), b) for a, b in q.bias}, {turn.get(a, a) for a in q.plain}, {turn.get(a, a) for a in q.join}
            if min(q.time) >= R:
                q.time = [t - R for t in q.time]
        elif x < 0.34:
            q.goal[j] = random.choice(self.goals[j])
            if q.goal[j] and random.random() < 0.7:
                c = self.prog.named[q.goal[j]]["p", j, 0]
                q.scale[j] = random.choice((Fraction(1), Fraction(-1), 1 / Fraction(c), -1 / Fraction(c)))
            elif not q.goal[j]:
                q.scale[j] = Fraction(random.choice((1, -1)))
        elif x < 0.44:
            q.scale[j] = -q.scale[j] if random.random() < 0.5 else random.choice(SCALES[:14]) if random.random() < 0.5 else q.scale[j] * random.choice((2, Fraction(1, 2), 3, Fraction(1, 3), 4, Fraction(1, 4)))
        elif x < 0.49:                              # the products that a goal stands on take the scale that it wants of them
            if not q.goal[j]:
                return None
            if random.random() < 0.5:
                q.scale[j] = -q.scale[j]
            for a, c in self.prog.named[q.goal[j]].items():
                if a[0] == "p" and a[1] != j and not q.goal[a[1]] and random.random() < 0.8:
                    q.scale[a[1]] = q.scale[j] * c
        elif x < 0.54:
            q.swap[j] = not q.swap[j]
        elif x < 0.60:
            q.split[j] = q.split[j] ^ 1 if random.random() < 0.6 else random.randrange(8)
        elif x < 0.67:
            q.alt[j] = q.alt[j] & ~(3 << 2 * random.randrange(3)) if random.random() < 0.5 else q.alt[j] ^ 1 << random.randrange(6)
        elif x < 0.75:
            q.carry[r] = self.eager or not q.carry[r]
        elif x < 0.87:
            here = [i for i in range(k) if q.time[i] % R == r]
            names = [n for i in here for n in self.within[i]] + here        # values that this round completes
            names = [n for n in names if isinstance(n, int) or max(self.latest(q, n, r) or [0]) // ROUND == 3 * AGE // ROUND + r]
            if random.random() < 0.2:               # or a value of an earlier round, which waits for a free slot
                names = list(range(k)) + self.names[1:]
            new = lambda: [random.choice(names), random.choice(SCALES[:2] * 4 + SCALES[:10])]
            y = random.random()
            if q.extra[r] and y < 0.25:
                q.extra[r].pop(random.randrange(len(q.extra[r])))
            elif q.extra[r] and y < 0.8:
                random.choice(q.extra[r])[random.randrange(E)] = new() if random.random() < 0.8 else None
            elif len(q.extra[r]) < 3:
                own = [None] * E                    # as the products of the round, with one slot changed
                for i in range(k):
                    if q.time[i] % R == r:
                        own[q.slot[i]] = [q.goal[i] if q.goal[i] else i, q.scale[i]]
                own[random.randrange(E)] = new()
                q.extra[r].append(own)
                if random.random() < 0.5 and not self.eager:
                    q.carry[r] = False
        elif x < 0.95:
            if self.eng.signed or not self.eng.biases:
                return None
            q.bias ^= {(r, random.randrange(2))}
        elif x < 0.975:
            q.plain ^= {r}
        else:
            q.join ^= {r}
        return q

    def search(self, rounds, loads=1, mad=True, steps=4000, seed=0, start=None, late=None, hot=0.03, finish=True):
        """The best plans met, cheapest first: (cost, plan)."""
        random.seed(seed)
        self.late, self.effort = 0.3 if late is None else late, 150
        q = start or self.first(rounds, loads, mad)
        if q is None:
            return []
        (cost, info), found = self.price(q), {}
        if info and not info[2]:
            found[round(info[0], 2), round(info[1], 1)] = (cost, q)
        sore = info[3] if info else ()
        for n in range(steps):
            heat = hot * (0.0015 / hot)**(n / steps)
            new = self.change(q, sore)
            while new is not None and random.random() < 0.3:
                new = self.change(new, sore)
            if new is None:
                continue
            c, info = self.price(new)
            if c < cost or random.random() < math.exp((cost - c) / (heat * min(cost, 600 * (1 + 2 * self.eng.tight)))):
                q, cost, sore = new, c, info[3] if info else ()
                if info and not info[2]:
                    key = (round(info[0], 2), round(info[1], 1))
                    if key not in found:
                        found[key] = (c, q)
        out = sorted(found.values(), key=lambda x: x[0])[:12]
        if out and finish:
            self.effort = 2000
            out = sorted(((self.price(q)[0], q) for _, q in out), key=lambda x: x[0])
            out = [self.polish(*out[0])] + out[1:]
        return out

    def race(self, rounds, loads, mad, steps, seed, late=0.3, share=(0, 1)):
        """Short searches from many packings; the better half goes on, each time twice as long. share (i, n): every n-th packing from the i-th."""
        random.seed(seed)
        times = [None] * 6 if self.E == 1 else self.packings(rounds)[share[0]::share[1]]
        field = [(0, self.first(rounds, loads, mad, t)) for t in times * (2 if 0 < len(times) < 4 else 1)]
        stages = max(1, len(field)).bit_length()
        best = []
        for n in range(stages):
            each = max(300, steps // stages // max(1, len(field)))
            runs = [self.search(rounds, loads, mad, each, (seed, n, i).__hash__(), q, late, 0.03 if n == 0 else 0.015, n == stages - 1) for i, (_, q) in enumerate(field)]
            best = sorted((x for r in runs for x in r), key=lambda x: x[0])
            field = sorted((r[0] for r in runs if r), key=lambda x: x[0])[:max(1, len(field) // 2)]
        return best

    def polish(self, cost, q, price=None):
        """Single changes of signs, roles, biases, carries and goals, as long as one gains."""
        def near(q):
            for j in range(self.k):
                for f, g in (("swap", lambda v: not v), ("split", lambda v: v ^ 1), ("scale", lambda v: -v), ("alt", lambda v: 0), ("goal", lambda v: None)):
                    n = q.copy()
                    getattr(n, f)[j] = g(getattr(n, f)[j])
                    yield n
                for name in self.goals[j][1:]:
                    for c in (1, -1):
                        n = q.copy()
                        n.goal[j], n.scale[j] = name, c * abs(q.scale[j] * (self.prog.named[q.goal[j]]["p", j, 0] if q.goal[j] else 1) / self.prog.named[name]["p", j, 0])
                        yield n
                for v in (2, 4, 6):
                    n = q.copy()
                    n.split[j] = n.split[j] & 1 | v
                    yield n
            for r in range(q.rounds):
                for f in ("plain", "join"):
                    n = q.copy()
                    setattr(n, f, getattr(n, f) ^ {r})
                    yield n
                for side in (0, 1):
                    n = q.copy()
                    n.bias ^= {(r, side)}
                    if not self.eng.signed and self.eng.biases:
                        yield n
                n = q.copy()
                n.carry[r] = not n.carry[r]
                yield n
                for i, row in enumerate(q.extra[r]):
                    n = q.copy()
                    del n.extra[r][i]
                    yield n
                    for s, x in enumerate(row):
                        if x:
                            n = q.copy()
                            n.extra[r][i][s] = [x[0], -x[1]]
                            yield n
        again = True
        while again:
            again = False
            for n in near(q):
                c, info = self.price(n)
                if info and not info[2] and (price or c < cost - 1e-9):
                    c = price(n) if price else c
                    if c < cost - 1e-9:
                        cost, q, again = c, n, True
                        break
        return cost, q
