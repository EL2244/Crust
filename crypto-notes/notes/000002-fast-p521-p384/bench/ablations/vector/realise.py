"""A plan as a graph: constants solved, ranges closed over the loop, and tests of the numbers against the formula."""
import random
from fractions import Fraction
from ssa import ANY, ONE, Graph, Refused, Rng, run
from plan import AGE, ROUND, Vec
import solve


class Kernel:
    def __init__(self, planner, plan):
        self.pl, self.plan, self.eng, self.prog = planner, plan, planner.eng, planner.prog
        self.sc = planner.prune(plan, planner.script(plan))
        self.size = planner.sizes(plan, self.sc)[0] or {}
        # engines with bands: where the limbs of each vector are centred, by slot; raw engines: the sums of the coefficients of a factor
        self.level(self.eng.refine(self.sc) if self.eng.banded else {})

    def level(self, level):
        planner, self.centre, self.sums = self.pl, {}, {}
        for v in self.sc["vecs"]:
            if v.kind in "NX" and not v.age:
                self.centre[("c",) + v.key[1:] if v.kind == "N" else ("x",) + v.key] = [u is not None and level.get(planner.ageless(u), 0) or 0 for u in v.vals]
        for s in self.sc["steps"]:
            if s[0] == "build" and s[9]:
                later = [Fraction(1, 2**sum(t[1][j] for t in s[4] if t[0] == "shl")) for j in range(planner.E)]       # shifts that the constant undergoes
                self.centre[("z",) + s[1]] = [level.get(("bias", s[1][1], "abo".index(s[1][0]), j), 0) * later[j] for j in range(planner.E)]
                self.sums[("z",) + s[1]] = [sum(f.values()) * x if f else 0 for f, x in zip(s[8], later)]

    def graph(self, known=None, state=None, caps=None, lenient=False, hold=False):
        """state: ranges of the carried registers; caps: bounds of the factors by round and side, to which hold holds them."""
        eng, sc, E = self.eng, self.sc, self.pl.E
        vecs, L = sc["vecs"], range(eng.lanes)
        g = Graph(eng.lanes, eng.isa, known)
        g.slot, g.same, g.lenient, g.hold = eng.slot, eng.copies > 1, lenient, hold
        g.centre, g.sums, g.shared, g.in_turn = self.centre, self.sums, self.helped | set(sc["helped"]), eng.one > 1
        g.fresh = state is None
        regs, aged, self.factors = {}, {}, {}
        self.regs = regs
        now = {v.key: i for i, v in enumerate(vecs) if v.age == 0 and v.kind != "T"}
        wd = lambda i: eng.nwide if vecs[i].wide else eng.nreg
        pad = lambda x, n: list(x) + [None] * (n - len(x))
        mask = lambda k: None if k == 2**E - 1 else eng.mask([s for s in range(E) if k >> s & 1])

        def carried(key, age, wide):
            if (key, age) not in aged:
                rng = lambda r: (state or {}).get((key, age, r)) or eng.start_range(g, r, wide, ("c",) + key[1:])
                aged[key, age] = [g.state(rng(r), (key, age, r)) for r in range(eng.nwide - eng.loose if wide else eng.nreg)]
                for v in aged[key, age]:
                    v.m52 = eng.loose and not wide
                if age > 1:
                    carried(key, age - 1, wide)
            return aged[key, age]

        def get(i):
            v = vecs[i]
            if i not in regs:
                regs[i] = [g.input(eng.input_range(g, v.key, r), (v.key, r)) for r in range(eng.nreg)] if v.kind == "X" else carried(v.key, v.age, v.wide) + [None] * (eng.loose and v.wide)
                for x in regs[i] * (eng.loose and v.kind == "X"):
                    x.m52 = True
            return regs[i]

        def src(x, n):
            if x[0] == "zero":
                return [None] * n
            a = fit(get(x[1]), n) if eng.loose else get(x[1])
            if x[0] == "p2" and len(a) != len(get(x[2])):
                a, b = (eng.widen(y, g) if len(y) < eng.nwide else y for y in (a, get(x[2])))
                return [(u or v) and g.perm2(u or g.zero(), v or g.zero(), eng.move(x[3])) for u, v in (eng.alike(g, *y) for y in zip(a, b))]
            if x[0] == "bc":
                a = [v and eng.bcast(g, v, x[2]) for v in a]
            elif x[0] == "pm":
                a = [v and g.perm(v, eng.move(x[2])) for v in a]
            elif x[0] == "p2":
                b = get(x[2])
                m = max(len(a), len(b))
                a = [(u or v) and g.perm2(u or g.zero(), v or g.zero(), eng.move(x[3])) for u, v in (eng.alike(g, *y) for y in zip(pad(a, m), pad(b, m)))]
            return fit(a, n)
        fit = lambda a, n: list(a) if len(a) >= n else eng.widen(a, g)
        own = lambda tag: [g.unknown([(tag, ("own", r), l) if eng.pos[r][l] is not None else None for l in L]) for r in range(eng.nreg)]
        blank = lambda a, lanes: [v and g.narrow_to(v, [ANY if l in lanes else x for l, x in enumerate(v.r)]) for v in a] if lanes else a
        loose, blanked, idle = {}, {}, {}           # idle: the lanes of a factor that no product reads
        for s in sc["steps"]:
            for side in (0, 1) if s[0] == "product" else ():
                idle[s[2 + side]] = idle.get(s[2 + side], set(L)) & {l for l in L if s[6 + side][eng.slot(l)] is None}
        made = {i: s for s in sc["steps"] if s[0] == "build" for i in range(s[5], s[5] + s[6] + len(s[4]))}
        reads = lambda x: [] if x[0] in ("zero", "const") else list(x[1:3]) if x[0] == "p2" else [x[1]]

        def rounds_in(i):
            """The rounds whose products enter vector i by linear steps alone."""
            if i not in made:
                return {vecs[i].key[1]} if vecs[i].kind == "W" else set()
            s = made[i]
            return set().union(*(rounds_in(k) for x in [s[3]] + [y for t in s[4] if t[0] != "shl" for y in t[1:2 + (t[0] == "new")]] for k in reads(x) if k < i))
        fed = set().union(*(rounds_in(s[2]) for s in sc["steps"] if s[0] == "carry"))
        g.idle = {("p", s[1]) for s in sc["steps"] if s[0] == "product" and s[1] not in fed}        # products that only start others need no constants
        plain, as_words, unread = src, [False], set()
        read = {k for s in made.values() for x in [s[3]] + [y for t in s[4] if t[0] != "shl" for y in t[1:2 + (t[0] == "new")]] for k in reads(x)}

        def src(x, n, mad=False):                   # raw limbs are their own patterns, and are summed as integers on the way to a carry
            return blank([eng.integer(g, v) for v in plain(x, n)] if as_words[0] and not mad else plain(x, n), unread)
        for s in sc["steps"]:
            if s[0] == "build":
                _, key, kind, base, st, first, lead, lat, target, bias = s
                unread.clear()                      # sums of double-precision values need not be exact in lanes that nothing reads
                if eng.one > 1 and not read.intersection(range(first, first + lead + len(st))):
                    unread.update(l for l in L if target[eng.slot(l)] is None)
                n, as_words[0] = wd(base[1]) if len(base) > 1 else eng.nreg, eng.raw and kind == "wide"
                acc = eng.nothing(g, ("z",) + key, {l for l in L if target[eng.slot(l)] is not None}) if base[0] == "const" else src(base, n)
                if sc["helped"].get(key) and not eng.tight and eng.one == 1:
                    acc, base = own(key), ("const",)
                if lead:
                    regs[first] = acc
                terms = [(1, acc)] if base[0] != "zero" else []
                for m, t in enumerate(st):
                    if eng.loose and kind == "wide" and t[0] != "set":
                        vecs[first + lead + m].wide = True
                    n = max(wd(first + lead + m), len(acc))
                    acc = fit(acc, n)
                    if t[0] == "shl":
                        acc = [eng.times_two(g, a, eng.spread(t[1])) for a in acc]
                    elif t[0] == "mad":
                        if kind == "wide" and eng.packed:
                            vecs[first + lead + m].wide = True
                            acc = eng.times_into(g, fit(acc, eng.nwide), src(t[1], eng.nreg), eng.spread(t[2]))
                        else:
                            acc = [eng.times_small(g, a, b, eng.spread(t[2]), *[True] * as_words[0]) for a, b in zip(acc, src(t[1], n, True))]
                    elif t[0] == "new":
                        acc = [eng.anew(g, a, x, y, t[3], mask(t[4])) for a, x, y in zip(acc, src(t[1], n), src(t[2], n))]
                    elif t[0] == "set" and t[1][0] == "pm" and eng.isa != "avx2":
                        k = mask(t[2])
                        acc = [eng.put(g, a, None, k) if b is None else g.perm(b, eng.move(t[1][2]), k, None if g.is_zero(a) else a) for a, b in (eng.alike(g, *x) for x in zip(acc, fit(get(t[1][1]), n)))]
                    elif t[0] == "set":
                        acc = [eng.put(g, a, b, mask(t[2])) for a, b in zip(acc, src(t[1], n))]
                    else:
                        y, sign = src(t[1], n), 1 if t[0][:3] == "add" else -1
                        if len(t) > 3:
                            y = [eng.times_two(g, b, eng.spread(t[3])) for b in y]
                        acc = [eng.plus(g, a, b, sign, mask(t[2])) for a, b in zip(acc, y)]
                        if terms is not None and mask(t[2]) is None:
                            terms.append((sign, y))
                            regs[first + lead + m] = acc
                            continue
                    terms = [(1, acc)]
                    regs[first + lead + m] = acc
                loose[first + lead + len(st) - 1] = terms       # a start may be handed over as its terms
            elif s[0] == "product":
                if s[1] in sc["joined"]:
                    continue
                terms, start, q = [], [], s
                while q:
                    pair = []
                    for side in (0, 1)[:2 - q[4]]:
                        a = blanked.setdefault(q[2 + side], blank([x or g.zero() for x in get(q[2 + side])], idle[q[2 + side]]))
                        if eng.raw:
                            a = g.settle(a, eng.weights(), ("factor", q[1], side))
                        self.factors[q[1], side] = a
                        if q[4] and any(x[0] == "product" and not x[4] and x[2] == q[2] for x in sc["steps"]):
                            g.memo[("also a",) + tuple(v.id for v in a)] = True     # a square may use what the role a prepares
                        pair.append((a, caps[q[1], side]))
                    terms.append((pair[0][0], pair[-1][0], pair[0][1], pair[-1][1]))
                    i, r, q = q[5], q[1], None
                    if i is not None:
                        v = vecs[i]
                        if v.kind == "W" and not v.age and sc["joined"].get(v.key[1]) == r:
                            q = next(x for x in sc["steps"] if x[0] == "product" and x[1] == v.key[1])
                        else:
                            start = [(sg, fit(w, eng.nwide)) for sg, w in loose.get(i) or [(1, get(i))]]
                alone = {"alone": s[1] in sc["alone"]} if eng.two_forms else {}
                regs[s[-1]] = eng.product(g, terms[::-1], start, ("p", s[1]), **alone)
            elif s[0] == "out":
                for r, x in enumerate(get(s[2])):
                    for l in L:
                        if x.r[l] is not ANY and eng.pos[r][l] is not None and not eng.signed and eng.one == 1:
                            g.need(x.r[l], 0, eng.most("b")[r][l], "out")
                    g.close(g.state((state or {}).get((("O", s[1]), 0, r)) or x.r, (("O", s[1]), 0, r)), x)
            else:
                tag, w = ("c",) + s[1][1:], get(s[2])
                if eng.tight:                       # these engines add such constants themselves
                    g.helped = self.helped | set(sc["helped"])
                elif (tag in self.helped and tag not in sc["helped"] and (eng.raw or eng.one == 1)) or sc["helped"].get(tag) is False:      # a sum whose constants are all spoken for gets some of its own
                    w = [k if x is None else g.add(eng.integer(g, x) if eng.raw else x, k) for x, k in zip(w, own(tag))] + list(w[eng.nreg:])
                empty = {l for l in L if vecs[s[3]].forms[eng.slot(l)] is None}
                thin = eng.cheap_narrow and len(w) < eng.nwide
                out = eng.carry_narrow(g, blank([x or g.zero() for x in w], empty), tag) if thin else eng.carry(g, blank(fit(w, eng.nwide), empty), tag)
                out = out if eng.raw else g.settle(out, eng.weights(), tag)
                out = [g.narrow_to(v, [ANY if l in empty else x for l, x in enumerate(v.r)]) for v in out]
                regs[s[3]] = out if known is not None or eng.bare else self.declare(g, out, tag)
        for (key, age), vs in aged.items():
            for v, out in zip(vs, aged[key, age - 1] if age > 1 else pad(regs[now[key]], len(vs))):
                g.close(v, out or g.zero())
        fixed = {v.id for v, (key, r) in g.inputs if key[1] < 0}
        if fixed and (known is not None or lenient):
            g.hoist(fixed)
        return g

    def declare(self, g, regs, tag):
        """Carried limbs, in which one unknown takes the place of all that the inner constants add."""
        eng, out = self.eng, []
        for r, v in enumerate(regs):
            rs = []
            for l, x in enumerate(v.r):
                mine = x is not ANY and {s: c for s, c in x.k.items() if s not in g.outer}
                if mine:
                    room, (lo, hi) = g.rooms.get((tag, r)) or g.rooms.get(tag) or (eng.room, eng.carry_room(r, l))
                    phi = g.name((tag, "phi", r, l))
                    g.unknowns[phi] = (1, lo - x.lo + room, max(hi - (x.hi - 2**eng.width[r][l]) - room, lo - x.lo + room + 300))
                    g.outer.add(phi)
                    g.need(Rng(0, 0, {**mine, phi: -1.0}), -room, room, "link")
                    x = Rng(x.lo - room, x.hi + room, {**{s: c for s, c in x.k.items() if s in g.outer}, phi: 1.0})
                rs.append(x)
            out.append(g.narrow_to(v, rs))
        return out

    def open_graph(self, caps, hold):
        state = None
        for n in range(5):
            g = self.graph(None, state, caps, lenient=n < 4, hold=hold)
            state = {key: out.r for _, out, key in g.carried}
        return g, state

    def first_caps(self, more=1.0):
        eng, caps = self.eng, {}
        for s in self.sc["steps"]:
            if s[0] == "product":
                for side in (0, 1):
                    most = eng.most("s" if s[4] else "ab"[side])
                    caps[s[1], side] = [[min(most[r][l], int(2**(eng.width[r][l] or 0) * (more + self.size.get((s[1], side, eng.slot(l)), 1)))) for l in range(eng.lanes)] for r in range(eng.nreg)]
        return caps

    def count(self):
        """The graph with its constants open: enough to count and to model."""
        return self.graph(None, None, self.first_caps(0.05), lenient=True)

    def relevel(self, caps):
        """Where the centres of carried limbs can't be chosen freely, the levels are found again from where they fell."""
        eng, vecs = self.eng, self.sc["vecs"]
        for turn in range(8):
            try:
                return self.open_graph(caps, False)
            except Refused:
                pass
            state = None
            for n in range(3):
                state = {key: out.r for _, out, key in self.graph(None, state, caps, lenient=True).carried}
            frac = {self.pl.ageless(u): ([(x.r[l].lo + x.r[l].hi) / 2 / eng.one / 2**eng.width[r][l] % 1 for r, x in enumerate(self.regs[s[3]])],
                                         max((x.r[l].hi - x.r[l].lo) / 2 / eng.one / 2**eng.width[r][l] for r, x in enumerate(self.regs[s[3]])) + 0.001)
                    for s in self.sc["steps"] if s[0] == "carry" for j, u in enumerate(vecs[s[3]].vals) if u is not None for l in eng.lanes_of(j)[:1]}
            self.level(eng.refine(self.sc, frac, turn))

    def solve(self):
        while True:
            try:
                return self.solve_once()
            except solve.NoConstant as x:
                if x.args[1] in self.helped or x.args[1][0] != "c":
                    raise
                self.helped = self.helped | {x.args[1]}
            except Refused as x:                    # sums of either sign of the same products can't share their constants
                built = {("c",) + s[1][1:] for s in self.sc["steps"] if s[0] == "carry" and s[1][2]}
                if not self.eng.helps or built <= self.helped or "no constants for" not in str(x):
                    raise
                self.helped = self.helped | built

    helped = frozenset()

    def solve_once(self):
        eng, caps = self.eng, self.first_caps()
        if eng.banded and eng.natural:
            self.relevel(caps)
        value = lambda x, known: int(sum(Fraction(c) * known.get(s, 0) for s, c in x.k.items()))
        for attempt in range(4):
            g, state = self.open_graph(caps, False)
            fixed = solve.outer(g)
            if fixed is None:
                raise Refused("no raises fit")
            found = {k: [[0 if x is ANY else max(x.hi + value(x, fixed), -x.lo - value(x, fixed)) // eng.one for x in v.r] for v in a] for k, a in self.factors.items()}
            more = lambda x: x + (x >> 5 - attempt) + int(4 * eng.room)
            caps = {k: [[more(x) for x in row] for row in a] for k, a in found.items()}
            g, state = self.open_graph(caps, True)
            fixed = solve.outer(g)
            if fixed is not None:
                break
        else:
            raise Refused("no raises fit the bounds of the factors")
        try:
            known = solve.inner(g, eng.p, fixed)
        except Refused as x:                        # carried sums that share their constants: the raises again, under all conditions at once
            if eng.bare or eng.tight or isinstance(x, solve.NoConstant):
                raise
            for loose in (0, 1):
                fixed = solve.outer(g, joint=True)
                if fixed is not None:
                    break
                caps = {k: [[x + (2**w if w and x else 0) for x, w in zip(row, ws)] for row, ws in zip(a, eng.width)] for k, a in caps.items()}
                g, state = self.open_graph(caps, True)
            if fixed is None:
                raise
            known = solve.inner(g, eng.p, fixed)
        known.update(g.choices)
        inv = pow(ONE * eng.scale, -1, eng.p)
        self.offset = {}
        by = {}
        for (key, age, r), rs in state.items():
            by.setdefault((key, age), {})[r] = rs
        for v, (key, r) in g.inputs:
            by.setdefault((key, 0), {})[r] = v.r
        for k, rs in by.items():
            self.offset[k] = [sum(w * c * (1 if s == 1 else known.get(s, 0)) for r, l, w in place if rs[r][l] is not ANY for s, c in rs[r][l].e.items()) * inv % eng.p
                              for place in eng.weights(k[0][0] == "W")]
        st = {k: [x if x is ANY else x.fixed(known) for x in v] for k, v in state.items()}
        for _ in range(6):
            g = self.graph(known, st, caps)
            out = {key: y.r for _, y, key in g.carried}
            if all(b is ANY or (a is not ANY and a.inside(b)) for k in out for a, b in zip(out[k], st[k])):
                self.g, self.known = g, known
                return g
            st = {k: [ANY if a is ANY or b is ANY else a.join(b) for a, b in zip(out[k], st[k])] for k in out}
        raise Refused("the ranges of the loop do not close")

    # ---- numbers
    def case(self, turns, seed, edge=0.0):
        """Words for the carried registers and the inputs, and a function that checks the carried registers after the turns."""
        prog, eng, g, p, R = self.prog, self.eng, self.g, self.eng.p, self.plan.rounds
        vecs = self.sc["vecs"]
        random.seed(seed)
        sims = [prog.simulate(p, 8 + turns, (seed, c), self.sc["lam"]) for c in range(eng.copies)]
        frac = lambda c: c.numerator * pow(c.denominator, -1, p)

        def value(form, sim, n):
            x, past = sim
            return sum(frac(Fraction(c)) * (x[prog.external[-1 - k]] if k < 0 else past[n - (3 - k // AGE) - self.plan.time[k % ROUND] // R][k % ROUND]) for k, c in form.items()) % p

        def elements(key, age, n):
            if key[0] == "O":                       # what the turn before has put out
                v, n = Vec("O", key, next(s[3] for s in self.sc["steps"] if s[:2] == ("out", key[1])), False), n - 1
            else:
                v = next(u for u in vecs if u.key == key and u.age == age)
            off = self.offset.get((key, age)) or [0] * max(eng.copies, eng.slots)
            vals = [value(v.forms[0], s, n) for s in sims] if eng.copies > 1 else [f and value(f, sims[0], n) for f in v.forms]
            return [None if x is None else (x + o) % p for x, o in zip(vals, off)]
        groups, given = {}, {}
        for v, _, (key, age, r) in g.carried:
            groups.setdefault((key, age), []).append(v)
        for v, (key, r) in g.inputs:
            if key != "made":
                given.setdefault(key, []).append(v)
        state, inputs = [None] * len(g.carried), [None] * len(g.inputs)
        for (key, age), vs in groups.items():
            for v, w in zip(vs, eng.encode(elements(key, age, 11), [v.r for v in vs], key[0] == "W", edge)):
                state[v.op.imm] = w
        for key, vs in given.items():
            for v, w in zip(vs, eng.encode(elements(key, 0, 11), [v.r for v in vs], False, edge)):
                inputs[v.op.imm] = w
        if None in inputs:
            made = run(g, [], inputs, 1, g.before, True)
            inputs = [made[v.id] if w is None else w for w, (v, _) in zip(inputs, g.inputs)]

        def check(out):
            for (key, age), vs in groups.items():
                got = eng.decode([out[v.op.imm] for v in vs], [v.r for v in vs], key[0] == "W")
                for v in vs:
                    for x, q in zip(out[v.op.imm], v.r):
                        if q is not ANY and not eng.within(x, q):
                            return False
                if any(a is not None and b is not None and a != b for a, b in zip(got, elements(key, age, 11 + turns))):
                    return False
            return True
        return state, inputs, check

    def test(self, cases=6):
        """The graph, run word by word, against the formula in the field."""
        ops = self.g.live()
        for n in range(cases):
            state, inputs, check = self.case(1 + n % 3, n, (0, 0.5, 1)[n % 3])
            assert check(run(self.g, state, inputs, 1 + n % 3, ops)), "wrong result"
