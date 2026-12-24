#!/usr/bin/env python3
"""layouts.py test | time [NAME ..]: runs the layouts of proofs/tools-schedule (schedules/*.json and catalogue.py) as whole scalar multiplications.

test  on every backend and width against plain arithmetic; exactly the scalars that meet an excluded pair have to fail, and so have changed layouts
time  microseconds for each layout and backend, as CSV"""
import copy, functools, glob, json, multiprocessing, random, sys
from bytecode import *
from formula import parse_formula, load_reps, find_formula
from check import add, mul
sys.path[:0] = [NOTE + '/proofs/tools-schedule', NOTE + '/writeup/programs']
from schedule import Schedule, multiple, shape
import catalogue, curves

WIDTHS = (1, 4, 8, 24, 64)
formula = functools.cache(lambda name: parse_formula(find_formula(name), load_reps()))

place = lambda used, n: used if used % 192 + n <= 192 else -(-used // 192) * 192      # the memory holds 192 digits at a time


class Point:
    """(x F^2, 2 y F^3), negated if minus, for F the product of the factors in over. L is the numerator of the tangent's slope."""
    def __init__(self, X, N, over=(), minus=False, L=None):
        self.X, self.N, self.over, self.minus, self.L = X, N, over, minus, L

    def __neg__(self):
        return Point(self.X, self.N, self.over, not self.minus, self.L)


class Group(Graph):
    """The steps of a layout on points over common denominators."""
    def __init__(self, bits):
        super().__init__(bits)
        self.powers, self.doubled = {(): (self.one, self.one)}, set()

    def square_cube(self, over):
        if over not in self.powers:
            if len(over) == 1:
                s = self.make('SQR', over[0])
                self.powers[over] = s, self.mul(s, over[0])
            else:
                cut = 1 if over[1:] in self.powers else -1
                self.powers[over] = tuple(map(self.mul, self.square_cube(over[:cut]), self.square_cube(over[cut:])))
        return self.powers[over]

    def common(self, points):
        """the points over one denominator, with their signs applied"""
        over = tuple(dict.fromkeys(k for P in sorted(points, key=lambda P: -len(P.over)) for k in P.over))
        lifted = {}
        for P in sorted(points, key=lambda P: -len(P.over)):
            s, c = self.square_cube(tuple(k for k in over if k not in P.over))
            N = self.mul(P.N, c)
            lifted[P] = Point(self.mul(P.X, s), self.sub(self.zero, N) if P.minus else N, over)
        return [lifted[P] for P in points]

    def cofactors(self, h):
        """the product of all, and for each the product of the others"""
        if len(h) == 1:
            return h[0], [self.one]
        k = len(h) // 2
        E, others = self.cofactors(list(map(self.mul, h[:k], h[-k:])) + h[k:-k])
        return E, list(map(self.mul, others[:k], h[-k:])) + others[k:] + list(map(self.mul, others[:k], h[:k]))

    def level(self, pairs):
        """The sums of all pairs over one new denominator: level-2-pairs of the catalogue, for any number of pairs."""
        points = self.common([P for pair in pairs for P in pair])
        h = [self.sub(Q.X, P.X) for P, Q in zip(points[::2], points[1::2])]
        E, others = self.cofactors(list(dict.fromkeys(h)))      # a sum and a difference share theirs
        others = dict(zip(dict.fromkeys(h), others))
        k = self.add(E, E)
        W = self.make('SQR', k)
        T = self.mul(W, E)
        self.powers[k,] = W, self.add(T, T)
        out = []
        for P, Q, d in zip(points[::2], points[1::2], h):
            m, w = self.mul(self.sub(Q.N, P.N), others[d]), self.mul(self.add(P.X, Q.X), W)
            x = self.sub(self.make('SQR', m), w)
            out.append(Point(x, self.sub(self.mul(m, self.sub(w, self.add(x, x))), self.mul(self.add(P.N, Q.N), T)), P.over + (k,)))
        return out

    def double(self, P):
        """dbl-tangent-4m3s. The factors of a run of doublings are multiplied up."""
        if not P.L:
            zz = self.square_cube(P.over)[0]
            P.L = self.times(3, self.mul(self.add(P.X, zz), self.sub(P.X, zz)))
        run = bool(P.over) and P.over[-1] in self.doubled
        v = self.formula(formula('dbl-tangent-4m3s'), [P.X, P.N, P.over[-1] if run else self.one, P.L])
        self.doubled.add(v["Z'"])
        return Point(v["X'"], v["N'"], P.over[:len(P.over) - run] + (v["Z'"],), not P.minus, v["L'"])

    def joined(self, name, points, factor, square=None, cube=None):
        """a formula on points over one denominator"""
        points = self.common(points)
        v = self.formula(formula(name), [c for P in points for c in (P.X, P.N)])
        if square:
            self.powers[v[factor],] = v[square], v[cube]
        return Point(v["X'"], v["N'"], points[0].over + (v[factor],))

    def step(self, op, *a):
        if op == 'col':
            return self.joined('column-2-20', a, 'k')
        if op == 'dbladd':      # zzz' stands for the factor, of which only the square and the cube are used
            return self.joined('dadd-chords-coz-10m4s', a, "zzz'", "zz'", "zzz'")
        if op == 'quadadd':
            a = self.double(a[0]), a[1]
        assert op in ('dbl', 'dbladdopp', 'quadadd'), op
        return self.double(*a) if op == 'dbl' else self.joined('dadd-parabola-coz-10m3s', a, 'E', 'EE', 'EEE')

    def follow(self, steps, value, shared):
        """All steps at one distance from the tables; the additions among them are a level. shared: the factors that all lanes have."""
        depth = []
        for s in steps:
            depth.append(0 if s[0] == 'look' else max(depth[i] for i in s[1:] if isinstance(i, int)) + (s[0] != 'neg'))
        for d in range(max(depth) + 1):
            now = [i for i in range(len(steps)) if depth[i] == d]
            sums = sorted((i for i in now if steps[i][0] in ('add', 'sub')), key=lambda i: value[steps[i][1]].X.made)
            groups = {}
            for i in sums:      # sums of different lanes keep their own denominators
                p, q = steps[i][1:3]
                groups.setdefault(tuple(k for k in value[p].over + value[q].over if k not in shared), []).append(i)
            for own, group in groups.items():
                made = self.level([(value[p], value[q] if op == 'add' else -value[q]) for op, p, q in (steps[i][:3] for i in group)])
                value.update(zip(group, made))
                shared |= set() if own else set(made[0].over)
            for i in now:
                op, *a = steps[i]
                if op == 'neg':
                    value[i] = -value[a[0]]
                elif i not in value:
                    value[i] = self.step(op + 'opp' * ('opp' in a), *[value[j] for j in a if isinstance(j, int)])

    def tables(self, states, tables):
        """The entries of tables over one denominator, from the states of their teeth in the slope plane: a level for each tooth."""
        out = [self.formula(formula('plane-exit-point-7m4s'), [self.sub(self.sub(H, s), t), t, s, eta]) for s, eta, t, H in states.values()]
        F, others = self.cofactors([v["Z'"] for v in out])
        lift = lambda v, l, ll: Point(self.mul(v["X'"], ll), self.mul(self.times(2, v["Y'"]), self.mul(ll, l)), (F,))
        teeth = {m: lift(v, l, self.make('SQR', l)) for m, v, l in zip(states, out, others)}
        entries = [[teeth[top]] for top, low in tables]
        for j in range(max(len(low) for top, low in tables)):
            grow = [t for t, (top, low) in enumerate(tables) if j < len(low)]
            made = iter(self.level([(E, T) for t in grow for T in (-teeth[tables[t][1][j]], teeth[tables[t][1][j]]) for E in entries[t]]))
            for t in grow:
                entries[t] = [next(made) for _ in range(2 * len(entries[t]))]
        made = iter(self.common([E for table in entries for E in table]))
        return [[next(made) for _ in table] for table in entries]


class Layout:
    """A layout file as a job: tables (made in the call for a variable point), look-ups, steps, affine coordinates."""
    group = Group

    def __init__(self, d):
        self.d, self.s, self.bits = d, Schedule(d), int(d['curve'][1:])
        c = getattr(curves, d['curve'].upper())
        self.p, self.n, self.variable = c.p, c.n, '_mul' in d['name']
        self.base = mul(0xc0ffee, c.G, -3, c.p) if self.variable else c.G
        # A scan reads up to 64 entries. Larger tables go in parts, each with the entry (0, 0) for the digits of the other parts.
        self.parts, at = [], 8
        for top, low in self.s.tables:
            size = 1 << len(low)
            count = 1 if size <= 64 else -(-size // 63)
            held = -(-size // count)
            room = (held + (count > 1) + 7) & ~7
            self.parts.append([(at + room * j, room, held * j, min(held, size - held * j)) for j in range(count)])
            at += room * count
        assert at <= ENTRIES
        steps, self.size = d['steps'], sum(1 << len(low) for top, low in self.s.tables)
        self.looks = [[i for i, s in enumerate(steps) if s[:2] == ['look', t]] for t in range(len(self.parts))]
        read = [j for s in steps if s[0] != 'look' for j in s[1:]]      # an entry that is only negated is looked up negated
        self.flipped = {s[1] for s in steps if s[0] == 'neg' and steps[s[1]][0] == 'look' and read.count(s[1]) == 1}

    def entries(self, k):
        """for each table, the entries that its look-ups read, and whether they are negated"""
        x = self.s.recode(k)
        sign = lambda s: s == '+' if s in ('+', '-') else not x >> int(s[1:]) & 1 if isinstance(s, str) else bool(x >> s & 1)
        steps = [[self.d['steps'][i][2:] for i in looks] for looks in self.looks]
        return [[(sum((sign(s) == sign(top)) << j for j, s in enumerate(low)), not sign(top)) for top, low in row] for row in steps]

    def meets(self, k):
        """whether a step meets a pair of points that SCHEDULE.md excludes, with points as multiples of the base"""
        value = {}
        for (top, low), looks, found in zip(self.s.tables, self.looks, self.entries(k)):
            value.update((i, (top + sum(m if e >> j & 1 else -m for j, m in enumerate(low))) * (1 - 2 * minus)) for i, (e, minus) in zip(looks, found))
        total = lambda terms: sum(c * value[i] for c, i in terms)
        for i, s in enumerate(self.d['steps']):
            result, excluded, may_vanish = shape(s)
            value.setdefault(i, total(result))
            if any(total(e) % self.n == 0 for e in excluded) or value[i] % self.n == 0 and not may_vanish:
                return True
        return False

    def digits(self, k):
        """The input: numbers of 56 bytes, from each of which DIGITS makes 64 digits (an index and a bit for negation) for SCAN."""
        x, out = self.s.recode(k), []
        for looks, parts, found in zip(self.looks, self.parts, self.entries(k)):
            out += [[(e - first if 0 <= e - first < held else room - 1) << 1 | minus ^ (i in self.flipped) for i, (e, minus) in zip(looks, found)]
                    for _, room, first, held in parts]
        out.append([self.s.goal(x) // self.s.den % self.n != k])    # the last negation
        line = []
        for row in out:
            line += [0] * (place(len(line), len(row)) - len(line)) + row
        planes = [(v >> 1 ^ 63 if v & 1 else v >> 1 | 64) for v in line]
        return b''.join(sum((v >> t & 1) << 64 * t + j for j, v in enumerate(planes[i:i + 64]) for t in range(7)).to_bytes(56, 'big') for i in range(0, len(line), 64))

    def compiled(self, width):
        g = self.group(self.bits)
        p, over, stored, cut = Program(g, width), (), [], 0
        point = [g.input(), g.input()] if self.variable else []
        p.load()
        if self.variable:       # the teeth are 2^i P, which TWICE makes in the slope plane
            v = g.formula(formula('plane-entry-affine-5m6s'), point)
            state = [v['s'], v['eta'], v['t'], g.sub(g.add(v['w'], v['s']), g.zero)]
            teeth = sorted({m for top, low in self.s.tables for m in [top] + low})
            assert all(m & m - 1 == 0 for m in teeth)
            plane, rows, states = p.take(16), p.take(4 * len(teeth)), {}
            p.compute(state)
            for i, t in enumerate(state):
                p.emit('MOV', 1, plane + 4 + i, p.at[t])
            for j, (before, m) in enumerate(zip([1] + teeth, teeth)):
                if m > before:
                    p.emit('TWICE', (m // before).bit_length() - 1, plane)
                states[m] = [g.leaf() for _ in state]
                for i, t in enumerate(states[m]):
                    p.at[t] = rows + len(teeth) * i + j
                    p.emit('MOV', 1, p.at[t], plane + 4 + i)
            tables = g.tables(states, self.s.tables)
            over = tables[0][0].over
            carried = [[g.sub(c, g.zero) if c.code != 'SUB' else c for c in (E.X, E.N)] for table in tables for E in table]
            p.compute([c for E in carried for c in E] + list(g.square_cube(over)))
            places = [(at, i % held, i, room) for [(at, room, first, held)] in self.parts for i in range(room)]
            index = [sum(map(len, tables[:t])) for t, [part] in enumerate(self.parts) for _ in range(part[1])]
            stored = [(p.at[carried[j + e][0]], p.at[carried[j + e][1]], at, i, room) for j, (at, e, i, room) in zip(index, places)]
            p.release([c for E in carried for c in E])
            cut = len(p.ops)
            p.emit('SET', 1, p.at[g.zero], slot('ZERO')), p.emit('SET', 1, p.at[g.one], slot('ONE'))
        made, used, value = 0, 0, {}

        def scan(n, x, y, at, room):
            nonlocal made, used
            first = place(used, n)
            used = first + n
            for made in range(max(made, first // 64), -(-used // 64)):
                p.emit('LOAD', 56, T0, 0, 2 * p.size * self.variable + 56 * made)
                p.emit('DIGITS', 64, made % 3 * 64, T0, 6 << 8)
            made = -(-used // 64)
            p.emit('SCAN', n, x, y, (first % 192, at, room))
        for looks, parts in zip(self.looks, self.parts):
            n = len(looks)
            x, more, zeros = p.take(2 * n), p.take(2 * n), p.take(2 * n)
            for j, (at, room, _, _) in enumerate(parts):
                scan(n, more if j else x, (more if j else x) + n, at, room)
                if j == 1:
                    p.emit('FILL', 2 * n, zeros, p.at[g.zero])
                if j:
                    p.emit('ADD', 2 * n, x, x, more)
                if j and (j % 6 == 0 or j == len(parts) - 1):
                    p.emit('SUB', 2 * n, x, x, zeros)
            p.busy[more:more + 2 * n] = p.busy[zeros:zeros + 2 * n] = bytes(2 * n)
            leaves = [g.leaf() for _ in range(2 * n)]
            p.at.update((t, x + i) for i, t in enumerate(leaves))
            value.update((s, Point(leaves[i], leaves[n + i], over, s in self.flipped)) for i, s in enumerate(looks))
        half, other = g.leaf(), p.take(2)
        p.pin(half, other + 1)
        scan(1, other, other + 1, 0, 8)
        g.follow(self.d['steps'], value, set(over))
        R, = g.common([value[self.d['out']]])
        s, c = g.square_cube(R.over)
        i = g.make('INVERT', c)
        results = [g.mul(R.X, g.make('SQR', g.mul(s, i))), g.mul(g.mul(R.N, half), i)]
        p.compute(results)
        p.store(results)
        return p, cut, stored

    def jobs(self):
        for w in WIDTHS:
            try:
                p, cut, stored = self.compiled(w)
            except MemoryError:     # long rows may not fit into the memory
                if w <= 8:
                    raise
                continue
            for m in MACHINES[self.bits]:
                parts = [(p.words(m, p.ops[:cut]), stored)] * self.variable + [(p.words(m, p.ops[cut:]), [])]
                yield m, w, p, m.job(parts)

    def write_tables(self):
        """The tables of G, from plain arithmetic."""
        H = mul(pow(self.s.den, -1, self.n), self.base, -3, self.p)
        for (top, low), parts in zip(self.s.tables, self.parts):
            entries = [mul(top, H, -3, self.p)]
            for T in (mul(m, H, -3, self.p) for m in low):
                entries = [add(E, U, -3, self.p) for U in ((T[0], -T[1] % self.p), T) for E in entries]
            for at, room, first, held in parts:
                part = [(x, 2 * y % self.p) for x, y in entries[first:first + held]]
                part += [(0, 0) if len(parts) > 1 else part[0]] * (room - held)
                g = Graph(self.bits)
                p, carried = Program(g, 1), [g.sub(g.input(), g.zero) for _ in range(2 * room)]
                p.load()
                p.compute(carried)
                for m in MACHINES[self.bits]:
                    m.run(m.job([(p.words(m), [(p.at[carried[2 * i]], p.at[carried[2 * i + 1]], at, i, room) for i in range(room)])]),
                          m.bytes(c for E in part for c in E), p.pool, 0)

    def input(self, m, k):
        return m.bytes(self.base * self.variable) + self.digits(k)

    def wrong(self, scalars):
        """the scalars for which some backend or width does not give the multiple, and those for which none does"""
        if not self.variable:
            self.write_tables()
        want, some, none, self.runs = {k: list(mul(k, self.base, -3, self.p) or (0, 0)) for k in scalars}, set(), set(scalars), 0
        given = {k: self.input(MACHINES[self.bits][0], k) for k in scalars}
        for m, w, p, job in self.jobs():
            for k in scalars:
                (some.add if m.run(job, given[k], p.pool, 2) != want[k] else none.discard)(k)
                self.runs += 1
        return some, none


def test(d):
    rng, layout = random.Random(1), Layout(d)
    n, listed = layout.n, {j for k in d.get('except', []) for j in layout.s.scalars(layout.s.recode(int(multiple(k))))}
    scalars = {k + e for k in listed for e in range(-2, 3)} | set(range(layout.s.k0, 9)) | {n - k for k in range(1, 9)}
    scalars |= {s * 2**i % n for i in range(8, layout.bits, 47) for s in (1, -1)} | {k % n for k in MISSES.values()}
    read = set()
    for k in (rng.randrange(1, n) for _ in range(3000)):       # random ones that read further entries
        if new := {(t, e) for t, found in enumerate(layout.entries(k)) for e, _ in found} - read:
            scalars.add(k)
            read |= new
    some, none = layout.wrong(scalars)
    expected = set(filter(layout.meets, scalars))
    missed = []
    for i in rng.sample([i for i, s in enumerate(d['steps']) if s[0] in ('add', 'look', 'dbladd') and s[-1] not in ([], 'z')], 4):
        other = copy.deepcopy(d)
        s = other['steps'][i]
        s[:] = ['sub'] + s[1:] if s[0] == 'add' else [s[0], s[2], s[1]] + s[3:] if s[0] == 'dbladd' else s[:3] + [s[3][:-1] + ['+']]
        if not Layout(other).wrong({rng.randrange(1, n) for _ in range(12)})[0]:
            missed.append(i)
    miss = MISSES.get(d['name'])
    ok = some == none == expected and (miss in expected if miss else expected == listed) and not missed
    return ok, '%d runs on %d scalars, %d of %d entries read; %d scalars fail, %s; changed steps that pass: %s' % (
        layout.runs, len(scalars), len(read), layout.size, len(some), 'the named one among them' if miss else '%d are listed' % len(listed), missed or 'none')


def timed(d):
    """The width is chosen by a first timing, and a second one is reported."""
    layout, rows = Layout(d), []
    if not layout.variable:
        layout.write_tables()
    jobs = list(layout.jobs())
    products = sum(op[1] * {'MUL': 1, 'MULBY': 1, 'SQR': 1, 'TWICE': 8}.get(op[0], 0) for op in jobs[0][2].ops)
    for m in MACHINES[layout.bits]:
        time = lambda x: m.time(x[3], layout.input(m, layout.n // 3), x[2].pool, 100)
        best = min((x for x in jobs if x[0] is m), key=time)
        rows.append('%s,P-%d,%d,%d,%s,%d,%.2f' % (d['name'], layout.bits, layout.size, products, m.name, best[1], time(best) / 1000))
    return True, '\n'.join(rows)


if __name__ == '__main__':
    sys.setrecursionlimit(20000)
    what, folder = sys.argv[1], NOTE + '/proofs/tools-schedule/schedules/'
    files = [json.load(open(f)) for f in sorted(glob.glob(folder + '*.json'))] + catalogue.SHAPES
    files = [d for d in files if d['name'] in sys.argv[2:] or not sys.argv[2:]] or sys.exit('no such layout')
    # settle lists the exceptional scalars of a shape, or names one that breaks a near miss
    MISSES = {d['name']: k for d in catalogue.SHAPES if (k := catalogue.settle(d)[1])}
    MACHINES, bad = machines(), 0
    if what == 'time':
        print('layout,curve,entries,products,backend,width,us')
        for m in (m for ms in MACHINES.values() for m in ms):
            for i, call in enumerate(('fastp_public_key', 'fastp_ecdh')):
                print('%s,P-%d,,,%s,,%.2f' % (call, m.bits, m.name, m.lib.call(200, m.h, i, m.bytes([2**(m.bits - 1) // 3])) / 1000))
    with multiprocessing.get_context('fork').Pool(int(os.environ.get('JOBS', 1))) as pool:
        for d, (ok, text) in zip(files, pool.imap(dict(test=test, time=timed)[what], files)):
            bad += not ok
            print(text if what == 'time' else '%-4s %s: %s' % ('ok' if ok else 'FAIL', d['name'], text), flush=True)
    if what != 'time':
        print('%d layouts, %d failed' % (len(files), bad))
    sys.exit(bad > 0)
