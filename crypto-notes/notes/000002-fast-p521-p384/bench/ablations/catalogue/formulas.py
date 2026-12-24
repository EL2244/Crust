#!/usr/bin/env python3
"""formulas.py test | changed [LINES] | time [FILE | FAMILY | ID ..]: runs the formulas of the catalogue on the interpreter.

test     on every backend and width, the results have to meet the statements of the file under the group law
changed  with one line changed, for up to LINES lines of each formula, on one backend: the statements have to fail
time     nanoseconds for each formula, curve and backend, as CSV"""
import copy, functools, multiprocessing, random, sys
from bytecode import *
from formula import parse_formula, load_reps, catalogue, cost, vadd, show_cost, show
from check import Checker, FREE, add, mul, sqrts

BITS = {c['p']: bits for bits, c in CURVES.items()}


def compiled(f, bits, width, turns=1):
    """The program: constants first, then the formula. Returns it, where the formula starts and ends, and the names of the results.
    From the second turn on, an input v is the result v' of the turn before, or a new one. Turns overlap if the file says so."""
    g, names, wanted = Graph(bits, f.family == 'public'), {}, []      # this family inverts in variable time
    constants = {v: g.input(True) for v in f.ins if v in f.const + ['a', 'b']}
    for turn in range(turns):
        args = [constants.get(v) or (names[v + "'"] if turn and v + "'" in f.outs else g.input()) for v in f.ins]
        names = g.formula(f, args, turn * (f.rounds_text or 0))
        results = [v for v in f.outs + f.probes() + f.extra_inputs() if v in names]
        wanted.append([names[v] for v in results + f.unused])
    p = Program(g, width, marks=bool(f.lanes) and width <= f.lanes)
    p.load()
    p.compute([a for t in g.nodes.values() if not t.const for a in t.args if a.const] + [t for t in sum(wanted, []) if t.const])
    start = len(p.ops)
    for part in [sum(wanted, [])] if f.periodic else wanted:
        p.compute(part)
    end = len(p.ops)
    p.store(wanted[-1][:len(results)])
    return p, start, end, results


def programs(f, bits, turns=1, widths=None):
    for w in widths or sorted({1, 2, 4, 8, 64, f.lanes or 1}):
        try:
            yield w, *compiled(f, bits, w, turns)
        except MemoryError:     # long rows may not fit into the memory
            if w <= 8:
                raise


def turns_of(f):
    """A short formula whose results are inputs again is timed as a chain of four."""
    short = len(f.lines) <= 100 and not any(l['kind'] in ('sqrt', 'given') for l in f.lines)
    return 4 if short and any(v + "'" in f.outs for v in f.ins) else 1


class OnMachines(Checker):
    """The checker of the catalogue, which draws inputs and judges results by the group law, with results from the interpreter."""
    def __init__(self, f, running, one=False):
        super().__init__(f, random.Random(1))
        self.same, self.jobs, self.runs = running is f, {}, {bits: 0 for bits in CURVES}
        self.roots = [l['var'] for l in f.lines if l['kind'] in ('sqrt', 'given')]
        self.order = sorted(f.ins, key=lambda v: v not in f.const + ['a', 'b'])
        for bits in CURVES:
            for w, p, _, _, self.names in programs(running, bits, 1, [4] * one):
                self.jobs.setdefault(bits, []).extend((m, w, m.job([(p.words(m), [])]), p.pool) for m in MACHINES[bits][-one:])

    def relations(self):
        """Up to eight sums of points that vanish in the cases of the file, and equal, opposite and neutral inputs."""
        cases = self.f.unless + [c['conds'] for c in self.f.cases if c['kind'] == 'case' and c['conds'] != 'exceptional']
        found = [vadd(l, r, -1) for case in cases for op, l, r in case[:1] if op == '=']
        pairs = [{P: 1, Q: s} for P, Q in zip(self.pts, self.pts[1:3]) for s in (1, -1)] + [{P: 1} for P in self.pts[:2]]
        return self.rng.sample(found, min(8, len(found))) + pairs

    def draw(self, rounds):
        """Tests on P-384 and P-521 where the file allows a = -3, and on random curves over their fields. Returns an error or None."""
        for p, n, b0 in ((c['p'], c['n'], c['b']) for c in CURVES.values()):
            for turn in range(rounds):
                E = self.params(p)
                a = self.a(E, p) if self.a else self.rng.randrange(p) if turn % 2 else p - 3
                named = a == p - 3 and not self.b
                b = self.b(dict(E, a=a), p) if self.b else b0 if named else self.rng.randrange(p)
                xs = (self.rng.randrange(p) for _ in iter(int, 1))
                points = ((x, self.rng.choice(y)) for x in xs if (y := sqrts(x**3 + a * x + b, p)))
                sets = [dict(zip(self.pts, points))]
                times = functools.cache(lambda k, P: mul(k, P, a, p))
                total = functools.cache(lambda terms: add(total(terms[:-1]), times(*terms[-1]), a, p) if terms else None)
                combine = lambda at: lambda v: total(tuple((k, at[q]) for q, k in v.items()))
                for v in self.relations() if turn == 0 else []:
                    q = min(v, key=lambda q: abs(v[q]))     # solved for this point
                    if named or abs(v[q]) == 1:
                        P = mul(-pow(v[q], -1, n) % n if abs(v[q]) > 1 else -v[q], combine(sets[0])({u: k for u, k in v.items() if u != q}), a, p)
                        sets += [dict(sets[0], **{q: P})] * (P is not None or bool(self.f.points[self.pts.index(q)][1].inf))
                for at in sets:
                    if error := self.test([at[q] for q in self.pts], a, b, p, E, combine(at)):
                        return error

    def run(self, E, p, i=0):
        if i:
            return super().run(E, p, i)
        out, seen, plain = [], [], super().run(dict(E), p)
        for m, w, job, pool in self.jobs[BITS[p]] if plain else []:
            got = dict(zip(self.names, m.run(job, m.bytes(E[v] for v in self.order), pool, len(self.names))))
            R = next((R for R in plain if all(R[r] == got[r] for r in self.roots)), None)
            if R is None and any(all(got[r] in (R[r], p - R[r]) for r in self.roots) for R in plain):
                continue        # the inputs ask for the other sign of a root
            if self.same and (R is None or any(R[v] != got[v] for v in got)):
                raise ArithmeticError('%s, width %d, P-%d differs from plain arithmetic' % (m.name, w, m.bits))
            self.runs[m.bits] += 1
            if got not in seen:
                seen.append(got)
                R = dict(R or plain[0], **got)
                for v, kind, g in self.prog:
                    if kind == 'ghost':
                        R[v] = g(R, p)
                out.append(R)
        return out


def chain(c, bits):
    """The chains that are timed, on random numbers, against the formula evaluated turn by turn."""
    f, p, E, given = c.f, CURVES[bits]['p'], {}, []
    for turn in range(turns_of(f)):
        new = [v for v in c.order if not turn or v + "'" not in f.outs and v not in f.const + ['a', 'b']]
        E = {v: c.rng.randrange(p) if v in new else E[v + "'" * (v + "'" in f.outs)] for v in c.order}
        given += [E[v] for v in new]
        E, = Checker.run(c, dict(dict.fromkeys(f.ghosts() + ['a', 'b'], 1), **E), p)
    for w, program, _, _, names in programs(f, bits, turns_of(f)):
        for m in MACHINES[bits]:
            if m.run(m.job([(program.words(m), [])]), m.bytes(given), program.pool, len(names)) != [E[v] for v in names]:
                raise ArithmeticError('the chain differs on %s, width %d, P-%d' % (m.name, w, bits))


def test(f):
    c = OnMachines(f, f)
    for _ in range(8 if c.roots else 1):
        error = c.draw(4)
        if error:
            return False, error
    for bits in CURVES if turns_of(f) > 1 else []:
        chain(c, bits)
    ok = c.stat['right'] and (all(c.runs.values()) or set(c.roots) & set(f.const))      # a constant root may lie in one field only
    return bool(ok), '%d and %d runs; %d right, %d exceptional' % (*c.runs.values(), c.stat['right'], c.stat['exceptional'])


def change(e):
    """The first sum becomes a difference or the other way round; to an expression without one, 1 is added."""
    def flip(x):
        if x[0] in ('+', '-'):
            return ('+-'[x[0] == '+'],) + x[1:]
        for i, y in enumerate(x[1] if x[0] == '*' else x[1:2] if x[0] in ('^', '/', 'br', 'neg') else []):
            if z := flip(y):
                return ('*', x[1][:i] + [z] + x[1][i + 1:]) if x[0] == '*' else (x[0], z) + x[2:]
    return flip(e) or ('+', e, ('n', 1))


def changed(f, count):
    lines = [i for i, l in enumerate(f.lines) if l['kind'] == 'line' and l['var'] not in f.unused]
    lines, missed = random.Random(f.id).sample(lines, min(count, len(lines))), []
    if OnMachines(f, copy.copy(f), True).draw(1):
        return False, 'fails without a change'
    for i in lines:
        other = copy.copy(f)
        other.lines = f.lines[:i] + [dict(f.lines[i], expr=change(f.lines[i]['expr']))] + f.lines[i + 1:]
        c = OnMachines(f, other, True)
        if not any(c.draw(1) for _ in range(16 if c.roots else 1)):
            missed.append('%s = %s' % (f.lines[i]['var'], show(other.lines[i]['expr'])))
    return not missed, '%d of %d fail' % (len(lines) - len(missed), len(lines)) + ''.join('; passes: ' + x for x in missed)


def repeated(m, p, start, end, n):
    """The least times of programs that run the instructions from start to end 1 + n times and once, on the same inputs."""
    given = m.bytes(random.randrange(p.g.p) for _ in p.g.inputs)
    jobs = [m.job([(p.words(m, p.ops[:start] + [('REPEAT', k, 0, 0, 0)] + p.ops[start:end] + [('NEXT', 0, 0, 0, 0)]), [])]) for k in (1 + n, 1)]
    return tuple(map(min, zip(*[[m.time(j, given, p.pool, 4) for j in jobs] for _ in range(6)])))


def timed(f):
    """The width is chosen by a first timing, and a second one is reported. Products and instructions are counted at width 1."""
    rows, turns, c = [], turns_of(f), OnMachines(f, f, True)
    c.draw(1)
    for bits in (bits for bits in CURVES if c.runs[bits] or not set(c.roots) & set(f.const)):
        found = list(programs(f, bits, turns))
        _, p, start, end, _ = found[0]
        n = max(8, min(250, 2000 // max(end - start, 1)))
        products = sum(op[0] in PRODUCT for op in p.ops[start:end]) / turns
        head = '%s,%s,%s,P-%d,%d,%g,%g' % (f.family, f.id, show_cost(cost(f)), bits, turns, products, (end - start) / turns)
        for m in MACHINES[bits]:
            w, p, start, end, _ = min(found, key=lambda x: repeated(m, *x[1:4], n)[0])
            many, once = repeated(m, p, start, end, n)
            rows.append('%s,%s,%d,%.1f' % (head, m.name, w, (many - once) / n / turns))
    return True, '\n'.join(rows)


def instructions():
    """single instructions on one, four and eight elements, as a scale"""
    for m, code, n in ((m, code, n) for ms in MACHINES.values() for m in ms for code in ('MUL', 'SQR', 'ADD', 'SUB', 'MOV') for n in (1, 4, 8)):
        p = Program(Graph(m.bits), 1)
        [p.g.input() for _ in range(16)]
        p.load()
        start = len(p.ops)
        for i in range(16):
            p.emit(code, n, 32 + 8 * i, 0, 8)
        many, once = repeated(m, p, start, start + 16, 125)
        print('instruction,%s-%d,,P-%d,1,%d,1,%s,%d,%.1f' % (code, n, m.bits, n * (code in PRODUCT), m.name, n, (many - once) / 2000))


def one(job):
    FREE.seed(3)
    try:
        return job[1](parse_formula(job[0], load_reps()), *job[2:])
    except (ArithmeticError, MemoryError) as e:
        return False, str(e)


if __name__ == '__main__':
    sys.setrecursionlimit(20000)
    what, more = sys.argv[1], [int(sys.argv.pop(2))] if sys.argv[1] == 'changed' else []
    paths = catalogue(sys.argv[2:])
    MACHINES, bad = machines(), 0
    print('family,formula,cost,curve,turns,products,instructions,backend,width,ns' if what == 'time' else
          '# backends: ' + '; '.join('P-%d %s' % (b, ' '.join(m.name for m in ms)) for b, ms in MACHINES.items()))
    if what == 'time':
        instructions()
    jobs = [(path, dict(test=test, changed=changed, time=timed)[what], *more) for path in paths]
    with multiprocessing.get_context('fork').Pool(int(os.environ.get('JOBS', 1))) as pool:
        for path, (ok, text) in zip(paths, pool.imap(one, jobs)):
            bad += not ok
            print(text if what == 'time' else '%-4s %s: %s' % ('ok' if ok else 'FAIL', os.path.basename(path)[:-8], text), flush=True)
    if what != 'time':
        print('%d formulas, %d failed' % (len(paths), bad))
    sys.exit(bad > 0)
