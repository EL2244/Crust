#!/usr/bin/env python3
"""check.py [-q] [-n BUDGET] [-j JOBS] [FILE | FAMILY | ID ..]: tests formulas numerically (see ../FORMAT.md).

For every formula: the cost and the rounds are counted; the program is run on random points of P-521, P-384 (where a and b allow)
and random curves over large fields (the exceptional cases and the cases too, where they can be constructed);
over small prime fields it is run on all curves and all points (random ones if these are too many), and the
result must be right exactly where no exceptional condition holds."""
import sys, math, random, itertools, multiprocessing
from formula import *
from witness import witnesses

P521 = dict(p=2**521 - 1,
    n=0x01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409,
    b=0x0051953eb9618e1c9a1f929a21a0b68540eea2da725b99b315f3b8b489918ef109e156193951ec7e937b1652c0bd3bb1bf073573df883d2c34f1ef451fd46b503f00)
P384 = dict(p=2**384 - 2**128 - 2**96 + 2**32 - 1,
    n=0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973,
    b=0xb3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef)
SMALL = [5, 7, 11, 13]
MEDIUM = [17, 19, 23, 29, 31, 37, 43, 61, 101]


class Skip(Exception):
    """The sample does not satisfy the hypotheses."""


def py(e):
    t = e[0]
    if t == 'n':
        return '(%d)' % e[1]
    if t == 'v':
        return 'E[%r]' % e[1]
    if t in '+-':
        return '(%s%s%s)' % (py(e[1]), t, py(e[2]))
    if t == 'neg':
        return '(-%s)' % py(e[1])
    if t == '*':
        return '(' + '*'.join(py(f) for f in e[1]) + ')'
    if t == '^':
        return 'pow(%s,%d,p)' % (py(e[1]), e[2])
    if t == '/':
        return '(%s*pow(%d,-1,p))' % (py(e[1]), e[2])
    if t == 'div':
        return 'div(%s,%s,p)' % (py(e[1]), py(e[2]))
    if t == 'br':
        return py(e[1])
    if t == 'sel':
        return '(%s*%s+(1-%s)*%s)' % (py(e[1]), py(e[2]), py(e[1]), py(e[3]))
    raise FormatError('%s(..) must be the whole right side of a line' % e[1])


def div(u, v, p):
    if v % p == 0:
        raise Skip
    return u * pow(v, -1, p)


_cache = {}


def fn(e):
    s = py(e)
    if s not in _cache:
        _cache[s] = eval('lambda E,p: %s %% p' % s, {'div': div})
    return _cache[s]


def poly_expr(q):
    """A polynomial with integer or 2-3-smooth rational coefficients as an expression."""
    e = ('n', 0)
    for m, c in q.items():
        c = Fraction(c)
        t = ('*', [('n', abs(c.numerator))] + [('^', ('v', v), k) if k > 1 else ('v', v) for v, k in m])
        t = ('/', t, c.denominator) if c.denominator > 1 else t
        e = ('+' if c > 0 else '-', e, t)
    return e


def sqrts(t, p):
    t %= p
    if t == 0:
        return [0]
    if pow(t, (p - 1) // 2, p) != 1:
        return []
    r = pow(t, (p + 1) // 4, p) if p % 4 == 3 else next(r for r in range(p) if r * r % p == t)
    return [r, p - r]


def add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    if P[0] == Q[0]:
        if (P[1] + Q[1]) % p == 0:
            return None
        l = (3 * P[0] * P[0] + a) * pow(2 * P[1], -1, p) % p
    else:
        l = (P[1] - Q[1]) * pow(P[0] - Q[0], -1, p) % p
    x = (l * l - P[0] - Q[0]) % p
    return (x, (l * (P[0] - x) - P[1]) % p)


def mul(k, P, a, p):
    if P is None:
        return None
    if k < 0:
        k, P = -k, (P[0], -P[1] % p)
    R = None
    while k:
        if k & 1:
            R = add(R, P, a, p)
        k >>= 1
        if k:
            P = add(P, P, a, p)
    return R


FREE = random.Random(3)


class Solver:
    """Solves an equation that is linear in v for v."""
    def __init__(self, l, r, v):
        c, rest = linear_in(poly(('-', l, r)), v)
        self.v, self.c, self.rest = v, fn(poly_expr(c)), fn(poly_expr(rest))
        self.needs = [u for u in variables(l) + variables(r) if u != v]

    def __call__(self, E, p):
        c, r = self.c(E, p), self.rest(E, p)
        return div(-r, c, p) % p if c or r else FREE.randrange(p)     # 0 v = 0 leaves v free


class RepTest:
    def __init__(self, rep, args):
        self.rep, self.args = rep, [fn(x) for x in args]
        self.cl = [c and ([fn(('-', l, r)) for l, r, _ in c.eqs], [fn(z) for z in c.nonzero]) for c in (rep.fin, rep.inf)]

    def holds(self, P, E, a, b, p):
        c = self.cl[P is None]
        if c is None:
            return False
        L = {k: g(E, p) for k, g in zip(self.rep.coords, self.args)}
        L['a'], L['b'] = a, b
        if P is not None:
            L['x'], L['y'] = P
        return not any(g(L, p) for g in c[0]) and all(g(L, p) for g in c[1])


class Checker:
    def __init__(self, f, rng):
        self.f, self.rng = f, rng
        self.pts = [p for p, _, _ in f.points]
        self.inputs = f.ins + f.ghosts()
        self.a = f.curve_a and fn(f.curve_a)
        self.avars = variables(f.curve_a) if f.curve_a else []
        self.b = next((Solver(l, r, v) for l, r, v in f.where if v == 'b'), None)     # where b = ..: the curve comes from its parameters
        self.avars += [v for v in (self.b.needs if self.b else []) if v not in self.avars + ['a']]
        self.intest = [RepTest(r, a) for _, r, a in f.points]
        self.nonzero = [fn(z) for z in f.nonzero]
        self.wheretest = [fn(('-', l, r)) for l, r, _ in f.where]
        self.plans = {}
        self.results = [(v, RepTest(r, a)) for v, _, r, a in f.results]
        self.claims = [(op, fn(('-', l, r))) for op, l, r in f.claims]
        self.exactly = [(op, fn(('-', l, r))) for op, l, r in (f.exactly or [[]])[0]]
        self.cases = []
        for c in f.cases:
            con = [(k[0], k[1], RepTest(k[3], k[4])) if k[0] == 'rep' else (k[0], fn(('-', k[1], k[2]))) for k in c['concl']]
            self.cases.append((c, con))
        self.prog = []
        for l in f.lines:
            if l['kind'] == 'given':
                q = poly(('-',) + l['expr'])
                cs = [{}, {}, {}]
                for m, c in q.items():
                    d = dict(m).get(l['var'], 0)
                    if d > 2:
                        raise FormatError('given %s: degree above 2' % l['var'])
                    cs[d][tuple(x for x in m if x[0] != l['var'])] = c
                self.prog.append((l['var'], 'given', [fn(poly_expr(c)) for c in cs]))
            else:
                self.prog.append((l['var'], l['kind'], fn(l['expr'])))
        self.stat = dict(right=0, exceptional=0, skipped=0)
        self.hit = [0] * len(f.unless)
        self.casehit = [0] * len(f.cases)

    def plan(self, inf):
        """How to fill in the inputs when the points in inf are at infinity: steps (variable, function) and free variables."""
        if inf in self.plans:
            return self.plans[inf]
        steps, taken = [], set()
        for (pn, rep, args), isinf in zip(self.f.points, inf):
            c = rep.inf if isinf else rep.fin
            m = dict(zip(rep.coords, args))
            m.update(x=('v', pn + '.x'), y=('v', pn + '.y'))
            defs = [(('v', v), e, v) for v, e in (c.sample[3] if c.sample else []) + c.sets]
            done = {d[2] for d in defs}
            defs += [q for q in c.eqs if q[2] and q[2] not in done and not c.sets]
            for l, r, v in defs:
                for u in variables(r):
                    if u not in m and u not in 'ab':
                        m[u] = ('v', pn + '.' + u)
                if v not in m:
                    m[v] = ('v', pn + '.' + v)
                vs = [u for u in variables(m[v]) if u not in taken]
                if not vs:
                    continue    # a shared or fixed coordinate: the equation is tested after sampling
                isdiv = any(x[0] == 'div' for x in walk(r))
                q = poly(m[v]) if isdiv else poly(('-', subst(l, m), subst(r, m)))
                vs = [u for u in vs if linear_in(q, u)]
                if not vs:
                    raise FormatError('cannot solve %s = %s of %s for an argument' % (show(l), show(r), pn))
                u = vs[-1]
                taken.add(u)
                if isdiv:
                    tmp = pn + '.=' + v
                    e = subst(r, m)
                    steps.append((tmp, fn(e), variables(e)))
                    s = Solver(m[v], ('v', tmp), u)
                else:
                    s = Solver(subst(l, m), subst(r, m), u)
                steps.append((u, s, s.needs))
        for l, r, v in self.f.where:
            if v == 'b':
                continue
            if v is None or v in taken:
                raise FormatError('where %s = %s: say which variable it defines (.. for v)' % (show(l), show(r)))
            taken.add(v)
            s = Solver(l, r, v)
            steps.append((v, s, s.needs))
        defined = {s[0] for s in steps}
        known = {'a', 'b'} | {p + s for p in self.pts for s in ('.x', '.y')}
        free = [v for v in self.inputs if v not in defined and v not in known]
        free += sorted({u for s in steps for u in s[2]} - defined - known - set(free))
        order, have = [], known | set(free)
        while steps:
            ok = [s for s in steps if set(s[2]) <= have]
            if not ok:
                raise FormatError('the inputs %s define each other' % [s[0] for s in steps])
            order += ok
            have |= {s[0] for s in ok}
            steps = [s for s in steps if s not in ok]
        if set(self.avars) & defined:
            raise FormatError('the curve depends on a variable that is defined from the points')
        self.plans[inf] = (free, order)
        return self.plans[inf]

    def fill(self, pts, a, b, p, E):
        free, order = self.plan(tuple(P is None for P in pts))
        for v in free:
            if v not in E:
                E[v] = self.rng.randrange(p)
        E['a'], E['b'] = a, b
        for n, P in zip(self.pts, pts):
            if P is not None:
                E[n + '.x'], E[n + '.y'] = P
        for v, s, _ in order:
            E[v] = s(E, p)
        if not all(z(E, p) for z in self.nonzero) or any(w(E, p) for w in self.wheretest):
            raise Skip
        if not all(t.holds(P, E, a, b, p) for t, P in zip(self.intest, pts)):
            raise Skip

    def run(self, E, p, i=0):
        """All runs of the program (several if roots can be chosen)."""
        while i < len(self.prog):
            v, k, g = self.prog[i]
            i += 1
            if k in ('line', 'ghost'):
                E[v] = g(E, p)
            elif k == 'inv':
                t = g(E, p)
                E[v] = pow(t, -1, p) if t else 0
            elif k == 'iszero':
                E[v] = int(g(E, p) == 0)
            else:
                c0, c1, c2 = (-g(E, p), 0, 1) if k == 'sqrt' else (x(E, p) for x in g)
                if c2:
                    rs = [(s - c1) * pow(2 * c2, -1, p) % p for s in sqrts(c1 * c1 - 4 * c0 * c2, p)]
                else:
                    rs = [-c0 * pow(c1, -1, p) % p] if c1 else [self.rng.randrange(p)] if c0 % p == 0 else []
                return [x for r in rs for x in self.run(dict(E, **{v: r}), p, i)]
        return [E]

    def test(self, pts, a, b, p, E0, comb):
        """comb evaluates an integer combination of the points. Returns an error text or None."""
        f = self.f
        for _ in range(20):
            E = dict(E0)
            try:
                self.fill(pts, a, b, p, E)
                break
            except Skip:
                E = None
        if E and any(E[m] > 1 for m in f.masks):
            return 'a mask is neither 0 nor 1'
        runs = self.run(E, p) if E else []
        if not runs:
            self.stat['skipped'] += 1
            return None
        lit = lambda c: (comb(vadd(c[1], c[2], -1)) is None) == (c[0] == '=')
        exc = [i for i, cl in enumerate(f.unless) if all(lit(c) for c in cl)]
        for E in runs:
            where = lambda: 'p=%s a=%s b=%s points=%s values=%s' % (p, a, b, dict(zip(self.pts, pts)), {v: E[v] for v in self.inputs + f.extra_inputs() + f.outs if v in E})
            concl = lambda cs: all(k[2].holds(comb(k[1]), E, a, b, p) if k[0] == 'rep' else (k[1](E, p) == 0) == (k[0] == '=') for k in cs)
            right = all(t.holds(comb(v), E, a, b, p) for v, t in self.results) and concl(self.claims)
            if not right and all(f.kinds[i] == 'needless' for i in exc):
                return 'wrong result outside the exceptional cases: ' + where()
            if right and any(f.exact_items[i] for i in exc):
                return 'right in a case that is called exceptional (not exact): ' + where()
            if any(f.kinds[i] == 'excluding' for i in exc) and right != concl(self.exactly):
                return 'exactly fails: ' + where()
            self.stat['exceptional' if exc else 'right'] += 1
            for i in exc:       # a case of unless counts outside those of excluding, one of needless outside all others
                self.hit[i] += not {f.kinds[j] for j in exc} & dict(unless={'excluding'}, excluding=set(), needless={'unless', 'excluding'})[f.kinds[i]]
            for i, (c, con) in enumerate(self.cases):
                if c['kind'] == 'case' and (exc if c['conds'] == 'exceptional' else all(lit(x) for x in c['conds'])):
                    self.casehit[i] += 1
                    if not concl(con):
                        return 'case %s fails: %s' % (c['text'], where())
        return None

    def params(self, p):
        return {v: self.rng.randrange(p) for v in self.avars}

    def large(self, rounds):
        rng = self.rng
        conds = [c for c in self.f.unless] + [c['conds'] for c in self.f.cases if c['kind'] == 'case' and c['conds'] != 'exceptional']
        for C in (P521, P384, dict(p=2**127 - 1), dict(p=2**61 - 1)):
            p = C['p']
            for it in range(rounds):
                E = self.params(p)
                a = self.a(E, p) if self.a else (p - 3 if 'b' in C and it % 2 == 0 else rng.randrange(p))
                true = 'b' in C and a == p - 3 and not self.b
                b = self.b(dict(E, a=a), p) if self.b else C['b'] if true else rng.randrange(p)

                def point():
                    while True:
                        x = rng.randrange(p)
                        y = sqrts(x**3 + a * x + b, p)
                        if y:
                            return (x, rng.choice(y))
                sets = [[point() for _ in self.pts]]
                if (true or self.b) and it == 0:
                    for cl in conds:    # make one equation true by solving for one of the points
                        for op, l, r in cl[:1]:
                            v = vadd(l, r, -1)
                            if op == '=' and v and (true or abs(list(v.values())[-1]) == 1):
                                pts, last = [point() for _ in self.pts], list(v)[-1]
                                S = None
                                for q, k in v.items():
                                    if q != last:
                                        S = add(S, mul(k, pts[self.pts.index(q)], a, p), a, p)
                                k = -v[last] if abs(v[last]) == 1 else -pow(v[last], -1, C['n']) % C['n']
                                pts[self.pts.index(last)] = mul(k, S, a, p)
                                if pts[self.pts.index(last)] is not None or self.f.points[self.pts.index(last)][1].inf:
                                    sets.append(pts)
                for pts in sets:
                    memo = {}

                    def comb(v):
                        key = tuple(sorted(v.items()))
                        if key not in memo:
                            S = None
                            for q, k in v.items():
                                S = add(S, mul(k, pts[self.pts.index(q)], a, p), a, p)
                            memo[key] = S
                        return memo[key]
                    err = self.test(pts, a, b, p, E, comb)
                    if err:
                        return err
        return None

    def small(self, budget):
        """Returns (error, list of the fields that were run exhaustively in curves and points)."""
        rng, k, full = self.rng, len(self.pts), []
        for p in SMALL + MEDIUM:
            share = budget // 5 if p in SMALL else budget // 5 // len(MEDIUM)
            par = [dict(zip(self.avars, t)) for t in itertools.product(range(p), repeat=len(self.avars))]
            par = par if self.a else [dict(E, a=a) for E in par for a in range(p)]
            curves = []
            for E in par:
                a = self.a(E, p) if self.a else E['a']
                curves += [(E, a, b) for b in ([self.b(dict(E, a=a), p)] if self.b else range(p)) if (4 * a**3 + 27 * b * b) % p]
            sq = {}
            for y in range(p):
                sq.setdefault(y * y % p, []).append(y)
            exhaustive = len(curves) * (p + 1) ** k <= share
            reps = max(1, min(4, share // (len(curves) * (p + 1) ** k))) if exhaustive else 1
            if not exhaustive and len(curves) > share // 20:
                curves = rng.sample(curves, max(1, share // 20))
            for E, a, b in curves:
                fin = [(x, y) for x in range(p) for y in sq.get((x**3 + a * x + b) % p, [])]
                dom = [fin + ([None] if r.inf else []) for _, r, _ in self.f.points]
                if any(not d for d in dom):
                    continue
                multiples = {}

                def times(c, P):
                    if (c, P) not in multiples:
                        multiples[c, P] = mul(c, P, a, p)
                    return multiples[c, P]
                tuples = itertools.product(*dom) if exhaustive else ([rng.choice(d) for d in dom] for _ in range(max(1, share // len(curves))))
                for pts in tuples:
                    at = dict(zip(self.pts, pts))

                    def comb(v):
                        S = None
                        for q, c in v.items():
                            S = add(S, times(c, at[q]), a, p)
                        return S
                    for _ in range(reps):
                        err = self.test(pts, a, b, p, E, comb)
                        if err:
                            return err, full
            if exhaustive:
                full.append(p)
        return None, full

    def missing(self):
        """The conditions on points that no run has met."""
        out = [cl for cl, h in zip(self.f.unless, self.hit) if not h]
        out += [c['conds'] for c, h in zip(self.f.cases, self.casehit) if not h and c['kind'] == 'case' and c['conds'] != 'exceptional']
        return out

    def hunt(self, budget):
        """Looks for the conditions that were not met: on curves over fields of up to 400 elements one equation
        of the condition is solved for one of its points by going through all points."""
        rng = self.rng
        primes = [p for p in range(5, 400) if all(p % q for q in range(2, p))]
        for cl in self.missing():
            eqs = [vadd(l, r, -1) for op, l, r in cl if op == '=' and vadd(l, r, -1)]
            if not eqs:
                continue
            v, last, spent = eqs[0], min(eqs[0], key=lambda q: abs(eqs[0][q])), 0
            top = max(60, 3 * max(abs(k) for k in v.values()))
            while spent < budget and cl in self.missing():
                p = rng.choice([q for q in primes if q <= top])
                E = self.params(p)
                a, b = self.a(E, p) if self.a else rng.randrange(p), rng.randrange(p)
                b = self.b(dict(E, a=a), p) if self.b else b
                spent += p
                if (4 * a**3 + 27 * b * b) % p == 0:
                    continue
                sq = {}
                for y in range(p):
                    sq.setdefault(y * y % p, []).append(y)
                fin = [(x, y) for x in range(p) for y in sq.get((x**3 + a * x + b) % p, [])]
                if not fin or (len(v) == 1 and math.gcd(len(fin) + 1, v[last]) == 1):
                    continue
                at = {q: rng.choice(fin) for q in self.pts}

                def comb(w):
                    S = None
                    for q, c in w.items():
                        S = add(S, mul(c, at[q], a, p), a, p)
                    return S
                rest = comb({q: -k for q, k in v.items() if q != last})
                found = [P for P in fin if mul(v[last], P, a, p) == rest]
                spent += 4 * len(fin)
                for P in rng.sample(found, min(4, len(found))):
                    at[last] = P
                    err = self.test([at[q] for q in self.pts], a, b, p, E, comb)
                    if err:
                        return err
        return None

    def identities(self):
        for i, (c, con) in enumerate(self.cases):
            if c['kind'] != 'identity':
                continue
            if any(v is None for _, _, v in c['conds']):
                raise FormatError('identity: each condition must define a variable: ' + c['text'])
            sol = [Solver(*q) for q in c['conds']]
            for p in [2**127 - 1] * 5 + [7, 11, 19, 23] * 50:
                E = {v: self.rng.randrange(p) for v in self.inputs + ['a', 'b'] + [u for s in sol for u in s.needs]}
                try:
                    for s in sol:
                        E[s.v] = s(E, p)
                except Skip:
                    continue
                if self.a:
                    E['a'] = self.a(E, p)
                if any(fn(('-', l, r))(E, p) for l, r, _ in c['conds']):
                    continue
                for R in self.run(E, p):
                    self.casehit[i] += 1
                    if not all((k[1](R, p) == 0) == (k[0] == '=') for k in con):
                        return 'identity %s fails: p=%d %s' % (c['text'], p, R)
        return None


def square_rounds(f, fill):
    """The rounds that hold squarings only."""
    const, other = set(f.const) | {'a', 'b'}, set()
    for l in f.lines:
        c = {}
        if l['kind'] == 'line' and count(l['expr'], const, c):
            const.add(l['var'])
        if set(c) - set('SC') and l['round'] is not None:
            other.add((l['round'] - 1) % f.rounds_text + 1 if f.periodic else l['round'])
    return set(fill) - other


NUMBERS = '''one two three four five six seven eight nine ten eleven twelve thirteen fourteen fifteen sixteen seventeen
eighteen nineteen twenty'''.split()


def chain(f):
    """The longest chain of rounds that wait for one another; a round waits for all operands of all its multiplications."""
    src, waits = {}, {}
    for l in f.real_lines():
        c, before = {}, set().union(*[src.get(v, set()) for v in variables(l['expr'])])
        count(l['expr'], set(f.const) | {'a', 'b'}, c)
        if set(c) - {'C'}:
            waits.setdefault(l['round'], set()).update(before)
        src[l['var']] = {l['round']} if set(c) - {'C'} else before
    depth = {}
    for r in sorted(waits):
        depth[r] = 1 + max([depth[q] for q in waits[r]] or [0])
    return max(depth.values())


def title_error(f, c, fill):
    """Numbers in the title and in the name must be those of the program."""
    num = lambda w: int(w) if w.isdigit() else NUMBERS.index(w.lower()) + 1 if w.lower() in NUMBERS else None
    places = sum(k * (int(x[1:] or 2) if x[0] == 'D' else x in 'MS') for x, k in c.items())
    facts = [(r'(?<!of )(?<!than )\b(\w+) multiplications(?! deep)', 
             c.get('M') if re.search(r'squarings (and|beside) \w+ multiplications|multiplications and \w+ squarings', f.title) else places)]
    if fill:
        facts += [(r'(\w+) (?:multiplications )?deep', chain(f)), (r'(\w+) (?:of them |rounds |pairs )?of squarings', len(square_rounds(f, fill))),
                  (r'\bin (\w+) (?:full )?(?:rounds|pairs)(?! of multiplications| of paired| of squarings| of four squarings)', max(fill)),
                  (r'(?:rounds|levels) of (\w+)', f.lanes or max(fill.values()))]
        if re.search(r'full (rounds|pairs)', f.title) and set(fill.values()) != {f.lanes}:
            return 'the title says "full", but the rounds hold %s' % [fill[r] for r in sorted(fill)]
    for pattern, value in facts:
        for m in re.finditer(pattern, f.title):
            if num(m.group(1)) not in (None, value):
                return 'the title says "%s", but it is %d' % (m.group(0), value)
    for w in f.id.split('-'):
        if re.fullmatch(r'depth\d+', w) and int(w[5:]) != chain(f):
            return 'the name says %s' % w
        m = re.fullmatch(r'(\d+)r(\d+)', w)
        if m and (not fill or (int(m.group(1)), int(m.group(2))) != (max(fill), f.lanes)):
            return 'the name says %s' % w
        if re.fullmatch(r'(\d+[msd]){2,}', w) and {k.upper(): int(n) for n, k in re.findall(r'(\d+)([msd])', w)} != dict(
                [(k, c[k]) for k in 'MS' if c.get(k)] + [('D', sum(v for k, v in c.items() if k[0] == 'D'))] * any(k[0] == 'D' for k in c)):
            return 'the name says %s' % w


def check(f, budget=60000, seed=1):
    """Returns (ok, text)."""
    c = cost(f)
    if c != parse_cost(f.cost_text):
        return False, 'the cost is %s, not %s' % (show_cost(c), f.cost_text)
    fill = schedule(f)
    squares = square_rounds(f, fill) if fill else ()
    if title_error(f, c, fill):
        return False, title_error(f, c, fill)
    witnesses(f)
    ch = Checker(f, random.Random(seed))
    err = ch.identities() or ch.large(4)
    if err:
        return False, err
    big = ch.stat['right']
    if not big:
        return False, 'no sample over a large field satisfied the hypotheses'
    err, full = ch.small(budget)
    err = err or ch.hunt(max(budget, 40000))
    if err:
        return False, err
    text = '%s; %d large, %d right, %d exceptional, %d skipped; all points over %s' % (
        show_cost(c), big, ch.stat['right'] - big, ch.stat['exceptional'], ch.stat['skipped'], full or 'no field')
    if fill:
        text += '; rounds ' + ' '.join(str(fill.get(r, 0)) + 's' * (r in squares) for r in range(1, max(fill) + 1))
    miss = [' and '.join('%s %s %s' % (show_vec(l), op, show_vec(r)) for op, l, r in cl) for cl, h, k in zip(f.unless, ch.hit, f.kinds) if not h and k != 'needless']
    ok = not miss
    miss += [c['text'] for c, h in zip(f.cases, ch.casehit) if not h]
    if unpaid(f):
        text += '; leaves ' + show_cost(unpaid(f))
    if miss:
        text += '; never met: ' + ' | '.join(miss)
    return not miss or ok and bool(f.rare), text


def one(job):
    FREE.seed(3)
    try:
        return check(parse_formula(job[0], load_reps()), job[1])
    except FormatError as e:
        return False, str(e)


def main(args):
    budget, quiet, jobs = 60000, False, os.cpu_count()
    while args and args[0].startswith('-'):
        if args[0] == '-n':
            budget, args = int(args[1]), args[2:]
        elif args[0] == '-j':
            jobs, args = int(args[1]), args[2:]
        else:
            quiet, args = True, args[1:]
    bad, paths = 0, catalogue(args)
    for path, (ok, text) in zip(paths, multiprocessing.Pool(min(jobs, len(paths))).imap(one, [(p, budget) for p in paths])):
        bad += not ok
        if not ok or not quiet:
            print('%-4s %s: %s' % ('ok' if ok else 'FAIL', os.path.basename(path)[:-8], text), flush=True)
    print('%d formulas, %d failed' % (len(paths), bad))
    return bad > 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
