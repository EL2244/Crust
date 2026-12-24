"""Parser and data model for .formula files and reps.txt (see ../FORMAT.md). Standard library only."""
import os, re, glob
from fractions import Fraction

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


# further catalogues: directories that hold catalogue/FAMILY/.., named in FORMULA_ROOTS and separated by colons
ROOTS = [ROOT] + [os.path.abspath(p) for p in os.environ.get('FORMULA_ROOTS', '').split(':') if p]


def files(pattern):
    return sorted(p for r in ROOTS for p in glob.glob(os.path.join(r, 'catalogue', pattern)))


class FormatError(Exception):
    pass

# ---------------------------------------------------------------- expressions
# ('n', int) ('v', name) ('+', l, r) ('-', l, r) ('neg', e) ('*', [factors]) ('^', e, k)
# ('/', e, k) ('br', e) ('sel', m, u, v) ('fn', name, e)   name in inv, sqrt, iszero

TOKEN = re.compile(r"\s*(?:(\d+)|([A-Za-z][A-Za-z0-9_]*'*(?:\.[xyl])?)|(!=|[-+^/()\[\],=*]))")
FUNCS = ('inv', 'sqrt', 'iszero', 'sel')


def tokenize(s):
    out, i = [], 0
    s = s.rstrip()
    while i < len(s):
        m = TOKEN.match(s, i)
        if not m:
            raise FormatError('cannot read %r at %r' % (s, s[i:]))
        out.append(('n', int(m.group(1))) if m.group(1) else ('v', m.group(2)) if m.group(2) else ('o', m.group(3)))
        i = m.end()
    return out


class Parser:
    def __init__(self, s, division=False):
        self.s, self.t, self.i, self.division = s, tokenize(s), 0, division

    def peek(self):
        return self.t[self.i] if self.i < len(self.t) else ('o', None)

    def isop(self, o):
        return self.peek() == ('o', o)

    def eat(self, o):
        if not self.isop(o):
            raise FormatError('expected %r in %r' % (o, self.s))
        self.i += 1

    def done(self):
        return self.i >= len(self.t)

    def expr(self):
        if self.isop('-'):
            self.i += 1
            e = ('neg', self.term())
        else:
            e = self.term()
        while self.isop('+') or self.isop('-'):
            o = self.peek()[1]
            self.i += 1
            e = (o, e, self.term())
        return e

    def starts_atom(self):
        k, v = self.peek()
        return k in 'nv' or v in ('(', '[')

    def term(self):
        fs = [self.power()]
        while True:
            if self.isop('*'):
                self.i += 1
                fs.append(self.power())
            elif self.isop('/'):
                self.i += 1
                k, v = self.peek()
                if self.division:
                    fs = [('div', fs[0] if len(fs) == 1 else ('*', fs), self.power())]
                    continue
                if k != 'n' or not smooth(v):
                    raise FormatError('only division by numbers 2^i 3^j: %r' % self.s)
                self.i += 1
                fs = [('/', fs[0] if len(fs) == 1 else ('*', fs), v)]
            elif self.starts_atom():
                fs.append(self.power())
            else:
                break
        return fs[0] if len(fs) == 1 else ('*', fs)

    def power(self):
        e = self.atom()
        if self.isop('^'):
            self.i += 1
            k, v = self.peek()
            if k != 'n':
                raise FormatError('exponent must be a number: %r' % self.s)
            self.i += 1
            e = ('^', e, v)
        return e

    def atom(self):
        k, v = self.peek()
        self.i += 1
        if k == 'n':
            return ('n', v)
        if k == 'v':
            if v in FUNCS and self.isop('('):
                self.eat('(')
                args = [self.expr()]
                while self.isop(','):
                    self.i += 1
                    args.append(self.expr())
                self.eat(')')
                if len(args) != (3 if v == 'sel' else 1):
                    raise FormatError('wrong number of arguments of %s in %r' % (v, self.s))
                return ('sel',) + tuple(args) if v == 'sel' else ('fn', v, args[0])
            return ('v', v)
        if v in ('(', '['):
            e = self.expr()
            self.eat(')' if v == '(' else ']')
            return ('par', e) if v == '(' else ('br', e)
        raise FormatError('unexpected %r in %r' % (v, self.s))


def smooth(k):
    if k <= 0:
        return False
    for q in (2, 3):
        while k % q == 0:
            k //= q
    return k == 1


def strip(e):
    """Remove the parenthesis nodes."""
    t = e[0]
    if t == 'par':
        return strip(e[1])
    if t in 'nv':
        return e
    if t == '*':
        return ('*', [strip(f) for f in e[1]])
    if t in ('^', '/'):
        return (t, strip(e[1]), e[2])
    if t == 'fn':
        return (t, e[1], strip(e[2]))
    return (t,) + tuple(strip(x) for x in e[1:])


def parse_expr(s, division=False):
    p = Parser(s, division)
    e = p.expr()
    if not p.done():
        raise FormatError('trailing text in %r' % s)
    return strip(e)


def parse_atoms(s):
    """A list of arguments separated by blanks; compound ones are in parentheses."""
    p, out = Parser(s), []
    while not p.done():
        out.append(strip(p.atom()))
    return out


def parse_rel(s):
    """'l = r' or 'l != r' -> (op, l, r)."""
    p = Parser(s)
    l = p.expr()
    op = p.peek()[1]
    if op not in ('=', '!='):
        raise FormatError('expected = or != in %r' % s)
    p.i += 1
    r = p.expr()
    if not p.done():
        raise FormatError('trailing text in %r' % s)
    return (op, strip(l), strip(r))


def children(e):
    t = e[0]
    if t in 'nv':
        return []
    if t == '*':
        return e[1]
    if t in ('^', '/'):
        return [e[1]]
    if t == 'fn':
        return [e[2]]
    return list(e[1:])


def variables(e, acc=None):
    """Variables of e in order of first occurrence."""
    acc = [] if acc is None else acc
    if e[0] == 'v':
        if e[1] not in acc:
            acc.append(e[1])
    for c in children(e):
        variables(c, acc)
    return acc


def subst(e, m):
    t = e[0]
    if t == 'v':
        return m.get(e[1], e)
    if t == 'n':
        return e
    if t == '*':
        return ('*', [subst(f, m) for f in e[1]])
    if t in ('^', '/'):
        return (t, subst(e[1], m), e[2])
    if t == 'fn':
        return (t, e[1], subst(e[2], m))
    return (t,) + tuple(subst(x, m) for x in e[1:])


def show(e, prec=0, mul=' ', name=lambda v: v):
    """Text of an expression. prec: 0 sum, 1 term, 2 factor, 3 atom."""
    t = e[0]
    s = lambda x, p: show(x, p, mul, name)
    par = lambda x, p: '(' + x + ')' if prec > p else x
    if t == 'n':
        return str(e[1]) if e[1] >= 0 else '(%d)' % e[1]
    if t == 'v':
        return name(e[1])
    if t in '+-':
        return par('%s %s %s' % (s(e[1], 0), t, s(e[2], 1)), 0)
    if t == 'neg':
        return par('-' + s(e[1], 1), 0)
    if t == '*':
        return par(mul.join(s(f, 2) for f in e[1]), 1)
    if t == '^':
        return par('%s^%d' % (s(e[1], 3), e[2]), 2)
    if t == '/':
        return par('%s / %d' % (s(e[1], 1), e[2]), 1)
    if t == 'br':
        return '[' + s(e[1], 0) + ']'
    if t == 'sel':
        return 'sel(%s, %s, %s)' % tuple(s(x, 0) for x in e[1:])
    return '%s(%s)' % (e[1], s(e[2], 0))

# ---------------------------------------------------------------- polynomials: {monomial: Fraction}
# a monomial is a sorted tuple of (variable, exponent)


def padd(p, q, c=1):
    r = dict(p)
    for m, k in q.items():
        v = r.get(m, 0) + c * k
        if v:
            r[m] = v
        else:
            r.pop(m, None)
    return r


_mm = {}


def mmul(m, n):
    if not m:
        return n
    if not n:
        return m
    r = _mm.get((m, n))
    if r is None:
        d = dict(m)
        for v, k in n:
            d[v] = d.get(v, 0) + k
        r = tuple(sorted(d.items()))
        if len(_mm) > 2000000:
            _mm.clear()
        _mm[m, n] = r
    return r


def pmul(p, q):
    r = {}
    for m, a in p.items():
        for n, b in q.items():
            k = mmul(m, n)
            r[k] = r.get(k, 0) + a * b
    return {m: c for m, c in r.items() if c}


def ppow(p, k):
    r = {(): 1}
    for _ in range(k):
        r = pmul(r, p)
    return r


def poly(e, env=None):
    """Expand e; env maps variables to polynomials."""
    t = e[0]
    if t == 'n':
        return {(): e[1]} if e[1] else {}
    if t == 'v':
        return env[e[1]] if env and e[1] in env else {((e[1], 1),): 1}
    if t == '+':
        return padd(poly(e[1], env), poly(e[2], env))
    if t == '-':
        return padd(poly(e[1], env), poly(e[2], env), -1)
    if t == 'neg':
        return padd({}, poly(e[1], env), -1)
    if t == '*':
        r = {(): 1}
        for f in e[1]:
            r = pmul(r, poly(f, env))
        return r
    if t == '^':
        return ppow(poly(e[1], env), e[2])
    if t == '/':
        return padd({}, poly(e[1], env), Fraction(1, e[2]))
    if t == 'br':
        return poly(e[1], env)
    if t == 'sel':
        m, u, v = (poly(x, env) for x in e[1:])
        return padd(v, pmul(m, padd(u, v, -1)))
    raise FormatError('%s(..) must be the whole right side of a line' % e[1])


def linear_in(p, v):
    """(c, r) with p = c v + r, c and r free of v; None if p is not linear in v."""
    c, r = {}, {}
    for m, k in p.items():
        d = dict(m).get(v, 0)
        if d > 1:
            return None
        if d == 1:
            c[tuple(x for x in m if x[0] != v)] = k
        else:
            r[m] = k
    return (c, r) if c else None

# ---------------------------------------------------------------- representations


class Clause:
    """Conditions of a representation for finite points or for the point at infinity."""
    def __init__(self):
        self.eqs = []       # (lhs, rhs, solved variable or None)
        self.nonzero = []   # expressions
        self.sample = None  # (parameter, numerator, denominator, [(var, expr)])
        self.sets = []      # for the checker only: (variable, expression with divisions)


class Rep:
    def __init__(self, name, coords, family):
        self.name, self.coords, self.family = name, coords, family
        self.title, self.fin, self.inf = '', Clause(), None


def parse_eq_for(s, coords):
    m = re.match(r'(.*?)\s+for\s+(\S+)$', s)
    op, l, r = parse_rel(m.group(1) if m else s)
    if op != '=':
        raise FormatError('expected an equation: %r' % s)
    v = m.group(2) if m else None
    if v is None:
        vs = variables(l)
        if len(vs) == 1 and vs[0] not in variables(r) and linear_in(poly(l), vs[0]) and (coords is None or vs[0] in coords):
            v = vs[0]
    elif not linear_in(poly(('-', l, r)), v):
        raise FormatError('not linear in %s: %r' % (v, s))
    return (l, r, v)


def parse_reps(path, family, reps):
    cur = cl = None
    for n, raw in enumerate(open(path), 1):
        s = raw.split('#')[0].strip()
        if not s:
            continue
        try:
            k, _, rest = s.partition(' ')
            if k == 'rep':
                w = rest.split()
                if w[0] in reps:
                    raise FormatError('representation %s is defined twice' % w[0])
                if set(w[1:]) & set('xyab'):
                    raise FormatError('x, y, a, b are reserved in a representation')
                cur = reps[w[0]] = Rep(w[0], w[1:], family)
                cl = cur.fin
            elif k == 'title':
                cur.title = rest.strip()
            elif k == 'infinity':
                cl = cur.inf = Clause()
            elif k == 'nonzero':
                cl.nonzero += parse_atoms(rest)
            elif k == 'set':
                v, _, e = rest.partition('=')
                cl.sets.append((v.strip(), parse_expr(e, True)))
            elif k == 'sample':
                head, _, body = rest.partition(':')
                z, _, w = head.partition('=')
                num, _, den = w.rpartition('/')
                cl.sample = (z.strip(), parse_expr(num), parse_expr(den),
                             [(show(parse_rel(x)[1]), parse_rel(x)[2]) for x in body.split(',')])
            else:
                cl.eqs.append(parse_eq_for(s, cur.coords))
        except FormatError as e:
            raise FormatError('%s:%d: %s' % (path, n, e))
    return reps


def load_reps():
    reps = parse_reps(os.path.join(ROOT, 'reps.txt'), None, {})
    for p in files('*/reps.txt'):
        parse_reps(p, os.path.basename(os.path.dirname(p)), reps)
    return reps

# ---------------------------------------------------------------- formulas


def split_top(s, sep=','):
    out, d, cur = [], 0, ''
    for ch in s:
        d += ch in '(['
        d -= ch in ')]'
        if ch == sep and d == 0:
            out.append(cur.strip())
            cur = ''
        else:
            cur += ch
    out.append(cur.strip())
    return [x for x in out if x]


def show_vec(v):
    s = ''
    for p, k in v.items():
        t = p if abs(k) == 1 else '%d %s' % (abs(k), p)
        s += ('-' + t if k < 0 else t) if not s else (' - ' if k < 0 else ' + ') + t
    return s or 'O'


def vadd(u, v, c=1):
    r = dict(u)
    for p, k in v.items():
        r[p] = r.get(p, 0) + c * k
        if not r[p]:
            del r[p]
    return r


class Formula:
    def __init__(self):
        self.id = self.title = self.family = self.path = None
        self.note, self.cite, self.status = [], [], None
        self.curve_a = None          # expression, or None for any a
        self.cost_text, self.lanes, self.rounds_text, self.exact = None, None, None, True
        self.periodic, self.generator, self.imports = False, None, []
        self.exact_items = []        # for each exceptional case: named by unless (True), or by excluding or needless
        self.kinds = []              # for each exceptional case: unless, excluding or needless
        self.witnesses = []          # (right or wrong, text, line): inputs over the rationals for the cases of excluding
        self.exactly = None          # (relations, Lean text): when the statements hold in the cases of excluding
        self.sharp = []              # proof script for the theorem without the cases of needless
        self.masks = []              # inputs that the hypotheses force to be 0 or 1
        self.unused = []             # computed values that nothing reads (the code computes them)
        self.test = False            # the cases of unless are those in which a test accepts
        self.leaves = None           # the multiplications that the arguments of the results leave undone
        self.rare = None             # why the checker may never meet some case
        self.const, self.nonzero, self.where = [], [], []
        self.points = []             # (name, rep, args)
        self.names = {}              # named integer combinations of the input points
        self.ins, self.outs = [], []
        self.lines = []              # dicts: var, expr, round, kind in line|ghost|inv|sqrt|iszero|given
        self.results = []            # (vector, text, rep, args)
        self.claims = []             # (op, l, r)
        self.unless = []             # lists of literals (op, lvec, rvec)
        self.cases = []              # dicts: conds, concl, proof, identity, iff
        self.proof = []              # proof script tree
        self.lean = None             # hand-written tactic text

    def vec(self, s, names=None):
        """An integer combination of points -> {input point: integer}."""
        names = self.names if names is None else names
        r = {}
        for m, k in poly(parse_expr(s)).items():
            if len(m) != 1 or m[0][1] != 1 or k != int(k):
                raise FormatError('not an integer combination of points: %r' % s)
            p = m[0][0]
            if p == 'O':
                continue
            if p not in names:
                raise FormatError('unknown point %s' % p)
            r = vadd(r, names[p], int(k))
        return r

    def literal(self, s, names=None):
        op = '!=' if '!=' in s else '='
        if s.count('=') != 1:
            raise FormatError('expected one equation between points: %r' % s)
        l, r = s.split(op)
        return (op, self.vec(l, names), self.vec(r, names))

    def real_lines(self):
        return [l for l in self.lines if l['kind'] == 'line']

    def extra_inputs(self):
        x = [l['var'] for l in self.lines if l['kind'] in ('inv', 'sqrt', 'iszero', 'given')]
        ks = set()

        def walk(e):
            if e[0] == '/':
                ks.add(e[2])
            for c in children(e):
                walk(c)
        for l in self.real_lines():
            walk(l['expr'])
        if any(k % 2 == 0 for k in ks):
            x.append('half')
        if any(k % 3 == 0 for k in ks):
            x.append('third')
        return x

    def probes(self):
        """Computed values that the side conditions of extra inputs speak of and that are not results."""
        defined, r = {l['var'] for l in self.real_lines()}, []
        for l in self.lines:
            if l['kind'] in ('inv', 'sqrt', 'iszero', 'given'):
                es = [l['expr']] if l['kind'] != 'given' else list(l['expr'])
                for e in es:
                    r += [v for v in variables(e) if v in defined and v not in r and v not in self.outs]
        # the same for the values from which a ghost is made, if a statement names that ghost
        es = [a for x in self.results for a in x[3]] + [y for c in self.claims for y in c[1:]]
        es += [y for c in self.cases for k in c['concl'] for y in (k[4] if k[0] == 'rep' else k[1:])]
        stated = {v for e in es for v in variables(e)}
        for l in reversed(self.lines):
            if l['kind'] == 'ghost' and l['var'] in stated:
                stated |= set(variables(l['expr']))
                r += [v for v in variables(l['expr']) if v in defined and v not in r and v not in self.outs]
        return r

    def ghosts(self):
        """Variables of the statement that the program neither reads nor computes."""
        known = set(self.ins) | {l['var'] for l in self.lines} | {'a', 'b'}
        g = []
        es = [a for _, _, args in self.points for a in args] + self.nonzero
        es += [x for l, r, _ in self.where for x in (l, r)] + ([self.curve_a] if self.curve_a else [])
        for e in es:
            g += [v for v in variables(e) if v not in known and v not in g]
        return g


def find_formula(fid):
    c = files('*/' + fid + '.formula')
    if len(c) != 1:
        raise FormatError('formula %s: %d files' % (fid, len(c)))
    return c[0]


def parse_body(rows, macros, reps, counter):
    """Program lines, with macros and calls expanded."""
    out = []
    for n, text in rows:
        code, _, com = text.partition('#')
        code, com = code.strip(), com.strip()
        if not code:
            continue
        rnd = int(com.split()[0]) if re.match(r'-?\d+(\s|$)', com) else None
        try:
            if code.startswith('given '):
                v, _, eq = code[6:].partition(':')
                op, l, r = parse_rel(eq)
                out.append(dict(var=v.strip(), expr=(l, r), round=rnd, kind='given'))
                continue
            kind = 'line'
            if code.startswith('ghost '):
                kind, code = 'ghost', code[6:]
            lhs, _, rhs = code.partition('=')
            m = re.match(r'\s*(call\s+)?([A-Za-z][-\w]*)\((.*)\)\s*$', rhs)
            if m and (m.group(1) or m.group(2) in macros):
                if m.group(1):
                    g = parse_formula(find_formula(m.group(2)), reps)
                    ps, rs, body = g.ins, g.outs, [l for l in g.lines if l['kind'] != 'ghost']
                else:
                    ps, rs, body = macros[m.group(2)]
                args, res = [parse_expr(x) for x in split_top(m.group(3))], [x.strip() for x in lhs.split(',')]
                if len(args) != len(ps) or len(res) != len(rs):
                    raise FormatError('%s takes %d arguments and gives %d results' % (m.group(2), len(ps), len(rs)))
                counter[0] += 1
                ren = dict(zip(ps, args))
                tag = res[0].replace("'", 'p') if res[0] != '_' else 'c%d' % counter[0]
                for l in body:
                    v = l['var']
                    new = res[rs.index(v)] if v in rs and res[rs.index(v)] != '_' else v.replace("'", 'p') + '_' + tag
                    ren[v] = ('v', new)
                    ex = tuple(subst(x, ren) for x in l['expr']) if l['kind'] == 'given' else subst(l['expr'], ren)
                    r0 = l['round'] if rnd is None else (rnd - 1 + l['round'] if l['round'] is not None else None)
                    out.append(dict(var=new, expr=ex, round=r0, kind=l['kind'] if kind == 'line' else 'ghost'))
                continue
            e, v = parse_expr(rhs), lhs.strip()
            if not re.match(r"[A-Za-z][A-Za-z0-9_]*'*$", v):
                raise FormatError('cannot read the line %r' % code)
            if e[0] == 'fn':
                kind, e = e[1], e[2]
            out.append(dict(var=v, expr=e, round=rnd, kind=kind))
        except FormatError as err:
            raise FormatError('line %d: %s' % (n, err))
    return out


COMMAND = re.compile(r'[«#@]|/-|\b(abbrev|alias|attribute|axiom|class|\w*def|do|\w*elab\w*|end|example|export|include|inductive|infix[lr]?|initialize|instance|'
                     r'lemma|local|macro\w*|mutual|namespace|notation\w*|omit|opaque|open|postfix|prefix|run_\w+|scoped|section|set_option|\w*seal|'
                     r'\w*simproc\w*|structure|syntax|theorem|unif_hint|universe|variable)\b')


def parse_script(rows):
    """Proof script: nested lists [(keyword, text, line number, sub-script)] by indentation."""
    def block(i, ind):
        out = []
        while i < len(rows) and rows[i][1] >= ind:
            n, d, text = rows[i]
            k, _, rest = text.strip().partition(' ')
            if k == 'lean':      # raw tactic text: all lines indented deeper
                j = i + 1
                while j < len(rows) and rows[j][1] > d:
                    j += 1
                base = rows[i + 1][1] if j > i + 1 else 0
                out.append((k, '\n'.join(([rest] if rest else []) + [r[2][base:] for r in rows[i + 1:j]]), n, []))
                if COMMAND.search(out[-1][1]):
                    raise FormatError('lean takes tactics only: ' + COMMAND.search(out[-1][1])[0])
                i = j
                continue
            sub, i = block(i + 1, d + 1)
            out.append((k, rest.split('#')[0].strip(), n, sub))
        return out, i
    rows = [r for r in rows if r[2].strip() and not r[2].strip().startswith('#')]
    return block(0, 0)[0]


def parse_formula(path, reps=None, text=None):
    reps = reps or load_reps()
    f = Formula()
    f.path, f.family = path, os.path.basename(os.path.dirname(path))
    src = open(path).read() if text is None else text
    rows = [(n, len(r) - len(r.lstrip()), r) for n, r in enumerate(src.split('\n'), 1)]
    if any(c.isspace() and c not in ' \n' for c in src):
        raise FormatError('%s: white space other than blanks' % path)
    macros, i, counter = {}, 0, [0]

    def until_end(i):
        j = i
        while j < len(rows) and rows[j][2].rstrip() != 'end':
            j += 1
        if j == len(rows):
            raise FormatError('missing end')
        return rows[i:j], j + 1

    def point_rep(s):
        w = s.strip().split(None, 1)
        if w[0] not in reps:
            raise FormatError('unknown representation %s' % w[0])
        args = parse_atoms(w[1] if len(w) > 1 else '')
        if len(args) != len(reps[w[0]].coords):
            raise FormatError('%s has %d coordinates' % (w[0], len(reps[w[0]].coords)))
        return reps[w[0]], args
    f.point_rep = point_rep

    def conclusions(s):
        out = []
        for c in split_top(s):
            if ':' in c:
                v, _, r = c.partition(':')
                out.append(('rep', f.vec(v), v.strip()) + point_rep(r))
            else:
                out.append(parse_rel(c))
        return out

    while i < len(rows):
        n, ind, raw = rows[i]
        i += 1
        if not raw.strip() or raw.lstrip().startswith('#'):
            continue
        k, _, rest = raw.strip().partition(' ')
        try:
            if ind:
                raise FormatError('a keyword stands at the start of a line')
            if k in ('title', 'note', 'cite'):
                while i < len(rows) and rows[i][1] > 0 and rows[i][2].strip():
                    rest += ' ' + rows[i][2].strip()
                    i += 1
                if '-/' in rest or '/-' in rest:
                    raise FormatError('this text goes into a comment in Lean and cannot hold -/ or /-')
                if k == 'title':
                    f.title = rest.strip()
                else:
                    getattr(f, k).append(rest.strip())
                continue
            rest = rest.split('#')[0].strip()
            while k != 'status' and (rest.endswith('|') or rest.endswith(',')):   # long lists go on
                rest += ' ' + rows[i][2].split('#')[0].strip()
                i += 1
            if k == 'formula':
                f.id = rest
            elif k == 'generator':
                if rest not in ('gen_common.py', 'gen_lanes.py'):
                    raise FormatError('unknown generator %r' % rest)
                f.generator = rest
            elif k == 'import':
                f.imports += rest.split()
            elif k == 'status':
                f.status = rest
            elif k == 'curve':
                f.curve_a = None if rest == 'any' else parse_rel(rest)[2]
            elif k == 'cost':
                f.cost_text = rest
            elif k == 'lanes':
                f.lanes = int(rest)
            elif k == 'rounds':
                f.rounds_text, f.periodic = int(rest.split()[0]), rest.endswith('periodic')
            elif k == 'const':
                f.const += rest.split()
            elif k == 'nonzero':
                f.nonzero += parse_atoms(rest)
            elif k == 'where':
                f.where += [parse_eq_for(x, None) for x in split_top(rest)]
            elif k == 'in':
                p, _, r = rest.partition(':')
                p = p.strip()
                f.points.append((p,) + point_rep(r))
                f.names[p] = {p: 1}
            elif k == 'let':
                p, _, r = rest.partition('=')
                f.names[p.strip()] = f.vec(r)
            elif k == 'macro':
                m = re.match(r'(\w+)\((.*)\)\s*->\s*(.*)', rest)
                body, i = until_end(i)
                macros[m.group(1)] = (split_top(m.group(2)), re.split(r'[,\s]+', m.group(3).strip()),
                                      parse_body([(a, c) for a, _, c in body], macros, reps, counter))
            elif k == 'program':
                a, _, b = rest.partition('->')
                f.ins, f.outs = a.split(), b.split()
                body, i = until_end(i)
                f.lines = parse_body([(a, c) for a, _, c in body], macros, reps, counter)
            elif k == 'out':
                v, _, r = rest.partition(':')
                f.results.append((f.vec(v), v.strip()) + point_rep(r))
            elif k == 'claim':
                f.claims += [parse_rel(x) for x in split_top(rest)]
            elif k in ('unless', 'excluding', 'needless'):
                for item in rest.split('|'):
                    m = re.match(r'(.*[^!])=\s*\+-(.*)', item)
                    items = [m.group(1) + '=' + m.group(2), m.group(1) + '= -(' + m.group(2) + ')'] if m else [item]
                    f.unless += [[f.literal(x) for x in it.split(' and ')] for it in items]
                    f.exact_items += [k == 'unless'] * len(items)
                    f.kinds += [k] * len(items)
                f.exact = all(f.exact_items)
                j = i
                while j < len(rows) and rows[j][1] > 0 and rows[j][2].strip():
                    j += 1
                steps, i = parse_script(rows[i:j]), j
                if k == 'needless':
                    f.sharp += steps
                elif k == 'excluding' and all(s[0] in ('right', 'wrong') for s in steps):
                    f.witnesses += [s[:3] for s in steps]
                elif steps:
                    raise FormatError('indented lines: right and wrong under excluding, steps under needless')
            elif k == 'exactly':
                j = i
                while j < len(rows) and rows[j][1] > 0 and rows[j][2].strip():
                    j += 1
                steps, i = parse_script(rows[i:j]), j
                if f.exactly or [s[0] for s in steps] != ['lean']:
                    raise FormatError('exactly stands once, with one indented step lean')
                f.exactly = ([parse_rel(x) for x in split_top(rest)], steps[0][1])
            elif k == 'unused':
                f.unused += rest.split()
            elif k == 'test':
                f.test = True
            elif k == 'mask':
                f.masks += rest.split()
            elif k == 'leaves':
                f.leaves = rest
            elif k == 'rare':
                f.rare = rest or 'yes'
            elif k in ('case', 'identity'):
                c, _, r = rest.partition('->')
                if k == 'identity' and not r:
                    c, r = '', c
                if k == 'case':
                    conds = 'exceptional' if c.strip() == 'exceptional' else [f.literal(x) for x in c.split(' and ')]
                else:
                    conds = [parse_eq_for(x, None) for x in split_top(c)]
                case = dict(kind=k, conds=conds, concl=conclusions(r), text=rest, proof=[])
                j = i
                while j < len(rows) and rows[j][1] > 0 and rows[j][2].strip():
                    j += 1
                case['proof'], i = parse_script(rows[i:j]), j
                f.cases.append(case)
            elif k == 'proof':
                body, i = until_end(i)
                f.proof = parse_script(body)
            else:
                raise FormatError('unknown keyword %r' % k)
        except FormatError as e:
            raise FormatError('%s:%d: %s' % (path, n, e))
    validate(f)
    return f


STATUS = re.compile(r'(in the code: [^;]+|not in the code|background)(; .*)?$')


def scales_only(f, u):
    """u is no coordinate by itself: it occurs only inside compound arguments of the input points."""
    return all(a != ('v', u) for _, _, args in f.points for a in args) and all(v != u for _, _, v in f.where)


def is_mask(e, masks):
    """0 or 1 by construction."""
    if e[0] == 'sel':
        return all(is_mask(x, masks) for x in e[1:])
    if e[0] == '-':
        return e[1] == ('n', 1) and is_mask(e[2], masks)
    return e in (('n', 0), ('n', 1)) or (e[0] == 'v' and e[1] in masks)


def single_products(e, const):
    """A sum whose terms have at most one multiplication or squaring each, of factors that need none."""
    if e[0] in '+-':
        return single_products(e[1], const) and single_products(e[2], const)
    if e[0] in ('neg', '/'):
        return single_products(e[1], const)
    c = {}
    count(e, const, c)
    return sum(c.values()) <= 1


def left_open(f):
    """The arguments of results that the program does not make: [(coordinate, expression, products or None)], each once.
    None: the expression has a ghost. Left out is what an input state holds in the same form (v for v')."""
    free = set(f.ghosts()) | {l['var'] for l in f.lines if l['kind'] == 'ghost'}
    defs = {v: r for l, r, v in f.where if l == ('v', v)}
    seen = [poly(x) for _, _, args in f.points for a in args for x in (a, subst(a, defs))]
    out = []
    for _, _, rep, args in f.results:
        for k, e in zip(rep.coords, args):
            c, ghost = {}, set(variables(e)) & free
            count(e, set(f.const) | {'a', 'b'}, c)
            if (c or ghost) and poly(e) not in seen and poly(subst(e, {v: ('v', v.rstrip("'")) for v in variables(e)})) not in seen:
                seen.append(poly(e))
                out.append((k, e, None if ghost else c))
    return out


def unpaid(f):
    """The products of computed or input values in left_open."""
    c = {}
    for _, _, x in left_open(f):
        for k, v in (x or {}).items():
            c[k] = c.get(k, 0) + v
    return c


def dead(f):
    """The computed values on which no result and no side condition depends."""
    live, out = set(f.outs) | set(f.probes()), []
    for l in reversed(f.lines):
        if l['kind'] == 'line' and l['var'] not in live:
            out.append(l['var'])
        elif l['kind'] != 'ghost':
            live |= {u for e in (l['expr'] if l['kind'] == 'given' else [l['expr']]) for u in variables(e)}
    return out[::-1]


def at_infinity(f, cl):
    """In this case a result is O, and its coordinate system holds finite points only."""
    from algebra import int_solve
    zeros = [vadd(l, r, -1) for op, l, r in cl if op == '=']
    return any(not rep.inf and int_solve(zeros, v) is not None for v, _, rep, _ in f.results)


def validate(f):
    def bad(s):
        raise FormatError('%s: %s' % (f.path, s))
    if not f.id or not f.title or not f.cost_text or not f.lines:
        bad('formula, title, cost and program are required')
    if not (f.results or f.claims or f.cases):
        bad('nothing is stated: out, claim, case or identity is required')
    if os.path.basename(f.path) != f.id + '.formula':
        bad('the file must be named %s.formula' % f.id)
    computed = {l['var'] for l in f.lines}
    hyps = [a for _, _, args in f.points for a in args] + f.nonzero + [x for w in f.where for x in w[:2]]
    hyps += [x for c in f.cases if c['kind'] == 'identity' for w in c['conds'] for x in w[:2]]
    for u in [u for c in (f.exactly or [[]])[0] for e in c[1:] for u in variables(e)]:
        if u not in f.ins + f.ghosts() + ['a', 'b']:
            bad('exactly speaks of %s, which is no input' % u)
    for u in [u for e in hyps + ([f.curve_a] if f.curve_a else []) for u in variables(e)]:
        if u in computed:
            bad('%s is computed by the program and cannot stand in a hypothesis' % u)
    for c in f.cases:
        vs = [w[2] for w in c['conds']] if c['kind'] == 'identity' else []
        if len(set(vs)) < len(vs):
            bad('an identity defines a variable twice: ' + c['text'])
    tied = {u for _, _, args in f.points for a in args for u in variables(a)} - set(variables(f.curve_a) if f.curve_a else [])
    for l, r, v in f.where * 2:
        if set(variables(l) + variables(r)) & tied:
            tied.add(v)
    for u in f.const:
        if u in tied and not scales_only(f, u):
            bad('%s is a coordinate of a point and cannot be a constant' % u)
    masks = set(f.masks)
    for l in f.lines:
        if l['kind'] == 'iszero' or (l['kind'] == 'line' and is_mask(l['expr'], masks) and variables(l['expr'])):
            masks.add(l['var'])
        c = {}
        if l['kind'] in ('sqrt', 'iszero') and not count(l['expr'], set(f.const) | {'a', 'b'}, c) and c:
            bad('the argument in the line of %s has products' % l['var'])
        for x in ([] if l['kind'] in ('given', 'ghost') else walk(l['expr'])):
            if x[0] == 'sel' and not is_mask(x[1], masks):
                bad('the first argument of sel in the line of %s is no mask' % l['var'])
            if x[0] == 'br' and not single_products(x[1], set(f.const) | {'a', 'b'}):
                bad('[..] in the line of %s is no sum of single products' % l['var'])
    real, ghost = set(f.ins), set(f.ghosts()) | {'a', 'b'}
    if len(real) != len(f.ins):
        bad('an input is named twice')
    for l in f.lines:
        v = l['var']
        if v in real or v in ghost or v in ('half', 'third', 'O', 'Pt', 'Rep', 'IsAff', 'Slp', 'Over', 'key', 'poly'):
            bad('%s is defined twice or reserved (a, b are the curve coefficients)' % v)
        es = list(l['expr']) if l['kind'] == 'given' else [l['expr']]
        for u in [u for e in es for u in variables(e)]:
            if u not in real and not (l['kind'] == 'ghost' and u in ghost) and not (l['kind'] == 'given' and u == v):
                bad('%s is used in the line of %s before it is defined' % (u, v))
        (ghost if l['kind'] == 'ghost' else real).add(v)
    for v in f.outs:
        if v not in {l['var'] for l in f.lines if l['kind'] != 'ghost'}:
            bad('result %s is not computed by a line' % v)
    for p in f.names:
        if p in real or p in ghost:
            bad('%s names both a point and a variable' % p)
    visible = set(f.ins) | set(f.outs) | ghost | set(f.extra_inputs()) | set(f.probes())
    es = [a for r in f.results for a in r[3]] + [x for c in f.claims for x in c[1:]]
    for c in f.cases:
        for k in c['concl']:
            es += list(k[4]) if k[0] == 'rep' else list(k[1:])
    own = {v for c in f.cases if c['kind'] == 'identity' for l, r, _ in c['conds'] for v in variables(l) + variables(r)}
    for u in [u for e in es for u in variables(e)]:
        if u not in visible and u not in own:
            bad('%s is stated of %s, which is no input, result or ghost' % ('something', u))
    stated = {u for e in es for u in variables(e)}
    for l in reversed(f.lines):
        if l['kind'] == 'ghost' and l['var'] in stated:
            stated |= set(variables(l['expr']))
    if set(f.outs) - stated:
        bad('results of which nothing is stated: ' + ' '.join(v for v in f.outs if v not in stated))
    if set(dead(f)) != set(f.unused) or f.unused and f.family != 'shipped':
        bad('values that nothing reads: %s (only the family shipped may have them, listed under "unused")' % ' '.join(dead(f)))
    if f.test and (f.results or not f.claims):
        bad('a test has claim lines and no out line')
    if unpaid(f) != (parse_cost(f.leaves) if f.leaves else {}):
        bad('the arguments of the results leave %s undone, which "leaves" must say' % show_cost(unpaid(f)))
    read = {u for l in f.lines if l['kind'] not in ('given', 'ghost') for u in variables(l['expr'])}
    degree = lambda l, r, v: max([dict(m).get(v, 0) for m in poly(('-', l, r))] or [0])
    for v, (l, r) in [(x['var'], x['expr']) for x in f.lines if x['kind'] == 'given']:
        roots = [c for c in f.claims if c[0] == '=' and degree(c[1], c[2], v) == 2 and set(variables(c[1]) + variables(c[2])) <= read | set(f.outs)]
        if degree(l, r, v) < 2 and not roots:
            bad('given %s is linear: a claim must say of which value that the program has it is a root' % v)

# ---------------------------------------------------------------- cost and rounds


def count(e, const, c, lazy=False):
    """Add the operations of e to the counter c; returns True if e is a constant."""
    t = e[0]
    if t == 'n':
        return True
    if t == 'v':
        return e[1] in const
    if t == 'br':
        inner = {}
        count(e[1], const, inner)
        k = inner.pop('M', 0) + inner.pop('S', 0)
        key = 'D' if k == 2 else 'D%d' % k
        inner[key] = inner.get(key, 0) + 1
        for x, y in inner.items():
            c[x] = c.get(x, 0) + y
        return False
    ks = [count(x, const, c) for x in children(e)]
    if t == '*':
        nv = ks.count(False)
        named = any(k and variables(x) for k, x in zip(ks, e[1]))
        if nv > 1:
            c['M'] = c.get('M', 0) + nv - 1
        if nv and named:
            c['C'] = c.get('C', 0) + 1
    elif t == '^' and not ks[0]:
        k = e[2]
        c['S'] = c.get('S', 0) + k.bit_length() - 1
        if bin(k).count('1') > 1:
            c['M'] = c.get('M', 0) + bin(k).count('1') - 1
    return all(ks)


ORDER = ['I', 'R', 'M', 'S', 'D', 'C']


def cost(f):
    c, const = {}, set(f.const) | {'a', 'b'}
    for l in f.lines:
        if l['kind'] == 'line':
            if count(l['expr'], const, c):
                const.add(l['var'])
        elif l['kind'] == 'inv':
            count(l['expr'], const, c)
            c['I'] = c.get('I', 0) + 1
        elif l['kind'] in ('sqrt', 'given'):
            c['R'] = c.get('R', 0) + 1
    return c


def show_cost(c):
    ks = sorted(c, key=lambda k: (ORDER.index(k[0]), k))
    return ' + '.join('%d%s' % (c[k], k) for k in ks if c[k]) or '0M'


def parse_cost(s):
    c = {}
    for t in s.split('+'):
        m = re.match(r'\s*(\d+)\s*([IRMSC]|D\d*)\s*$', t)
        if not m:
            raise FormatError('cannot read the cost %r' % s)
        if int(m.group(1)):
            c[m.group(2)] = int(m.group(1))
    return c


def schedule(f):
    """Checks the round marks; returns {round: number of multiplications} or None if there are no marks."""
    if all(l['round'] is None for l in f.lines):
        return None
    if not f.periodic:
        return run_schedule(f, {v: 0 for v in f.ins})[0]
    # a loop whose turns overlap: the input v is the result v' of the turn before
    never = -10**9
    ready = run_schedule(f, {v: never for v in f.ins})[1]
    return run_schedule(f, {v: ready[v + "'"] - f.rounds_text if v + "'" in f.outs else never for v in f.ins})[0]


def run_schedule(f, ready):
    fill, const, low = {}, set(f.const) | {'a', 'b'}, -10**9 if f.periodic else 0
    ready.update(half=low, third=low)

    def depth(e):
        c, d = {}, max([depth(x) for x in children(e)] or [0])
        inner = {}
        count(e, const, c)
        for x in children(e):
            count(x, const, inner)
        return d + (1 if e[0] in '*^' and sum(v for k, v in c.items() if k in 'MS') > sum(v for k, v in inner.items() if k in 'MS') else 0)
    for l in f.lines:
        if l['kind'] == 'ghost':
            continue
        es = list(l['expr']) if l['kind'] == 'given' else [l['expr']]
        after = max([ready[v] for e in es for v in variables(e) if v != l['var']] or [low])
        c = {}
        if l['kind'] == 'line' and count(l['expr'], const, c):
            const.add(l['var'])
        k = c.get('M', 0) + c.get('S', 0) + sum(v * int(x[1:] or 2) for x, v in c.items() if x[0] == 'D')
        if k and l['round'] is None:
            raise FormatError('%s has a product and no round' % l['var'])
        if k:
            chain = any(x[0] == '*' and sum(1 for y in x[1] if variables(y) and not set(variables(y)) <= const) > 2 for x in walk(l['expr']))
            if depth(l['expr']) > 1 or chain:
                raise FormatError('%s has products that depend on each other in one round' % l['var'])
            if l['round'] <= after:
                raise FormatError('%s is in round %d but needs a result of round %d' % (l['var'], l['round'], after))
            slot = (l['round'] - 1) % f.rounds_text + 1 if f.periodic else l['round']
            fill[slot] = fill.get(slot, 0) + k
        ready[l['var']] = l['round'] if k else after
    if f.lanes and max(fill.values()) > f.lanes:
        raise FormatError('a round has more than %d products: %s' % (f.lanes, fill))
    if f.rounds_text and max(fill) != f.rounds_text:
        raise FormatError('%d rounds, not %d' % (max(fill), f.rounds_text))
    return fill, ready


def walk(e):
    yield e
    for c in children(e):
        yield from walk(c)


def catalogue(args):
    """Paths named by the arguments: files, families, ids; nothing means everything."""
    if not args:
        return files('*/*.formula')
    out = []
    for a in args:
        out += [a] if os.path.isfile(a) else files(a + '/*.formula') or [find_formula(a)]
    return out
