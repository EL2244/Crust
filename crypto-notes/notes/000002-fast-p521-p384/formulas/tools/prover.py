"""Proves equations and non-vanishing from the lines of a program and relations; writes Lean lemmas."""
import copy, math
from formula import *
from algebra import *

KEYWORDS = {'at', 'by', 'do', 'fun', 'if', 'in', 'end', 'let', 'have', 'show', 'then', 'else', 'with', 'from', 'open',
            'def', 'for', 'where', 'match', 'Type', 'Prop', 'Sort', 'prog', 'lines', 'correct', 'shape', 'using', 'mut', 'calc', 'suffices', 'notation', 'local', 'section', 'variable', 'theorem', 'example', 'instance', 'class', 'macro', 'syntax', 'prefix', 'infix', 'import', 'export', 'try', 'catch', 'return', 'unless', 'break', 'nomatch', 'obtain', 'extends', 'deriving', 'universe', 'private', 'partial', 'unsafe', 'exists', 'forall'}


def ln(v):
    v = v.replace('.', '_')
    return v + '_' if v in KEYWORDS else v


def unhalf(e):
    """Divisions as products with half and third."""
    t = e[0]
    if t in 'nv':
        return e
    if t == '/':
        i, j = exps(e[2])
        pw = lambda v, k: [] if not k else [('v', v)] if k == 1 else [('^', ('v', v), k)]
        return ('*', [unhalf(e[1])] + pw('half', i) + pw('third', j))
    if t == '*':
        return ('*', [unhalf(x) for x in e[1]])
    if t == '^':
        return (t, unhalf(e[1]), e[2])
    if t == 'br':
        return unhalf(e[1])
    if t == 'sel':
        m, u, v = (unhalf(x) for x in e[1:])
        return ('+', ('*', [m, u]), ('*', [('-', ('n', 1), m), v]))
    return (t,) + tuple(unhalf(x) for x in e[1:])


def lean(e, prec=0):
    t = e[0]
    par = lambda x, p: '(' + x + ')' if prec > p else x
    if t == 'n':
        return str(e[1])
    if t == 'v':
        return ln(e[1])
    if t in '+-':
        return par('%s %s %s' % (lean(e[1], 0), t, lean(e[2], 1)), 0)
    if t == 'neg':
        return par('-' + lean(e[1], 2), 0)
    if t == '*':
        return par(' * '.join(lean(f, 2) for f in e[1]), 1)
    if t == '^':
        return par('%s ^ %d' % (lean(e[1], 3), e[2]), 2)
    return lean(unhalf(e), prec)


def typed(e):
    return '(%s : 𝔽)' % lean(e) if not variables(e) else lean(e)


def lean_eq(l, r, op='='):
    return '%s %s %s' % (typed(l) if not variables(r) else lean(l), op, lean(r))


def lean_poly(p):
    s = ''
    for m, c in sorted(p.items()):
        fs = ([str(abs(c))] if abs(c) != 1 or not m else []) + [ln(v) + ('^%d' % k if k > 1 else '') for v, k in m]
        s += ('-' if c < 0 else '+' if s else '') + '*'.join(fs)
    return s or '0'


def combination(goal, terms):
    """Tactic lines that prove an equation whose difference is goal from terms (cofactor, name, polynomial) over Q."""
    d = 1
    for c, _, _ in terms:
        for k in c.values():
            d = math.lcm(d, Fraction(k).denominator)
    if not smooth(d):
        return None
    terms = [({m: int(k * d) for m, k in c.items()}, n, p) for c, n, p in terms if c]
    res = padd({}, goal, d)
    for c, _, p in terms:
        res = padd(res, pmul(c, p), -1)
    k2, res, q2 = split_unit(res, 'half', 2)
    k3, res, q3 = split_unit(res, 'third', 3)
    assert not res, 'certificate is wrong'
    s = 2 ** k2 * 3 ** k3
    parts = [(padd({}, c, s), n) for c, n, _ in terms] + [(padd({}, q2, 3 ** k3), 'ε_half'), (q3, 'ε_third')]
    parts = ['poly(%s) • %s' % (lean_poly(c), n) for c, n in parts if c]
    out = []
    if d * s != 1:
        out.append('refine mul_left_cancel₀ (pow23_ne h₂ h₃ %d %d) ?_' % exps(d * s))
    out.append('klin ' + ', '.join(parts) if parts else 'kring')
    return out


def product_ne(terms):
    r = terms[0] if terms else 'one_ne_zero'
    for t in terms[1:]:
        r = '(mul_ne_zero %s %s)' % (r, t)
    return r

# a unit is a monomial {letter or '2' or '3': exponent}


def mono_mul(*ms):
    r = {}
    for m in ms:
        for u, k in m.items():
            r[u] = r.get(u, 0) + k
    return {u: k for u, k in r.items() if k}


def mono_div(m, n):
    return mono_mul(m, {u: -k for u, k in n.items()})


def mono_poly(m):
    return {tuple(sorted((u, k) for u, k in m.items() if u not in '23')): 2 ** m.get('2', 0) * 3 ** m.get('3', 0)}


def scaled(m, e):
    c = 2 ** m.get('2', 0) * 3 ** m.get('3', 0)
    fs = ([('n', c)] if c > 1 else []) + [('^', ('v', u), k) if k > 1 else ('v', u) for u, k in sorted(m.items()) if u not in '23']
    fs += [e] if e != ('n', 1) or not fs else []
    return fs[0] if len(fs) == 1 else ('*', fs)


def shift(x, m):
    return tuple(sorted(mono_mul(dict(x), m).items()))


def ratio(p, q):
    """(c, m) with p = c m q, m a monomial with exponents of either sign."""
    if not p or len(p) != len(q):
        return None
    lo = lambda f: {u: min(dict(x).get(u, 0) for x in f) for u in pvars(f)}
    m = mono_div(lo(p), lo(q))
    x = next(iter(q))
    c = Fraction(p.get(shift(x, m), 0)) / q[x]
    return (c, m) if c and all(p.get(shift(y, m)) == c * k for y, k in q.items()) else None


def effort(e, env, work):
    """The expansion of e and an estimate of the work of making it from the tree of substitutions."""
    t = e[0]
    if t in 'nv':
        return poly(e, env), work.get(e[1], 1)
    xs = [effort(x, env, work) for x in children(e)]
    w = sum(x[1] for x in xs)
    if t in '+-':
        return padd(xs[0][0], xs[1][0], 1 if t == '+' else -1), w + len(xs[0][0]) + len(xs[1][0])
    if t == 'neg':
        return padd({}, xs[0][0], -1), w + len(xs[0][0])
    r = {(): 1}
    for p in ([xs[0][0]] * e[2] if t == '^' else [x[0] for x in xs]):
        if len(r) * len(p) > 60 * LIMIT:
            raise TooBig
        w += len(r) * len(p)
        r = pmul(r, p)
    return r, w


def small(G, rels):
    return len(G) <= 60 and len(rels) <= 2


class Fail(Exception):
    pass


class Algebra:
    """What is known about the field elements at a place of a proof."""
    def __init__(self, aux, prefix):
        self.aux, self.prefix = aux, prefix      # shared list of lemmas
        self.defs, self.soft, self.cutv = {}, set(), set()   # v -> (expr, hypothesis v = expr)
        self.groups = []                         # dict(kind, keys, rels=[(name, l, r, preferred variables)])
        self.nz, self.lazy = [], []              # (expr, term); lazy: (expr, function giving a term)
        self.out, self.counter, self.log = [], [0], None

    def fork_for(self, rels):
        """A copy that also knows the relations ((l, r, _), name); it writes to the same proof."""
        t = copy.copy(self)
        t.defs, t.nz = dict(self.defs), list(self.nz)
        t.groups = self.groups + [dict(kind='given', keys=set(variables(l) + variables(r)), rels=[(n, l, r, [])]) for (l, r, _), n in rels]
        return t

    def fresh(self, p):
        self.counter[0] += 1
        return '%s%d' % (p, self.counter[0])

    def expander(self, level):
        env, used = {'half': {(): Fraction(1, 2)}, 'third': {(): Fraction(1, 3)}}, []

        def ex(e):
            for v in variables(e):
                if v not in env and v in self.defs:
                    if level == 0 and v in self.cutv:
                        continue
                    mark = len(used)
                    p = ex(self.defs[v][0])
                    if level == 0 and v in self.soft and len(p) > 2:
                        del used[mark:]
                        for u in [u for u in env if u not in used and u not in self_atoms and u not in ('half', 'third')]:
                            del env[u]
                        env[v] = {((v, 1),): 1}
                        self_atoms.add(v)
                        continue
                    if len(p) > LIMIT:
                        raise TooBig
                    env[v] = p
                    used.append(v)
            return poly(e, env)
        self_atoms = set()
        return ex, used

    def subsets(self, vs):
        via = [g for g in self.groups if g['kind'] == 'via']
        near = [g for g in via if g['keys'] & vs]
        name = lambda g: g['rels'][0][3][0].split('.')[0]
        own = [g for g in near if name(g) in {v.split('.')[0] for v in vs}]
        slope = [g for g in own if name(g) + '.l' in vs]
        c = [[g] for g in reversed(slope)] + [slope, []] + [[g] for g in reversed(own)] + [own]
        c += [[g] for g in reversed(near)] + [near[-2:], near] + [via[-k:] for k in range(1, len(via) + 1)]
        seen = []
        for curves in (False, True):
            for s in c:
                key = ([id(g) for g in s], curves)
                if key not in seen:
                    seen.append(key)
                    yield s, curves

    def search(self, l, r, ne=None):
        """A term for l = r, or for ne != 0."""
        for level in ((0, 1) if self.soft or self.cutv else (1,)):
            try:
                vs = pvars(self.expander(level)[0](ne or ('-', l, r)))
            except TooBig:
                continue
            # if relations tie the inputs, first solve only for coordinates and slopes of points
            for points in ((True, False) if any(g['kind'] == 'given' for g in self.groups) else (False,)):
                tried = []
                for sub, curves in self.subsets(vs):
                    try:
                        t = self.attempt(l, r, ne, level, sub, curves, tried, points)
                    except TooBig:
                        t = None
                    if t:
                        return t
        return None

    def unit(self, v):
        """A proof of v != 0 for a letter v that is known not to vanish."""
        for e, t in self.nz + self.lazy:
            if e == ('v', v):
                return t
        return None

    def attempt(self, l, r, ne, level, sub, curves, tried, points):
        ex, _ = self.expander(level)
        nx = ex
        G = primitive(nx(ne or ('-', l, r)), ())
        rels = [(q, nx(('-', q[1], q[2]))) for g in reversed(sub) for q in g['rels']]
        rest, again = [g for g in self.groups if g['kind'] == 'given' or (curves and g['kind'] == 'curve')], True
        while again:
            vs = pvars(G).union(*[pvars(p) for _, p in rels])
            new = [g for g in rest if g['keys'] & vs]
            rest = [g for g in rest if g not in new]
            rels += [(q, nx(('-', q[1], q[2]))) for g in new for q in g['rels']]
            again = bool(new)
        key = sorted(q[0] for q, _ in rels)
        if key in tried:
            return None
        tried.append(key)
        # solve relations for letters whose coefficient is 2^i 3^j times letters that do not vanish
        steps, units = [], set()
        while True:
            rels = [(q, primitive(p, units)) for q, p in rels if p]
            hit, gv = None, pvars(G)
            for plain in (True, False):
                for q, p in (sorted(rels, key=lambda x: not any('.' in v for v in pvars(x[1]) & gv)) if points else rels):
                    for v in q[3] + sorted(pvars(p), key=lambda v: (points and v not in gv, v in 'ab', not v.endswith('.l'), v)):
                        s = v not in units and (not points or '.' in v or v in 'ab' or v in q[3]) and linear_in(p, v)
                        if s and len(s[0]) == 1:
                            (m, c), = s[0].items()
                            if smooth(abs(c)) and (not m if plain else all(self.unit(u) for u, _ in m)):
                                hit = hit or (q, p, v, m, c, s[1])
                if hit or not G:
                    break
            if not hit or (not G and not ne):
                break
            q, p, v, m, c, rr = hit
            num = padd({}, rr, -1 if c > 0 else 1)
            units |= {u for u, _ in m}
            steps.append(dict(q=q, v=v, den=dict(m, **{str(k): e for k, e in zip((2, 3), exps(abs(c))) if e}), num=num))
            den = {m: abs(c)}
            G = pfrac(G, v, num, den)
            rels = [(a, pfrac(b, v, num, den)) for a, b in rels if a is not q]
        mult, W, cof = [], G, []
        if points and G and not ne and rels and not small(G, rels):
            return None
        if ne or G:
            ideal = [p for _, p in rels]
            vs, cands, seen = pvars(G).union(*[pvars(p) for p in ideal]), [], []
            for e, t in list(reversed(self.nz)) + self.lazy:
                try:
                    p = nx(e)
                    for s in steps:
                        p = pfrac(p, s['v'], s['num'], mono_poly(s['den']))
                except TooBig:
                    continue
                if p in seen or len(p) > 300 or (p and not rels and not ne) or (p and not (pvars(p) & vs and (ne or len(pvars(p) - vs) <= 1))):
                    continue
                seen.append(p)
                cands.append((e, t, p))
            cands = sorted(cands, key=lambda c: len(pvars(c[2]) - vs) > 1)[:16]
            zero = [c for c in cands if not c[2]]
            if zero:
                cands, e = zero[:1], [1]
            elif ne:
                fs, e = G and factors(G), [0] * len(cands)
                if not fs or not smooth(abs(Fraction(fs[1]).numerator)):
                    return None
                for f, k in fs[0]:
                    same = [i for i, c in enumerate(cands) if primitive(c[2], ()) in (primitive(f, ()), padd({}, primitive(f, ()), -1))]
                    x = [int(i == same[0]) for i in range(len(cands))] if same else multiplier(ideal + [f], {(): 1}, [c[2] for c in cands], 20)
                    if x is None:
                        return None
                    e = [a + k * b for a, b in zip(e, x)]
            else:
                e = multiplier(ideal, G, [c[2] for c in cands]) if rels else None
                if e is None:
                    return None
            mult = [(c, k) for c, k in zip(cands, e) if k]
            W = {(): 1} if ne else G
            for c, k in mult:
                W = pmul(W, ppow(c[2], k))
            if ne:
                rels = rels + [(('ε0', ne, ('n', 0), []), G)]
            cof = lift([p for _, p in rels], W) if W else []
            if cof is None:
                return None
        mexpr = ('*', [c[0] if k == 1 else ('^', c[0], k) for c, k in mult]) if len(mult) > 1 else None
        mexpr = mexpr or ((mult[0][0][0] if mult[0][1] == 1 else ('^', mult[0][0][0], mult[0][1])) if mult else ('n', 1))
        mterm = product_ne([c[1] if k == 1 else '(pow_ne_zero %d %s)' % (k, c[1]) for c, k in mult])
        use = [(q, p, c) for (q, p), c in zip(rels, cof) if c]
        call = self.lemma(level, steps, *((mexpr, ('n', 0), None) if ne else (l, r, (mexpr, mterm) if mult else None)), W, use)
        return call and ('(fun ε0 => %s %s)' % (mterm, call) if ne else call)

    def lemma(self, level, steps, l, r, mult, W, use):
        """Writes the lemma for l = r; W = sum of cofactor * polynomial over use, up to units. Returns its call."""
        ex, used = self.expander(level)
        gl, gr = (('*', [mult[0], l]), ('*', [mult[0], r])) if mult else (l, r)
        defs, order, byv = {}, [], {s['v']: (i, s) for i, s in enumerate(steps)}

        def visit(e):
            ex(e)
            for v in variables(e):
                if v in defs:
                    continue
                if v in ('half', 'third'):
                    n = 2 if v == 'half' else 3
                    defs[v] = (('n', 1), {str(n): 1}, 'ε_' + v, '1 = %d * %s' % (n, v), 'ε_%s.symm' % v)
                elif v in used:
                    defs[v] = None
                    visit(self.defs[v][0])
                    defs[v] = (self.defs[v][0], {}, 'ε_' + ln(v), lean_eq(self.defs[v][0], ('v', v)), self.defs[v][1] + '.symm')
                elif v in byv:
                    i, s = byv[v]
                    defs[v] = None
                    lhs, q = scaled(s['den'], ('v', v)), s['q']
                    if q[1] == ('v', v) and not s['den'] and not depends(q[2], v):
                        e2, term = q[2], q[0] + '.symm'
                    else:
                        e2 = poly_expr(s['num'])
                        p = padd(s['num'], pmul(mono_poly(s['den']), {((v, 1),): 1}), -1)
                        term = self.lemma(level, steps[:i], e2, lhs, None, p, [(q, p, {(): 1})])
                        if not term:
                            raise TooBig
                    visit(e2)
                    defs[v] = (e2, s['den'], 'σ_' + ln(v), lean_eq(e2, lhs), term)
                else:
                    continue
                order.append(v)

        def depends(e, v):
            ws = pvars(ex(e))
            return v in ws or any(u in byv and u != v and (byv[u][0] < byv[v][0]) for u in ws)
        for e in [gl, gr] + [x for q, _, _ in use for x in q[1:3]]:
            visit(e)
        scale, form, pr = {}, {}, []
        touched = lambda *es: any(v.startswith('ς_') for e in es for v in variables(e))

        def T(e):
            """(e', s): e' = s e is free of denominators."""
            t = e[0]
            if t == 'n':
                return e, {}
            if t == 'v':
                return (('v', "ς_" + e[1]), scale[e[1]]) if e[1] in pr else (e, {})
            if t == 'neg':
                x, s = T(e[1])
                return ('neg', x), s
            if t == '^':
                x, s = T(e[1])
                return ('^', x, e[2]), {u: k * e[2] for u, k in s.items()}
            if t == '*':
                xs = [T(x) for x in e[1]]
                s = mono_mul(*[x[1] for x in xs])
                out = []
                for x, _ in xs:     # cancel numbers and letters against the denominator
                    if x[0] == 'n' and x[1] > 0:
                        n = x[1]
                        for u in ('2', '3'):
                            while s.get(u) and n % int(u) == 0:
                                n, s[u] = n // int(u), s[u] - 1
                        x = ('n', n)
                    b, k = (x[1], x[2]) if x[0] == '^' else (x, 1)
                    if b[0] == 'v' and s.get(b[1]):
                        d = min(k, s[b[1]])
                        s[b[1]] -= d
                        x = ('^', b, k - d) if k - d > 1 else b if k - d else ('n', 1)
                    out.append(x)
                out = [x for x in out if x != ('n', 1)] or [('n', 1)]
                return (('*', out) if len(out) > 1 else out[0]), {u: k for u, k in s.items() if k}
            a, b, s = T2(e[1], e[2])
            return (t, a, b), s

        def T2(a, b):
            (a, s), (b, t) = T(a), T(b)
            m = {u: max(s.get(u, 0), t.get(u, 0)) for u in set(s) | set(t)}
            return scaled(mono_div(m, s), a), scaled(mono_div(m, t), b), m
        for v in order:
            x, s = T(defs[v][0])
            scale[v], form[v] = mono_mul(s, defs[v][1]), (x, s)
            if scale[v] or touched(x):
                pr.append(v)
        hl, hr, sg = T2(gl, gr)
        rs = [T2(q[1], q[2]) for q, _, _ in use]
        last, extra = 'kring', {}
        # substitute line by line; a value that is used often and has a short expansion is expanded once
        nm = lambda v: 'ς_' + v if v in pr else v
        paths, env, work, unfold = {}, {}, {}, []
        for e in [hl, hr] + [x for a, b, _ in rs for x in (a, b)]:
            for x in walk(e):
                if x[0] == 'v':
                    paths[x[1]] = paths.get(x[1], 0) + 1
        for v in reversed(order):
            for x in walk(form[v][0]):
                if x[0] == 'v':
                    paths[x[1]] = paths.get(x[1], 0) + paths.get(nm(v), 0)
        for v in order:
            h, w = 'η_' + ln(v) if v in pr else defs[v][2], nm(v)
            env[w], work[w] = effort(form[v][0], env, work)
            n = len(env[w])
            if n <= 80 and work[w] * paths.get(w, 0) > work[w] + 3 * n * paths.get(w, 0) + 30:
                unfold.append(['replace %s : poly(%s = %s) := by klin 1 • %s' % (h, lean_poly(env[w]), ln(w), h)])
                work[w] = 2 * n
            if not unfold:
                unfold.append([])
            if len(unfold[-1]) < 1 or not unfold[-1][-1].startswith('subst'):
                unfold[-1].append('subst')
            unfold[-1][-1] += ' ' + h
        unfold = [x for u in unfold for x in u]
        if use:
            ratios = [ratio(poly(('-', a, b), env), p) for (a, b, _), (_, p, _) in zip(rs, use)]
            g = ratio(poly(('-', hl, hr), env), W)
            if not g or not all(ratios):
                return None
            terms = []      # goal' = g W = sum g c / ratio rel'
            for (kc, km), (_, _, c) in zip(ratios, use):
                terms.append((padd({}, c, g[0] / kc), {u: g[1].get(u, 0) - km.get(u, 0) for u in set(km) | set(g[1])}))
            d = math.lcm(*[Fraction(k).denominator for c, _ in terms for k in c.values()])
            if not smooth(d):
                return None
            for c, m in terms:
                for u, k in m.items():
                    low = min(dict(x).get(u, 0) for x in c) + k
                    extra[u] = max(extra.get(u, 0), -low)
            extra = {u: k for u, k in extra.items() if k > 0}
            if not all(self.unit(u) for u in extra):
                return None
            cs = [{shift(x, mono_mul(m, extra)): int(k * d) for x, k in c.items()} for c, m in terms]
            extra = mono_mul(extra, {str(u): k for u, k in zip((2, 3), exps(d)) if k})
            last = 'klin ' + ', '.join('poly(%s) • %s' % (lean_poly(c), ("ϑ%d" % i if touched(*s[:2]) else q[0])) for i, (c, s, (q, _, _)) in enumerate(zip(cs, rs, use)))
        hyps = [defs[v][2:] for v in order] + [(q[0], lean_eq(q[1], q[2]), q[0]) for q, _, _ in use]
        body = []
        if mult:
            hyps.append(('ν', lean_eq(mult[0], ('n', 0), '≠'), mult[1]))
            body.append('refine mul_left_cancel₀ ν ?_')
        total = mono_mul(sg, extra)
        if total:
            us = sorted(u for u in total if u not in '23')
            hyps += [('υ_' + ln(u), '%s ≠ 0' % ln(u), self.unit(u)) for u in us]
            body.append('refine mul_left_cancel₀ %s ?_' % product_ne(
                ['(pow23_ne h₂ h₃ %d %d)' % (total.get('2', 0), total.get('3', 0))] + ['(pow_ne_zero %d υ_%s)' % (total[u], ln(u)) for u in us]))
        if pr:
            sr = [(i, x) for i, x in enumerate(rs) if touched(*x[:2])]
            pre = ['poly(%s = %s)' % (lean(form[v][0]), ln('ς_' + v)) for v in pr] + ['poly(%s)' % lean_eq(a, b) for _, (a, b, _) in sr]
            body.append('have key : ∀ %s : 𝔽, %s → poly(%s) := by' % (' '.join(ln('ς_' + v) for v in pr), ' → '.join(pre), lean_eq(scaled(extra, hl), scaled(extra, hr))))
            body.append('  intro %s' % ' '.join([ln('ς_' + v) for v in pr] + ['η_' + ln(v) for v in pr] + ['ϑ%d' % i for i, _ in sr]))
            body += ['  ' + x for x in unfold + [last]]
            args = ['poly(%s)' % lean(scaled(scale[v], ('v', v))) for v in pr]
            args += ['(by klin poly(%s) • %s)' % (lean(scaled(form[v][1], ('n', 1))), defs[v][2]) for v in pr]
            args += ['(by klin poly(%s) • %s)' % (lean(scaled(x[2], ('n', 1))), use[i][0][0]) for i, x in sr]
            body.append('klin 1 • (key %s)' % ' '.join(args))
        else:
            body += unfold + [last]
        names = []
        for e in [gl, gr] + [x for v in order for x in (defs[v][0], ('v', v), scaled(defs[v][1], ('n', 1)))] + [x for q, _, _ in use for x in q[1:3]]:
            variables(e, names)
        vtext, h23 = ' '.join(ln(v) for v in names), bool(total)
        sig = ('(%s : 𝔽)' % vtext if names else '') + (' (h₂ : (2 : 𝔽) ≠ 0) (h₃ : (3 : 𝔽) ≠ 0)' if h23 else '')
        text = ' %s\n%s :\n    poly(%s) := by\n%s\n' % (sig, '\n'.join('    (%s : poly(%s))' % h[:2] for h in hyps), lean_eq(l, r), '\n'.join('  ' + x for x in body))
        if text not in self.aux:
            self.aux.append(text)
        return '(%s%d %s%s %s)' % (self.prefix, self.aux.index(text) + 1, vtext, ' h₂ h₃' if h23 else '', ' '.join(h[2] for h in hyps))

    def eq(self, l, r):
        if l == r:
            return 'rfl'
        return self.search(l, r)

    def ne(self, e, deep=True):
        t = e[0]
        for x, term in self.nz:
            if x == e:
                return term
        for x, term in self.lazy:
            if x == e:
                return term
            if t == '-' and x == ('-', e[2], e[1]):
                return '(sub_ne_zero.2 (sub_ne_zero.1 %s).symm)' % term
        if t == 'n':
            return '(num_ne h₂ h₃ %d %d (by norm_num))' % exps(e[1]) if smooth(e[1]) else None
        if e in (('v', 'half'), ('v', 'third')):
            return '(right_ne_zero_of_mul_eq_one ε_%s)' % e[1]
        if t == '*':
            ts = [self.ne(x) for x in e[1]]
            if all(ts):
                r = ts[0]
                for x in ts[1:]:
                    r = '(mul_ne_zero %s %s)' % (r, x)
                return r
        if t in ('^', 'neg'):
            x = self.ne(e[1])
            if x:
                return '(pow_ne_zero %d %s)' % (e[2], x) if t == '^' else '(neg_ne_zero.2 %s)' % x
        term = None
        if t == 'v' and e[1] in self.defs and self.defs[e[1]][0][0] in ('*', '^', 'neg', 'v', 'n'):
            x = self.ne(self.defs[e[1]][0], False)
            term = x and '(ne_of_eq_of_ne %s %s)' % (self.defs[e[1]][1], x)
        if not term and (deep or t == 'v'):
            term = self.search(None, None, e)
        if term:
            n = self.fresh('ν')
            self.out.append('have %s : poly(%s) := %s' % (n, lean_eq(e, ('n', 0), '≠'), term))
            self.nz.append((e, n))
            return n
        return None

    def learn(self, l, r, name, v=None, keys=None):
        """Takes l = r (hypothesis name) as the definition of v, or as a relation."""
        p = poly(('-', l, r))
        s = v and unit_solve(p, v)
        if s and l == ('v', v) and v not in variables(r):
            self.defs[v] = (r, name)
        elif s:
            u = padd({}, inverse_monomial(s[0].numerator), s[0].denominator)
            sol = padd({}, pmul(u, s[1]), -1)
            e = poly_expr(sol)
            c = combination(padd({((v, 1),): 1}, sol, -1), [(u, name, p)])
            n = self.fresh('ε')
            self.out.append('have %s : poly(%s) := by %s' % (n, lean_eq(('v', v), e), '; '.join(c)))
            self.defs[v] = (e, n)
        else:
            self.groups.append(dict(kind='given', keys=set(keys or variables(l) + variables(r)) - {'a', 'b', 'half', 'third'}, rels=[(name, l, r, [])]))
            return
        self.soft.discard(v)
        self.cutv.discard(v)


def poly_expr(q):
    e = None
    for m, c in sorted(q.items(), key=lambda t: t[1] < 0):
        fs = ([('n', abs(c))] if abs(c) != 1 or not m else []) + [('^', ('v', v), k) if k > 1 else ('v', v) for v, k in m]
        t = fs[0] if len(fs) == 1 else ('*', fs)
        e = (t if c > 0 else ('neg', t)) if e is None else ('+' if c > 0 else '-', e, t)
    return e or ('n', 0)
