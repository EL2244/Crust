"""One branch of a generated proof: the points that are known, the facts in the group, the steps of a script."""
import copy
from prover import *
from gen_lean import lvec, llit

V = lambda s: ('v', s)
neg = lambda e: e[1] if e[0] == 'neg' else ('neg', e)


class Closed(Exception):
    pass


class Branch:
    def __init__(self, gen, hv, points):
        self.g, self.f, self.hv, self.points = gen, gen.f, hv, points
        self.alg = Algebra(gen.aux, 'aux')
        self.out = self.alg.out
        self.zeros, self.nonzeros, self.clauses = [], [], []    # (vector, proof of "left = right" or its negation)
        self.known = []          # dict(name, vec, term, x, y, hyp)
        self.names = dict(self.f.names)
        self.done, self.skipped, self.pending, self.lenient = set(), set(), [], False

    def fork(self):
        b = copy.copy(self)
        a = b.alg = copy.copy(self.alg)
        a.defs, a.soft, a.cutv, a.groups, a.nz, a.lazy, a.out = dict(a.defs), set(a.soft), set(a.cutv), list(a.groups), list(a.nz), list(a.lazy), []
        b.out = a.out
        for k in ('zeros', 'nonzeros', 'clauses', 'known', 'pending'):
            setattr(b, k, list(getattr(self, k)))
        b.names, b.done, b.skipped = dict(self.names), set(self.done), set(self.skipped)
        return b

    def join(self, b):
        self.out += [('· ' if i == 0 else '  ') + x for i, x in enumerate(b.out)]

    # ---- the group
    def combo(self, cs, extra=()):
        ts = ['(%d : ℤ) • %s' % (c, h) for c, h in list(extra) + [(c, z[1]) for c, z in zip(cs, self.zeros)] if c]
        return '(by linear_combination (norm := abel1) %s)' % ' + '.join(ts) if ts else '(by abel1)'

    def is_zero(self, v):
        """A proof of an equation whose difference is v."""
        c = int_solve([z[0] for z in self.zeros], v)
        return None if c is None else self.combo(c)

    def is_nonzero(self, v):
        for w, h in self.nonzeros:
            c = int_solve([v] + [z[0] for z in self.zeros], w)
            if c is not None:
                return '(fun ζ => %s %s)' % (h, self.combo(c[1:], [(c[0], 'ζ')]))
        return None

    def holds(self, lit):
        v = vadd(lit[1], lit[2], -1)
        return self.is_zero(v) if lit[0] == '=' else self.is_nonzero(v)

    def assume(self, lit, h):
        (self.zeros if lit[0] == '=' else self.nonzeros).append((vadd(lit[1], lit[2], -1), h))

    def closure(self):
        again = True
        while again:
            again = False
            for cl, h in list(self.clauses):
                if len(cl) == 1:
                    op, l, r = cl[0]
                    if op == '!=':
                        n = self.alg.fresh('ζ')
                        self.out.append('have %s : %s := not_not.1 %s' % (n, llit(cl[0], True), h))
                        h = n
                    self.assume(('!=' if op == '=' else '=', l, r), h)
                    self.clauses = [c for c in self.clauses if c[0] is not cl]
                    again = True
                    continue
                ps = [self.holds(c) for c in cl]
                if ps.count(None) <= 1:
                    i = ps.index(None) if None in ps else 0
                    n = self.alg.fresh('ξ')
                    self.out.append('have %s : ¬ (%s) := fun ζ₀ => %s ⟨%s⟩' % (n, llit(cl[i]), h, ', '.join('ζ₀' if j == i else p for j, p in enumerate(ps))))
                    self.clauses = [c for c in self.clauses if c[0] is not cl] + [([cl[i]], n)]
                    again = True
        for w, h in self.nonzeros:
            p = self.is_zero(w)
            if p:
                self.out.append('exact absurd %s %s' % (p, h))
                raise Closed
        al = self.alg
        al.lazy = []
        for j, B in enumerate(self.known):
            two = vadd(B['vec'], B['vec'])
            if ('2', j) not in self.done and self.is_zero(two):
                self.done.add(('2', j))
                n, m = al.fresh('σ'), al.fresh('ν')
                self.out.append('have %s : %s = 0 := %s.y_eq_zero h₂ %s' % (n, lean(B['y']), B['hyp'], self.is_zero(two)))
                self.define(B['y'][1], ('n', 0), n)
                t = ('+', ('*', [('n', 3), ('^', B['x'], 2)]), self.g.x(V('a')))
                self.out.append('have %s : %s ≠ 0 := %s.tangent_ne (by rw [%s, mul_zero])' % (m, lean(t), B['hyp'], n))
                al.nz.append((t, m))
            p = self.is_nonzero(two)
            if p:
                al.lazy.insert(0, (B['y'], '(%s.y_ne %s)' % (B['hyp'], p)))
            for i, A in enumerate(self.known[:j]):
                for s in (1, -1):
                    p = self.is_zero(vadd(B['vec'], A['vec'], -s))
                    if p and (i, j) not in self.done:
                        self.done.add((i, j))
                        n, m = al.fresh('σ'), al.fresh('σ')
                        self.out.append('obtain ⟨%s, %s⟩ := %s.same %s%s %s' % (n, m, B['hyp'], A['hyp'], '' if s == 1 else '.neg', p))
                        self.define(B['x'][1], A['x'], n)
                        self.define(B['y'][1], A['y'] if s == 1 else neg(A['y']), m)
                p, q = self.is_nonzero(vadd(A['vec'], B['vec'], -1)), self.is_nonzero(vadd(A['vec'], B['vec']))
                if p and q:
                    al.lazy.insert(0, (('-', A['x'], B['x']), '(%s.x_sub_ne %s %s %s)' % (A['hyp'], B['hyp'], p, q)))

    def define(self, v, e, h):
        al = self.alg
        ex = al.expander(1)[0]
        if v not in al.defs and v not in pvars(ex(e)):
            al.defs[v] = (e, h)
        elif ex(('-', V(v), e)):
            al.groups.append(dict(kind='given', keys=pvars(ex(('-', V(v), e))), rels=[(h, V(v), e, [])]))

    def add_point(self, name, vec, term, hyp):
        x, y, a = V(name + '.x'), V(name + '.y'), self.g.x(V('a'))
        self.known.append(dict(name=name, vec=vec, term=term, x=x, y=y, hyp=hyp))
        self.nonzeros.append((vec, hyp + '.ne_zero'))
        n = 'κ_' + ln(name)
        self.out.append('have %s := %s.eqn' % (n, hyp))
        self.alg.groups.append(dict(kind='curve', keys={x[1], y[1], 'b'}, rels=[
            (n, ('^', y, 2), ('+', ('+', ('^', x, 3), ('*', [a, x])), V('b')), ['b'])]))

    def find(self, vec):
        """A known point that equals vec: (point, sign, proof of vec - sign point = 0)."""
        for B in reversed(self.known):
            for s in (1, -1):
                if not vadd(vec, B['vec'], -s):
                    return B, s, '(by abel1)'
        for B in self.known:
            for s in (1, -1):
                p = self.is_zero(vadd(vec, B['vec'], -s))
                if p:
                    return B, s, p
        return None

    # ---- the start: the lines, the hypotheses, the input points
    def start(self, go):
        g, al = self.g, self.alg
        for h, n in (('half', 2), ('third', 3)):
            if h not in self.hv:
                self.out.append("obtain ⟨%s, ε_%s⟩ := exists_inv' h%s" % (h, h, '₂' if n == 2 else '₃'))
        pat = [ln(v) for v in g.inner] + ['ε_' + ln(l['var']) for l in g.real]
        self.out += ['refine lines ε ?_', 'intro ' + ' '.join(pat)]
        for l in g.hidden:
            self.out.append('obtain ⟨%s, ε_%s⟩ : ∃ τ, τ = %s := ⟨_, rfl⟩' % (ln(l['var']), ln(l['var']), lean(g.x(l['expr']))))
        for l in self.f.lines:
            v = l['var']
            if l['kind'] in ('line', 'ghost'):
                al.defs[v] = (g.x(l['expr']), 'ε_' + ln(v))
            elif l['kind'] in ('sqrt', 'given'):
                a, b = (('^', V(v), 2), l['expr']) if l['kind'] == 'sqrt' else l['expr']
                al.groups.append(dict(kind='given', keys={v}, rels=[('γ_' + ln(v), g.x(a), g.x(b), [v])]))
            else:
                self.pending.append(l)
        if not self.points:
            return go(self)
        al.nz += [(g.x(z), 'ν_%d' % i) for i, z in enumerate(self.f.nonzero)]
        self.taken = set()
        for i, (l, r, v) in enumerate(self.f.where):
            al.learn(g.x(l), g.x(r), 'ω_%d' % i, v)
            self.taken.add(v)
        self.open_points(0, go)

    def guarded(self, go):
        try:
            self.closure()
            go(self)
        except Closed:
            pass

    def open_points(self, k, go):
        if k == len(self.f.points):
            return self.guarded(go)
        p, rep, args = self.f.points[k]
        for c in ([rep.inf, rep.fin] if rep.inf else [rep.fin]):
            b = self.fork() if rep.inf else self
            b.taken = set(self.taken)
            if c is rep.inf:
                self.out.append('rcases π_%s with π_%s | π_%s' % ((ln(p),) * 3))
            b.open_clause(p, rep, args, c)
            b.open_points(k + 1, go)
            if rep.inf:
                self.join(b)

    def instance(self, rep, args, c, x, y):
        m = dict(zip(rep.coords, args), x=x, y=y)
        f = lambda e: self.g.x(subst(e, m))
        return [f(z) for z in c.nonzero], [(f(l), f(r), v) for l, r, v in c.eqs], m, f

    def open_clause(self, p, rep, args, c):
        al, P = self.alg, ln(p)
        nzs, eqs, m, f = self.instance(rep, args, c, V(p + '.x'), V(p + '.y'))
        nn, ne = [al.fresh('ν') for _ in nzs], [al.fresh('ρ') for _ in eqs]
        self.out.append('obtain ⟨%s⟩ := π_%s' % (', '.join((['ζ_' + P] if c is rep.inf else [P + '_x', P + '_y', 'π_' + P]) + nn + ne), P))
        al.nz += list(zip(nzs, nn))
        if c is rep.inf:
            self.zeros.append(({p: 1}, 'ζ_' + P))
        else:
            self.add_point(p, {p: 1}, P, 'π_' + P)

        def learn(l, r, v, n):
            vs = [u for u in variables(m[v]) if u not in self.taken] if v else []
            u = ([u for u in vs if unit_solve(poly(('-', l, r)), u)] or [None])[-1]
            self.taken.add(u)
            al.learn(l, r, n, u)
        rest = [(e, n) for e, n in zip(eqs, ne) if e[2] is None and c.sample]
        if c.sample:
            z, num, den, sub = c.sample
            zv, iv = p + '.' + z, p + '.inv'
            t = al.fork_for(rest)
            d = t.ne(f(den))
            self.out.append('obtain ⟨%s, ι_%s⟩ := exists_inv (c := %s) %s' % (ln(iv), P, lean(f(den)), d))
            t.groups.append(dict(kind='given', keys={iv}, rels=[('ι_' + P, ('*', [V(iv), f(den)]), ('n', 1), [])]))
            w = ('*', [f(num), V(iv)])
            self.out.append('obtain ⟨%s, δ_%s⟩ : ∃ τ, τ = %s := ⟨_, rfl⟩' % (ln(zv), P, lean(w)))
            t.defs[zv] = (w, 'δ_' + P)
            m[z] = V(zv)
            for v, e in sub:
                n, term = al.fresh('ρ'), t.eq(f(V(v)), f(e))
                if not term:
                    raise Fail('cannot prove the parametrisation of %s' % rep.name)
                self.out.append('have %s : %s := %s' % (n, lean_eq(f(V(v)), f(e)), term))
                learn(f(V(v)), f(e), v, n)
        for (l, r, v), n in zip(eqs, ne):
            if not (v is None and c.sample):
                learn(l, r, v, n)

    # ---- steps
    def open_pending(self, force=False):
        al = self.alg
        for l in list(self.pending):
            v, t = l['var'], self.g.x(l['expr'])
            if t[0] == 'v' and t[1] in al.cutv and not force:
                continue
            n, G = al.fresh('γ'), 'γ_' + ln(v)
            z = None if any(x == t for x, _ in al.nz) else al.eq(t, ('n', 0))
            p = None if z else al.ne(t)
            if z or p:
                self.pending.remove(l)
            if z and l['kind'] == 'inv':
                self.out.append('have %s : %s = 0 := inv_of_eq %s %s' % (n, ln(v), G, z))
                al.defs[v] = (('n', 0), n)
            elif p and l['kind'] == 'inv':
                self.out.append('have %s : %s := inv_of_ne %s %s' % (n, lean_eq(('*', [V(v), t]), ('n', 1)), G, p))
                al.groups.append(dict(kind='given', keys={v}, rels=[(n, ('*', [V(v), t]), ('n', 1), [])]))
            elif z or p:
                self.out.append('have %s : %s = %d := %s.trans (ite_eq_%s %s)' % (n, ln(v), bool(z), G, 'left' if z else 'right', z or p))
                al.defs[v] = (('n', int(bool(z))), n)

    def coords(self, e):
        for v in variables(e):
            if '.' in v and v.split('.')[0] in self.skipped:
                return None
        return self.g.x(e)

    def fact(self, op, l, r, v=None, learn=True):
        al = self.alg
        if op == '!=':
            e = l if r == ('n', 0) else ('-', l, r)
            t = al.ne(e)
            if not t:
                raise Fail('cannot prove %s != %s' % (show(l), show(r)))
            if not any(x == e for x, _ in al.nz):
                n = al.fresh('ν')
                self.out.append('have %s : %s := %s' % (n, lean_eq(e, ('n', 0), '≠'), t))
                al.nz.append((e, n))
                t = n
            return t if r == ('n', 0) else '(sub_ne_zero.1 %s)' % t
        t = al.eq(l, r)
        if not t:
            raise Fail('cannot prove %s = %s' % (show(l), show(r)))
        n = al.fresh('φ')
        self.out.append('have %s : poly(%s) := %s' % (n, lean_eq(l, r), t))
        if learn:
            order = [x['var'] for x in self.f.lines]
            p = poly(('-', l, r))
            vs = sorted([u for u in (v if v is not None else variables(l)) if u in order and unit_solve(p, u)], key=order.index)
            keep = dict(al.defs)
            for u in reversed(vs):
                al.learn(l, r, n, u)
                try:
                    al.expander(1)[0](V(u))
                    break
                except RecursionError:
                    al.defs = dict(keep)
                except TooBig:
                    break
            else:
                if v is not None or vs == []:
                    al.soft |= {u for u in variables(l) + variables(r) if u in order}
                    al.learn(l, r, n)
        return n

    def represent(self, vec, rep, args):
        """A term for Rep (vec) args; its equations are learnt."""
        hit, zero = self.find(vec), self.is_zero(vec)
        if zero and not rep.inf:
            raise Fail('%s is O and %s has no point at infinity' % (show_vec(vec), rep.name))
        if not zero and not hit:
            raise Fail('%s is not a known point: a via step is missing' % show_vec(vec))
        if zero:
            c, x, y, head = rep.inf, None, None, [zero]
        else:
            B, s, p = hit
            c, x, y = rep.fin, B['x'], B['y'] if s == 1 else neg(B['y'])
            head = [lean(x), lean(y), '(%s%s.congr %s)' % (B['hyp'], '' if s == 1 else '.neg', p)]
        nzs, eqs, m, f = self.instance(rep, args, c, x, y)
        solved = {v for _, _, v in c.eqs}
        ns = [self.fact('!=', z, ('n', 0)) for z in nzs]
        order = {l['var'] for l in self.f.lines}
        es = []
        for l, r, v in eqs:
            es.append(self.fact('=', l, r, variables(m[v]) if v else None, learn=bool(v)))
        self.alg.soft |= {u for k in rep.coords if k not in solved for u in variables(m[k]) if u in order}
        t = '⟨%s⟩' % ', '.join(head + ns + es)
        return '(Or.%s %s)' % ('inl' if zero else 'inr', t) if rep.inf else t

    def split(self, lit, first, second):
        n = self.alg.fresh('ζ')
        self.out.append('by_cases %s : %s' % (n, llit(('=',) + lit[1:])))
        for op, go in ((('=', first), ('!=', second)) if lit[0] == '=' else (('=', second), ('!=', first))):
            b = self.fork()
            b.assume((op,) + lit[1:], n)
            b.guarded(go)
            self.join(b)

    def run(self, steps, finish):
        for i, (k, text, line, sub) in enumerate(steps):
            rest = steps[i + 1:]
            try:
                if k == 'when':
                    lit = self.f.literal(text, self.names)
                    if self.holds(lit):
                        return self.run(sub, finish)
                    if self.holds(('=' if lit[0] == '!=' else '!=',) + lit[1:]):
                        continue
                    return self.split(lit, lambda b: b.run(sub, finish), lambda b: b.run(rest, finish))
                if k == 'cases':
                    self.out.append('rcases χ with ' + ' | '.join('⟨%s⟩' % ', '.join('χ_%d' % j for j in range(len(a))) if len(a) > 1 else 'χ_0' for a in self.alts))
                    for a in self.alts:
                        b = self.fork()
                        for j, lit in enumerate(a):
                            b.assume(lit, 'χ_%d' % j)
                        b.guarded(lambda b: b.run(rest, finish))
                        self.join(b)
                    return
                if k == 'lean':
                    self.out += text.split('\n')
                    return
                if k == 'via':
                    name, _, s = [x.strip() for x in text.partition('=')]
                    m = re.match(r'(-?)\s*(\(.*?\)|\w+)\s*([+-])\s*(\(.*\)|\w+)$', s)
                    if not m:
                        raise Fail('via S = A + B')
                    va, vb = self.f.vec(m.group(1) + m.group(2), self.names), self.f.vec(m.group(3).strip('+') + m.group(4), self.names)
                    vec = vadd(va, vb)
                    self.names[name] = vec
                    A, B = self.find(va), self.find(vb)
                    if not A or not B or self.is_zero(vec):
                        self.skipped.add(name)
                        continue
                    p = self.is_nonzero(vec)
                    if not p:
                        return self.split(('=', vec, {}), lambda b: b.run(steps[i:], finish), lambda b: b.run(steps[i:], finish))
                    self.via(name, vec, A, B)
                elif k == 'mark':
                    v, _, r = text.partition(':')
                    vec = self.f.vec(v, self.names)
                    if any(w in self.skipped for w in variables(parse_expr(v))) and not self.find(vec):
                        continue
                    self.open_pending()
                    rep, args = self.f.point_rep(r)
                    self.represent(vec, rep, args)
                elif k == 'fact':
                    for s in split_top(text):
                        l, r, v = parse_eq_for(s, None) if ' for ' in s else parse_rel(s)[1:] + (None,)
                        if self.coords(l) and self.coords(r):
                            self.open_pending()
                            self.fact('!=' if '!=' in s else '=', self.coords(l), self.coords(r), [v] if v else None)
                elif k == 'absurd':
                    e = self.coords(parse_expr(text))
                    if e:
                        p = self.fact('!=', e, ('n', 0))
                        self.out.append('exact absurd %s %s' % (self.fact('=', e, ('n', 0), learn=False), p))
                        return
                elif k == 'open':
                    self.alg.cutv -= set(text.split())
                    self.alg.soft -= set(text.split())
                elif k == 'forget':
                    self.alg.groups = [g for g in self.alg.groups if g['kind'] != 'given' or not g['keys'] & set(text.split())]
                elif k == 'drop':
                    for v in text.split():
                        self.alg.defs.pop(v, None)
                elif k == 'cut':
                    self.alg.cutv |= set(text.split())
                else:
                    raise Fail('unknown step ' + k)
            except Fail as e:
                if self.lenient and k in ('mark', 'fact'):
                    continue
                raise Fail(str(e) if str(e).startswith('line') else 'line %d: %s (branch: %s)' % (
                    line, e, ', '.join(show_vec(z[0]) + ' = O' for z in self.zeros) or 'general'))
        finish(self)

    def via(self, name, vec, A, B):
        def side(h):
            P, s, _ = h
            return (P['term'], P['x'], P['y'], P['hyp'], P['vec']) if s == 1 else (
                '(-%s)' % P['term'], P['x'], neg(P['y']), P['hyp'] + '.neg', vadd({}, P['vec'], -1))
        (ta, x1, y1, ha, va), (tb, x2, y2, hb, vb) = side(A), side(B)
        vec = vadd(va, vb)
        S, l, x3, y3 = ln(name), V(name + '.l'), V(name + '.x'), V(name + '.y')
        self.out.append('obtain ⟨%s_l, %s_x, %s_y, α_%s, β_%s, δx_%s, δy_%s, π_%s⟩ := %s.exists_line %s %s' % (
            (S,) * 8 + (ha, hb, self.is_nonzero(vec))))
        sq = lambda e: ('^', e, 2)
        bare = lambda e: e[1][1] if e[0] == 'neg' else e[1]
        rels = [('δy_' + S, y3, ('-', ('*', [l, ('-', x1, x3)]), y1), [y3[1]]),
                ('δx_' + S, x3, ('-', ('-', sq(l), x1), x2), [x3[1]]),
                ('α_' + S, ('-', y2, y1), ('*', [l, ('-', x2, x1)]), [bare(y2), bare(y1)]),
                ('β_' + S, ('*', [l, ('+', y1, y2)]), ('+', ('+', ('+', sq(x1), ('*', [x1, x2])), sq(x2)), self.g.x(V('a'))), ['a'])]
        self.alg.groups.append(dict(kind='via', keys={l[1], x3[1], y3[1], x1[1], x2[1], bare(y1), bare(y2)}, rels=rels))
        self.add_point(name, vec, '(%s + %s)' % (ta, tb), 'π_' + S)
        self.closure()

    def conclude(self, results, claims, hidden):
        try:
            self.open_pending(True)
            ts = [self.represent(v, r, args) for v, _, r, args in results]
            ts += [self.fact(op, self.g.x(l), self.g.x(r), learn=False) for op, l, r in claims]
        except Fail as e:
            raise Fail('%s (branch: %s)' % (e, ', '.join(show_vec(z[0]) + ' = O' for z in self.zeros) or 'general'))
        ts = [ln(v) for v in hidden] + ts
        self.out.append('exact ⟨%s⟩' % ', '.join(ts) if len(ts) > 1 else 'exact ' + ts[0])
