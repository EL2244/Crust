"""What comes out of a chain of steps in a named exceptional case (used by gen_lanes.py).

The chain is followed with the same values and the same identities as in the main theorem. Each point is held as
finite (Over), as finite or the point at infinity in its proper form (OverO), as (0, 0, 0) (Lost), or as one of the last two (Flat), and the
rule of each step is chosen from NistP/Formulas/OverAny.lean by what the case says of its operands."""
from gen_lanes import *

kind = lambda m: getattr(m, 'ns', 'Over')


def solve(goal, facts):
    """Cofactors c with goal = sum of c f, each a combination of quotients of monomials that occur."""
    cols, todo = [], set(goal)
    for _ in range(3):
        for m in sorted(todo):
            for i, f in enumerate(facts):
                for u in f:
                    d = dict(m)
                    if all(d.get(v, 0) >= k for v, k in u):
                        q = tuple(sorted((v, k - dict(u).get(v, 0)) for v, k in m if k > dict(u).get(v, 0)))
                        if (i, q) not in cols:
                            cols.append((i, q))
                            todo |= set(pmul({q: 1}, f))
    rows = [(dict(pmul({q: Fraction(1)}, facts[i])), {j: Fraction(1)}) for j, (i, q) in enumerate(cols)]
    basis = []
    def reduce(p, c):
        for m, p1, c1 in basis:
            if p.get(m):
                k = Fraction(p[m]) / p1[m]
                p, c = padd(p, p1, -k), padd(c, c1, -k)
        return p, c
    for p, c in rows:
        p, c = reduce(p, c)
        if p:
            basis.append((max(p), p, c))
    p, c = reduce(dict(goal), {})
    if p:
        return None
    out = [{} for _ in facts]
    for j, k in c.items():
        out[cols[j][0]][cols[j][1]] = -k
    return out


class Cases(Lanes):
    # ---- what the case says in the group
    def comb(s, w, c):
        """Terms of a combination w = m c + k z over the equations z of the case."""
        for z, h in s.eqs + [({}, None)]:
            for k in ([0] if h is None else sorted(range(-64, 65), key=abs)):
                r = vadd(w, z, -k)
                m = 0 if not r else multiple(r, c) if c else None
                if m is not None:
                    return ' + '.join((['(%d : ℤ) • ζ' % m] if c else []) + (['(%d : ℤ) • %s' % (k, h)] if k else []))

    def is_zero(s, c):
        t = s.comb(c, None)
        return t and '(by linear_combination (norm := abel1) %s)' % t

    def from_unless(s, c, t=None):
        for w, h in s.nes + [(m.vec, m.hyp + '.ne_zero') for m in s.marks.values() if kind(m) == 'Over']:
            t = s.comb(w, c)
            if t:
                return 'fun ζ => %s (by linear_combination (norm := abel1) %s)' % (h, t)
        raise Fail('%s may be O' % show_vec(c))

    def distinct(s, c):
        try:
            return s.from_unless(c)
        except Fail:
            return None

    # ---- marks of these kinds
    def retag(s, n0, m, r, extra=None):
        r.ns = kind(m)
        for i in range(n0, len(s.out)):
            if s.out[i].startswith('have %s : Over ' % r.hyp):
                l = s.out[i].replace(': Over ', ': %s ' % r.ns, 1).replace(':= Over.', ':= %s.' % r.ns, 1)
                s.out[i] = l.replace(*extra, 1) if extra else l
        return r

    def signed(s, m, sg):
        r = super().signed(m, sg)
        r.ns = kind(m)
        return r

    def lifted(s, m, f, X=None, Nn=None, vec=None):
        t = s.expr(s.times(s.mono(f), s.mono(m.f), -1))
        extra = None
        if kind(m) == 'OverO' and not (X is None and f == m.f):
            try:
                u = '(%s) %s ' % (s.typed(m), lean(t, 3))
                extra = (u, u + (s.nonzero(t) if variables(t) else s.number(poly(t)[()])) + ' ')
            except Fail:      # the factor may be 0: only the cusp's equation is kept
                n = s.fresh('o')
                s.out.append('have %s : Flat %s %s %s %s := %s' % (n, s.term(m.vec), lean(m.f, 3), lean(m.X, 3), lean(m.N, 3), s.flat(m)))
                m = Mark(m.vec, m.f, m.X, m.N, n, None)
                m.ns = 'Flat'
        n0 = len(s.out)
        return s.retag(n0, m, super().lifted(m, f, X, Nn), extra)

    def unlifted(s, r, c, f, X, Nn):
        n0 = len(s.out)
        return s.retag(n0, r, super().unlifted(r, c, f, X, Nn))

    def from_tangent(s, i, v):
        super().from_tangent(i, v)
        ns = kind(s.marks[s.steps[i][1][0][0]])
        s.out[-1] = s.out[-1].replace('Over.den_from_tangent', ns + '.den_from_tangent')

    def need(s, a):
        if a not in s.nz:
            raise Fail('%s may be 0' % a)
        return s.nz[a]

    def flat(s, m):
        if kind(m) == 'Flat':
            return s.typed(m)
        if kind(m) == 'Lost':
            return '(%s).flat' % s.typed(m)
        z = s.is_zero(m.vec)
        if not z:
            raise Fail('%s may be finite or not' % show_vec(m.vec))
        return '(%s).flat %s' % (s.typed(m), z)

    def lost(s, m, flat):
        if kind(m) not in ('Over', 'Lost'):
            raise Fail('both operands may be O')
        return s.typed(m) if kind(m) == 'Lost' else '(%s).lost (%s).1' % (s.typed(m), flat)

    def open_den(s, i):
        d = s.prepare(i)
        if all(kind(o) == 'Over' for o in d['ops']):
            try:
                [s.from_unless(c) for c in d['conds']]
                d['plain'] = True
                return super().open_den(i)
            except Fail:
                pass

    def rule(s, d, both, g, f):
        if d.get('plain'):
            return super().rule(d, both, g, f)
        A, B, num = d['ops'][0], d['ops'][-1], s.number(Fraction(g))
        if B is A:
            if kind(A) == 'Lost':
                return 'Lost.tangent', [s.typed(A)], 'trivial', 'Lost'
            return 'OverO.tangent', [s.typed(A) if kind(A) == 'OverO' else '(%s).toO %s' % (s.typed(A), s.nonzero(A.f))], num, 'OverO'
        if kind(A) != 'Over' and kind(B) in ('Over', 'Lost'):
            return 'Flat.twice' if both else 'Flat.chord_left', [s.flat(A), s.lost(B, s.flat(A))], 'trivial', 'Lost'
        if kind(B) != 'Over':
            if both:
                raise Fail('the entry is O')
            return 'Flat.chord_right', [s.lost(A, s.flat(B)), s.flat(B)], 'trivial', 'Lost'
        ops, (same, opposite) = [s.typed(A), s.typed(B)], d['conds']
        if s.is_zero(same):
            return 'Over.twice_same' if both else 'Over.chord_same', ops, s.is_zero(same), 'Lost'
        if s.is_zero(opposite) and not both and not s.distinct(same):
            return 'Over.chord_flat', ops, s.is_zero(opposite), 'Flat'
        if s.is_zero(opposite):
            side = '⟨%s, %s, %s, %s⟩' % (s.nonzero(A.f), num, s.is_zero(opposite), s.from_unless(same))
            return 'Over.twice_infinity' if both else 'Over.chord_opposite', ops, side, 'OverO'
        raise Fail('the case does not decide this step')

    # ---- the end
    def last(s):
        """The result of the chain in the coordinates of the program's results."""
        vec, _, rep, args = s.f.results[0]
        if rep.name in ('begun', 'aheadSq'):
            return s.candidates(vec)[0]
        f, X, Nn, _ = s.convert(rep, args)
        for A in s.candidates(vec):
            try:
                t, c = s.split(s.times(s.mono(f), s.mono(A.f), -1))
            except Fail:
                continue
            if s.val(mul(X, N(c**2))) == s.val(mul(A.X, pw(t, 2))) and s.val(mul(Nn, N(c**3))) == s.val(mul(A.N, pw(t, 3))):
                if c == 1:
                    return A if (f, X, Nn) == (A.f, A.X, A.N) else s.lifted(A, f, X, Nn)
                return s.unlifted(A if t == N(1) else s.lifted(A, mul(A.f, t)), c, f, X, Nn)
        raise Fail('no step gives the result')

    def combine(s, goal, facts):
        cof = solve(goal, [p for p, _ in facts])
        if cof is None:
            return None
        den = max([Fraction(c).denominator for q in cof for c in q.values()] + [1])
        terms = ['(%s) * %s' % (lean(gen_lean.poly_expr({m: int(c * den) for m, c in q.items()})), h) for q, (_, h) in zip(cof, facts) if q]
        pf = '(by linear_combination %s)' % ' + '.join(terms)
        return pf if den == 1 else '(mul_left_cancel₀ %s %s)' % (s.number(Fraction(den)), pf)

    def case(s, script, conds, results, claims):
        names = ['χ_%d' % i for i in range(len(conds))]
        s.out += ['obtain ⟨%s⟩ := χ' % ', '.join(names) if len(conds) > 1 else 'have χ_0 := χ']
        s.eqs = [(vadd(l, r, -1), h) for (op, l, r), h in zip(conds, names) if op == '=']
        s.nes = [(vadd(l, r, -1), h) for (op, l, r), h in zip(conds, names) if op != '=']
        s.chain(script, [])
        m = s.last()
        if kind(m) == 'Lost':
            s.out.append('obtain ⟨θf, θX, θN⟩ := %s' % s.typed(m))
            facts = [(poly(m.f), 'θf'), (poly(m.X), 'θX'), (poly(m.N), 'θN')]
        elif kind(m) == 'OverO' and s.is_zero(m.vec):
            s.out.append('obtain ⟨θX, θf, θN⟩ := (%s).infinity %s' % (s.typed(m), s.is_zero(m.vec)))
            facts = [(poly(m.f), 'θf'), (poly(minus(pw(m.N, 2), mul(N(4), pw(m.X, 3)))), 'θN')]
        else:
            raise Fail('the result is not known to be O or lost')
        x = s.g.x
        every = list(claims) + [('=', a, N(0)) for _, _, _, args in s.f.results for a in args]
        for v in sorted({v for _, l, r in every for v in variables(x(l)) + variables(x(r))}):      # multiples of the denominator
            q = s.times(s.mono(V(v)), s.mono(m.f), -1)
            if V(v) != m.f and q[0].denominator == 1 and all(k > 0 for k in q[1].values()):
                s.out.append('have θ_%s : %s = 0 := Eq.trans %s (mul_eq_zero_of_left θf _)' % (ln(v), ln(v), s.prove(V(v), mul(m.f, s.expr(q)), 'multiple')))
                facts.append((poly(V(v)), 'θ_' + ln(v)))

        def zeros():
            """The program's values that are coordinates of a lost point are 0 from here on."""
            L, hL = s.tangent(m)
            s.out.append('have θL : %s = 0 := by linear_combination 6 * %s * θX + 2 * %s * %s ^ 3 * θf - %s' % (
                lean(L), lean(m.X, 2), lean(x(V('a')), 2), lean(m.f, 3), hL))
            for e, h in ((m.X, 'θX'), (m.N, 'θN'), (L, 'θL')):
                v = variables(e)[0]
                s.out.append('have θ_%s : %s = 0 := %s' % (ln(v), ln(v), s.combine(poly(V(v)), [(poly(e), h)])))
                s.defs[v] = (N(0), 'θ_' + ln(v))
            s.full.clear()
            s.zeroed = True

        def prove(op, l, r):
            if op != '=':
                return 'fun ζ => θX %s' % s.combine(poly(m.X), [(poly(minus(l, r)), 'ζ')])
            t = s.combine(poly(minus(l, r)), facts)
            if t:
                return t
            if kind(m) != 'Lost':
                raise Fail('no proof of %s = %s' % (show(l), show(r)))
            if not hasattr(s, 'zeroed'):
                zeros()
            return s.prove(l, r, 'claim')
        ts = []
        for vec, _, rep, args in results:
            if vec or not rep.inf:
                raise Fail('only O can be a result here')
            env = dict(zip(rep.coords, [x(a) for a in args]))
            parts = [prove('!=', subst(z, env), N(0)) for z in rep.inf.nonzero] + [prove('=', subst(l, env), subst(r, env)) for l, r, _ in rep.inf.eqs]
            ts.append('Or.inl ⟨rfl, %s⟩' % ', '.join(parts))
        ts += [prove(op, x(l), x(r)) for op, l, r in claims]
        s.out.append('exact ' + ('⟨%s⟩' % ',\n    '.join(ts) if len(ts) > 1 else ts[0]))
        return s.out
