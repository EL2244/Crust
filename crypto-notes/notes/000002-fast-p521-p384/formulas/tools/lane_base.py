"""Bookkeeping for gen_lanes.py: values of a program at random numbers, identities closed by unfolding as few lines as
possible, monomials, points over a common denominator. Standard library only; Lean checks everything that is written."""
import sys, random, textwrap
from fractions import Fraction
import gen_lean
from gen_lean import Gen, lvec, llit, lclause, ln, lean, lean_eq, unhalf, camel, module, write, OUT
from formula import *

P = 2**127 - 1
V = lambda s: ('v', s)
N = lambda k: ('n', k) if k >= 0 else ('neg', ('n', -k))
mul = lambda *fs: ('*', list(fs))
pw = lambda e, k: e if k == 1 else ('^', e, k)
neg = lambda e: e[1] if e[0] == 'neg' else ('neg', e)
SMALL = [Fraction(s * 2**i, 1) * Fraction(2)**-j * t for s in (1, -1) for i, j in [(k, 0) for k in range(9)] + [(0, k) for k in range(1, 9)]
         for t in (1, 3, Fraction(1, 3))]


class Fail(Exception):
    pass


def fmod(c):
    return c.numerator * pow(c.denominator, -1, P) % P


def multiple(u, v):
    """m with u = m v, or None."""
    if set(u) != set(v) or not v:
        return None
    q = {Fraction(u[p], v[p]) for p in v}
    m = q.pop()
    return int(m) if not q and m.denominator == 1 else None


def named(v, n):
    return lvec({n(p): k for p, k in v.items()})


class Mark:
    def __init__(s, vec, f, X, Nn, hyp, tan=None):
        s.vec, s.f, s.X, s.N, s.hyp, s.tan = vec, f, X, Nn, hyp, tan    # tan: function -> (expression, proof) or None


class Steps:
    def __init__(s, g):
        s.g, s.f, s.out, s.n = g, g.f, [], 0
        s.defs, s.rel, s.order = {}, {'half': (N(2), 'ε_half', True)}, {}
        s.rng = random.Random(1)
        s.rnd, s.atoms, s.byval, s.nz, s.fnz, s.oks, s.dens, s.full = {}, {}, {}, {}, {}, [], {}, {}
        s.uses_half, s.unborn, s.negs = False, set(), {}

    def fresh(s, p):
        s.n += 1
        taken = set(s.f.ins) | {l['var'] for l in s.f.lines} | set(s.f.ghosts()) | {q[0] for q in s.f.points}
        return s.fresh(p) if '%s%d' % (p, s.n) in taken else '%s%d' % (p, s.n)

    def lemma(s, hyps, goal, tactic):
        """A lemma about letters; hyps: (left, right, proof); lemmas of one shape are stated once. Returns the term."""
        ren = {}
        for l, r, _ in hyps + [goal + (None,)]:
            for v in variables(l) + variables(r):
                ren.setdefault(v, V('v%d' % (len(ren) + 1)))
        st = lambda l, r: 'poly(%s = %s)' % (lean(subst(l, ren)), lean(subst(r, ren)))
        text = ' %s%s :\n    %s := by\n  %s\n' % ('{%s : 𝔽}' % ' '.join(v[1] for v in ren.values()) if ren else '', ''.join(
            '\n    (h%d : %s)' % (i, st(l, r)) for i, (l, r, _) in enumerate(hyps)), st(*goal), tactic(lambda v: ren[v][1]))
        return s.state(text, [h for _, _, h in hyps])

    def state(s, text, args):
        if text not in s.g.aux:
            s.g.aux.append(text)
        return '(%s)' % ' '.join(['aux%d' % (s.g.aux.index(text) + 1)] + args)

    def group(s, hyp, goal, m=0):
        """A fact in the group: goal from m times hyp. Both are pairs of Lean terms as functions of the points' names."""
        names = {}
        nm = lambda p: names.setdefault(p, 'p%d' % (len(names) + 1))
        h = '\n    (h : (%s : G) = %s)' % hyp(nm) if hyp else ''
        c = '(%s : G) = %s' % goal(nm)
        return s.state(' {G : Type*} [AddCommGroup G] {%s : G}%s :\n    %s := by\n  %s\n' % (
            ' '.join(names.values()), h, c, 'linear_combination (norm := abel1) (%d : ℤ) • h' % m if hyp else 'abel1'), ['ζ'] if hyp else [])

    def vanish(s, mu, m, a, z):
        """From mu : e = m and z : a = 0, e = 0."""
        return s.lemma([(V('e.'), m, mu), (V(a), N(0), z)], (V('e.'), N(0)), lambda n: 'rewrite [h0, h1]; kring')

    # ---- values
    def value(s, e, U, memo):
        t = e[0]
        if t == 'n':
            return e[1] % P
        if t == 'v':
            v = e[1]
            if v not in memo:
                if v in s.defs and (U is None or v in U):
                    memo[v] = s.value(s.defs[v][0], U, memo)
                elif v in s.rel and (U is None or v in U):
                    memo[v] = pow(s.value(s.rel[v][0], U, memo), -1, P)
                else:
                    memo[v] = s.rnd.setdefault(v, s.rng.randrange(P))
            return memo[v]
        if t == '*':
            r = 1
            for x in e[1]:
                r = r * s.value(x, U, memo) % P
            return r
        if t == '^':
            return pow(s.value(e[1], U, memo), e[2], P)
        if t == 'neg':
            return -s.value(e[1], U, memo) % P
        return (s.value(e[1], U, memo) + (1 if t == '+' else -1) * s.value(e[2], U, memo)) % P

    def val(s, e):
        return s.value(e, None, s.full)

    def reach(s, e, U):
        seen, todo = set(), variables(e)
        while todo:
            v = todo.pop()
            if v not in seen and (U is None or v in U) and (v in s.defs or v in s.rel):
                seen.add(v)
                todo += variables((s.defs.get(v) or s.rel[v])[0])
        return seen

    def prove(s, l, r, what=''):
        """A tactic proof of l = r."""
        if l == r:
            return 'rfl'
        d = ('-', l, r)
        if s.val(d):
            raise Fail('%s is false: %s = %s' % (what, show(l), show(r)))
        U = s.reach(d, None)
        for v in sorted(U, key=lambda v: (v not in s.rel, -s.order.get(v, 0), v)):
            if v in U:
                W = U - {v}
                if not s.value(d, W, {}):
                    U = s.reach(d, W)
        hs = [(V(v),) + s.defs[v] for v in sorted(U, key=lambda v: (-s.order.get(v, 0), v)) if v in s.defs]
        simp = 'unfold_ring [%s]' % ', '.join('h%d' % i for i in range(len(hs))) if hs else 'kring'
        rs = sorted(v for v in U if v in s.rel)
        if not rs:
            return s.lemma(hs, (l, r), lambda n: simp)
        env = {}
        for v in sorted([v for v in U if v in s.defs], key=lambda v: (s.order[v], v)):
            env[v] = poly(s.defs[v][0], env)
        G, rels = poly(d, env), []
        key = lambda m: (tuple(dict(m).get(v, 0) for v in rs), sum(k for _, k in m), m)
        for v in rs:
            R = padd(pmul(poly(V(v)), poly(s.rel[v][0], env)), {(): 1}, -1)
            rels.append((v, R, max(R, key=key), {}))
        rest = {}
        while G:
            m = max(G, key=key)
            for v, R, lm, q in rels:
                dm = dict(m)
                if all(dm.get(u, 0) >= k for u, k in lm):
                    for u, k in lm:
                        dm[u] -= k
                    t = {tuple(sorted((u, k) for u, k in dm.items() if k)): Fraction(G[m]) / R[lm]}
                    q.update(padd(q, t))
                    G = padd(G, pmul(t, R), -1)
                    break
            else:
                raise Fail('%s: no cofactors for %s = %s' % (what, show(l), show(r)))
        den = 1
        for _, _, _, q in rels:
            for c in q.values():
                den = max(den, Fraction(c).denominator)
        used = [(v, q) for v, _, _, q in rels if any(q.values())]
        s.uses_half |= any(v == 'half' for v, _ in used)
        k = len(hs)
        hs += [((mul(N(2), V(v)) if v == 'half' else mul(V(v), s.rel[v][0])), N(1), s.relation(v)) for v, _ in used]
        cof = lambda q, n: ' + '.join('(%d)%s' % (c * den, ''.join(' * %s%s' % (n(u), ' ^ %d' % e if e > 1 else '') for u, e in m))
                                      for m, c in sorted(q.items()) if c)
        tac = lambda n: 'linear_combination (norm := %s) %s' % (simp, ' + '.join('(%s) * h%d' % (cof(q, n), k + i) for i, (_, q) in enumerate(used)))
        if den == 1:
            return s.lemma(hs, (l, r), tac)
        return '(mul_left_cancel₀ %s %s)' % (s.number(Fraction(den)), s.lemma(hs, (mul(N(den), l), mul(N(den), r)), tac))

    def relation(s, v):
        T, h, have = s.rel[v]
        if not have:
            s.out.append('have %s : %s * %s = 1 := inv_of_ne γ_%s %s' % (h, ln(v), lean(T, 2), ln(v), s.nonzero(T)))
            s.rel[v] = (T, h, True)
        return h

    # ---- monomials: (number, {atom: exponent}); inverses and 1/2 are negative exponents
    def atom(s, e):
        x = s.val(e)
        if x in s.byval:
            a, c = s.byval[x]
            return c, {a: 1}
        if e[0] != 'v':
            v = s.fresh('κ')
            s.unborn.add(v)
            s.defs[v], s.order[v] = (e, 'ε_' + v), max([s.order.get(u, 0) for u in variables(e)]) + .5
            e = V(v)
        for c in SMALL:
            s.byval.setdefault(x * fmod(c) % P, (e[1], c))
        return Fraction(1), {e[1]: 1}

    def mono(s, e):
        t = e[0]
        if not variables(e):
            return Fraction(poly(e).get((), 0)), {}
        if t == 'v':
            v = e[1]
            if v not in s.atoms:
                if v in s.rel:
                    c, m = s.mono(s.rel[v][0])
                    s.atoms[v] = (1 / c, {a: -k for a, k in m.items()})
                else:
                    d = s.defs[v][0] if v in s.defs else e
                    while d[0] == 'neg':
                        d = d[1]
                    s.atoms[v] = s.atom(e) if d[0] in '+-' or d == e else s.mono(s.defs[v][0])
            return s.atoms[v]
        if t == 'neg':
            c, m = s.mono(e[1])
            return -c, m
        if t == '^':
            c, m = s.mono(e[1])
            return c ** e[2], {a: k * e[2] for a, k in m.items()}
        if t == '*':
            r = (Fraction(1), {})
            for x in e[1]:
                r = s.times(r, s.mono(x))
            return r
        return s.atom(e)

    @staticmethod
    def times(u, v, k=1):
        return u[0] * v[0] ** k, vadd(u[1], v[1], k)

    def expr(s, u):
        """A monomial as a polynomial expression."""
        c, m = u[0], dict(u[1])
        extra = {}
        while any(k < 0 for k in m.values()):
            a = next(a for a, k in m.items() if k < 0)
            for v in s.rel:
                c1, m1 = s.mono(s.rel[v][0])
                if m1.get(a, 0) > 0 and all(k > 0 for k in m1.values()):
                    c, m, extra[v] = c * c1, vadd(m, m1), extra.get(v, 0) + 1
                    break
            else:
                raise Fail('%s does not divide' % a)
        while c.denominator % 2 == 0:
            c, extra['half'] = 2 * c, extra.get('half', 0) + 1
            s.uses_half = True
        if c.denominator != 1:
            raise Fail('a factor %s' % c)
        for a in sorted(s.unborn & set(m)):      # a name for a sum that has no line of its own
            s.out.append('obtain ⟨%s, ε_%s⟩ : ∃ τ, τ = %s := ⟨_, rfl⟩' % (a, a, lean(s.defs[a][0])))
            s.unborn.remove(a)
            s.fold(a)
        fs = [pw(V(a), k) for a, k in list(sorted(m.items(), key=lambda x: (s.order.get(x[0], 0), x[0]))) + sorted(extra.items())]
        fs = ([N(int(c))] if c != 1 or not fs else []) + fs
        return fs[0] if len(fs) == 1 else ('*', fs)

    def fold(s, a):
        """Lines in which the sum that a names is a factor are restated with the name."""
        x = s.val(V(a))

        def go(e, factor):
            if e[0] in '+-' and factor and s.val(e) in (x, P - x):
                return V(a) if s.val(e) == x else neg(V(a))
            return ('*', [go(y, True) for y in e[1]]) if e[0] == '*' else ('^', go(e[1], True), e[2]) if e[0] == '^' else e
        for v, (e, h) in list(s.defs.items()):
            e1 = go(e, False)
            if e1 != e:
                n = s.fresh('ε')
                s.out.append('have %s : %s = %s := %s' % (n, ln(v), lean(e1), s.lemma(
                    [(V(v), e, h), (V(a), s.defs[a][0], 'ε_' + a)], (V(v), e1), lambda n: 'unfold_ring [h0, h1]')))
                s.defs[v] = (e1, n)
                s.order[a] = min(s.order[a], s.order[v] - .25)

    def number(s, c):
        i = j = 0
        k = abs(int(c))
        while k % 2 == 0:
            k, i = k // 2, i + 1
        while k % 3 == 0:
            k, j = k // 3, j + 1
        t = 'η%d' % abs(c)
        if t not in s.fnz:
            s.fnz[t] = t
            s.out.append('have %s : (%d : 𝔽) ≠ 0 := num_ne h₂ h₃ %d %d (by norm_num)' % (t, abs(c), i, j))
        return t if c > 0 else '(neg_ne_zero.2 %s)' % t

    def factors(s, e):
        """e is the output of expr: a proof that it is not 0."""
        ts = []
        for x in (e[1] if e[0] == '*' else [e]):
            if not variables(x):
                ts.append(s.number(poly(x)[()]))
                continue
            v = variables(x)[0]
            if v in s.rel:
                h = '(%s_ne_zero_of_mul_eq_one %s)' % ('right' if v == 'half' else 'left', s.relation(v))
            else:
                h = s.need(v)
            ts.append(h if x[0] == 'v' else '(pow_ne_zero %d %s)' % (x[2], h))
        t = ts[0]
        for u in ts[1:]:
            t = '(mul_ne_zero %s %s)' % (t, u)
        return t

    def nonzero(s, e):
        key = lean(e)
        if key not in s.fnz:
            m = s.expr(s.mono(e))
            t, n = s.factors(m), s.fresh('φ')
            s.out.append('have %s : (%s : 𝔽) ≠ 0 := %s' % (n, key, t if m == e else 'ne_of_eq_of_ne %s %s' % (s.prove(e, m, 'product'), t)))
            s.fnz[key] = n
        return s.fnz[key]

    def learn(s, e, h):
        """From h : e != 0, its factors are not 0."""
        s.fnz.setdefault(lean(e), h)
        u = s.mono(e)
        new = [a for a in u[1] if a not in s.nz]
        if e[0] == 'v' and new == [e[1]]:
            s.nz[e[1]] = h
        elif new:
            m, n = s.expr(u), s.fresh('μ')
            s.out.append('have %s : %s = %s := %s' % (n, lean(e), lean(m), s.prove(e, m, 'product')))
            for a in new:
                s.out.append('have ν_%s : %s ≠ 0 := fun ζ => %s %s' % (ln(a), ln(a), h, s.vanish(n, m, a, 'ζ')))
                s.nz[a] = 'ν_' + ln(a)

    # ---- steps
    def term(s, vec):
        return '(%s : %s)' % (lvec(vec), s.g.pt())

    def convert(s, rep, args):
        a = [s.g.x(x) for x in args]
        two = lambda e: mul(N(2), e)
        k = rep.name
        if k in ('aff', 'affN', 'affHalf'):
            return (N(1), two(a[0]), mul(N(4), a[1]), None) if k == 'affHalf' else (N(1), a[0], two(a[1]) if k == 'aff' else a[1], None)
        if k in ('jac', 'jacN', 'jacL'):
            return a[2], a[0], two(a[1]) if k == 'jac' else a[1], two(a[3]) if k == 'jacL' else None
        raise Fail('unknown: the coordinates ' + k)

    def signed(s, m, sg):
        return m if sg > 0 else Mark(vadd({}, m.vec, -1), m.f, m.X, neg(m.N) if m.N[0] != 'neg' else ('neg', m.N), m.hyp + '.neg', m.tan)

    def lhs(s, X, f):
        return mul(N(2), ('+', mul(N(3), pw(X, 2)), mul(s.g.x(V('a')), pw(f, 4))))

    def tangent(s, m):
        return m.tan() if m.tan else (s.lhs(m.X, m.f), 'rfl')

    def lifted(s, m, f, X=None, Nn=None, vec=None):
        t = s.expr(s.times(s.mono(f), s.mono(m.f), -1))
        if X is None and t == N(1) and f == m.f:
            return m
        X0, N0 = mul(m.X, pw(t, 2)), mul(m.N, pw(t, 3))
        X, Nn, n = X or X0, Nn or N0, s.fresh('o')
        hf, hX = s.prove(f, mul(m.f, t), 'denominator'), s.prove(X, X0, 'X')
        s.out.append('have %s : Over %s %s %s %s := Over.lift %s %s %s %s %s' % (
            n, s.term(m.vec), lean(f, 3), lean(X, 3), lean(Nn, 3), '(%s)' % s.typed(m), lean(t, 3), hf, hX, s.prove(Nn, N0, 'N')))
        memo = []

        def tan():
            if not memo:
                L, h = s.tangent(m)
                k, e = s.fresh('t'), mul(L, pw(t, 4))
                s.out.append('have %s : %s = %s := Over.lift_tangent (f := %s) (X := %s) %s %s %s %s' % (
                    k, lean(s.lhs(X, f)), lean(e), lean(m.f), lean(m.X), h, lean(t, 3), hf, hX))
                memo.append((e, k))
            return memo[0]
        return Mark(m.vec, f, X, Nn, n, tan if m.tan else None)

    def typed(s, m):
        """The proof of the mark, with its point in normal form."""
        if m.hyp.endswith('.neg'):
            if m.hyp not in s.negs:
                s.negs[m.hyp] = n = s.fresh('o')
                s.out.append('have %s : %s %s %s %s %s := %s.congr %s rfl rfl rfl' % (n, getattr(m, 'ns', 'Over'), s.term(m.vec), lean(m.f, 3), lean(m.X, 3), lean(m.N, 3), m.hyp, s.group(
                    None, lambda n: ('-(%s)' % named(vadd({}, m.vec, -1), n), named(m.vec, n)))))
            return s.negs[m.hyp]
        return m.hyp

    def common(s, A, B):
        (c, u), (d, v) = s.mono(A.f), s.mono(B.f)
        w = {a: max(u.get(a, 0), v.get(a, 0)) for a in sorted(set(u) | set(v))}
        f = A.f if w == u and (c / d).denominator == 1 else B.f if w == v and (d / c).denominator == 1 else s.expr((c * d, w))
        return s.lifted(A, f), s.lifted(B, f)

    def prepare(s, i):
        """Operands of step i over one denominator, the denominator of the step, the conditions and the lemma that ties them."""
        if i not in s.dens:
            name, terms, _ = s.steps[i]
            ms = [s.signed(s.marks[p], k) for p, k in terms]
            if len(ms) == 1:
                A = ms[0]
                s.dens[i] = dict(ops=[A], den=A.N, conds=[vadd(A.vec, A.vec)], shapes=['{0} + {0}'], iff='Over.n_ne_zero_iff')
            else:
                A, B = s.common(*ms)
                if abs(terms[0][1]) == 1:
                    s.dens[i] = dict(ops=[A, B], den=('-', A.X, B.X), conds=[vadd(A.vec, B.vec, -1), vadd(A.vec, B.vec)],
                                     shapes=['{0} - {1}', '{0} + {1}'], iff='Over.sub_ne_zero_iff')
                else:
                    h = ('-', B.X, A.X)
                    E = ('-', pw(('-', B.N, A.N), 2), mul(N(4), pw(h, 2), ('+', B.X, mul(N(2), A.X))))
                    s.dens[i] = dict(ops=[A, B], den=E, conds=[vadd(B.vec, A.vec, -1), vadd(B.vec, A.vec, 2)],
                                     shapes=['{1} - {0}', '{0} + {0} + {1}'], iff='Over.twice_add_ne_zero_iff h₂')
            d = s.dens[i]
            d['mono'] = s.denmono(d)
            d['terms'] = [lambda n, t=t: t.format(*['(%s)' % named(o.vec, n) for o in d['ops']]) for t in d['shapes']]
        return s.dens[i]

    def denmono(s, d):
        e, f = d['den'], s.mono(d['ops'][0].f)
        if len(d['ops']) == 1 or s.val(e) in s.byval:
            return s.mono(e)
        k = 2 if d['iff'].startswith('Over.sub') else 6
        for m in s.marks.values():      # both operands may have been lifted since their difference was taken
            q = s.times(f, s.mono(m.f), -1)
            if all(x > 0 for x in q[1].values()):
                x = s.val(e) * pow(s.val(s.expr((Fraction(1), q[1]))), -k, P) % P
                if x in s.byval:
                    a, c = s.byval[x]
                    return s.times((c, {a: 1}), (Fraction(1), q[1]), k)
        return s.mono(e)

    def from_unless(s, c, t):
        for i, cl in enumerate(s.f.unless):
            m = multiple(vadd(cl[0][1], cl[0][2], -1), c)
            if m is not None and len(cl) == 1 and cl[0][0] == '=':
                k = len(s.f.unless)
                proj = 'ξ' + '.2' * i + ('.1' if i < k - 1 else '')
                return 'fun ζ => %s %s' % (proj, s.group(lambda n: (t(n), '0'), lambda n: (named(cl[0][1], n), named(cl[0][2], n)), m))
        raise Fail('no exceptional case covers %s = O' % show_vec(c))

    def open_den(s, i):
        """The denominator of step i is not 0, and so its conditions hold."""
        d = s.prepare(i)
        if 'ok' in d:
            return
        d['ok'] = None
        m = s.expr(d['mono'])
        new = [a for a in d['mono'][1] if a not in s.nz]
        iff, mu = s.fresh('ι'), s.fresh('μ')
        s.out.append('have %s := %s %s %s' % (iff, d['iff'], s.nonzero(d['ops'][0].f), ' '.join('(%s)' % s.typed(o) for o in d['ops'])))
        s.out.append('have %s : %s = %s := %s' % (mu, lean(d['den']), lean(m), s.prove(d['den'], m, 'denominator')))
        for a in new:
            ts = [s.from_unless(c, t) for c, t in zip(d['conds'], d['terms'])]
            right = 'fun ξ ζ₀ => %s.2 %s %s' % (iff, '⟨%s, %s⟩' % tuple(ts) if len(ts) > 1 else '(%s)' % ts[0], s.vanish(mu, m, a, 'ζ₀'))
            if s.zero is None:
                s.out.append('have ν_%s : %s ≠ 0 := %s' % (ln(a), ln(a), right.replace('fun ξ ', 'fun ').replace('ξ', 'Θ')))
            else:
                if a not in s.zmono[1]:
                    raise Fail('%s is no factor of %s' % (a, show(s.zero)))
                s.out.append('have ν_%s : %s ≠ 0 := Θ.elim (fun η ζ₀ => η %s)\n    (%s)' % (ln(a), ln(a), s.vanish('μ₀', s.zexpr, a, 'ζ₀'), right))
            s.nz[a] = 'ν_' + ln(a)
        if s.zero is not None:
            d['ok'] = s.fresh('k')
            s.out.append('have %s := %s.1 (ne_of_eq_of_ne %s %s)' % (d['ok'], iff, mu, s.factors(m)))
            s.oks += [(c, d['terms'][j], d['ok'] + ('.%d' % (j + 1) if len(d['conds']) > 1 else '')) for j, c in enumerate(d['conds'])]

    def need(s, a):
        if a not in s.nz:
            for i, (name, terms, _) in enumerate(s.steps):
                if (len(terms) == 2 or abs(terms[0][1]) == 2) and all(p in s.marks for p, _ in terms) and a in s.prepare(i)['mono'][1]:
                    s.open_den(i)
                    if a in s.nz:
                        break
            else:
                raise Fail('%s is not known to differ from 0' % a)
        return s.nz[a]
