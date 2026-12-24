#!/usr/bin/env python3
"""gen_common.py [-o DIR] [FILE | FAMILY | ID ..]: Lean files for formulas whose proof block is a list of steps over
frames (see ../FORMAT.md, "Proofs over frames"). Standard library only.

Each step is one rule of NistP/Formulas/Over.lean. Each side condition is an identity of polynomials; it is closed by
unfolding a few lines of the program and ring. Which lines: all at first, then every value that can stand as a letter
(the identity still holds at random numbers) is left folded, the latest first. Lean checks the result."""
import sys, math, random, itertools, textwrap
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
SMALL = sorted((s * Fraction(2)**i * Fraction(3)**j for s in (1, -1) for i in range(-8, 9) for j in range(-4, 5)),
               key=lambda c: (c.numerator.bit_length() + 2 * c.denominator.bit_length(), c))


BASIC = ('aff', 'affN', 'jac', 'jacN', 'jacL')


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


def from_poly(p):
    """The expression of a polynomial with whole coefficients."""
    e = None
    for m, c in sorted(p.items()):
        fs = ([N(abs(int(c)))] if abs(c) != 1 or not m else []) + [pw(V(v), k) for v, k in m]
        t = fs[0] if len(fs) == 1 else ('*', fs)
        e = (t if c > 0 else ('neg', t)) if e is None else ('+' if c > 0 else '-', e, t)
    return e or N(0)


class Rel:
    """v T = S; the hypothesis h states left = S."""
    def __init__(s, T, S, left, h, make=None):
        s.T, s.S, s.left, s.h, s.make = T, S, left, h, make


def named(v, n):
    return lvec({n(p): k for p, k in v.items()})


class Mark:
    def __init__(s, vec, f, X, Nn, hyp, tan=None, tv=None):
        # tan: None, or a function that gives twice the tangent's numerator and its proof; tv: the value of that
        s.vec, s.f, s.X, s.N, s.hyp, s.tan, s.tv = vec, f, X, Nn, hyp, tan, tv


class Frames:
    single = None

    def __init__(s, g):
        s.g, s.f, s.out, s.n = g, g.f, [], 0
        s.defs, s.rel, s.order = {}, {v: Rel(N(k), N(1), mul(N(k), V(v)), 'ε_' + v) for v, k in (('half', 2), ('third', 3))}, {}
        s.rng = random.Random(1)
        s.rnd, s.atoms, s.byval, s.nz, s.fnz, s.oks, s.dens, s.full = {}, {}, {}, {}, {}, [], {}, {}
        s.uses, s.unborn, s.negs, s.names = set(), set(), {}, None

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
                    memo[v] = s.value(s.rel[v].S, U, memo) * pow(s.value(s.rel[v].T, U, memo), -1, P) % P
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
                todo += variables(s.defs[v][0]) if v in s.defs else variables(s.rel[v].T) + variables(s.rel[v].S)
        return seen

    def prove(s, l, r, what=''):
        """A tactic proof of l = r."""
        s.uses |= {'half', 'third'} & set(variables(l) + variables(r))
        if l == r:
            return 'rfl'
        d = ('-', l, r)
        if s.val(d):
            raise Fail('%s is false: %s = %s' % (what, show(l), show(r)))
        U = s.reach(d, None)
        for v in sorted(U, key=lambda v: (v not in s.rel, -s.order.get(v, 0))):
            if v in U:
                W = U - {v}
                if not s.value(d, W, {}):
                    U = s.reach(d, W)
        hs = [(V(v),) + s.defs[v] for v in sorted(U, key=lambda v: -s.order.get(v, 0)) if v in s.defs]
        simp = 'unfold_ring [%s]' % ', '.join('h%d' % i for i in range(len(hs))) if hs else 'kring'
        rs = sorted(v for v in U if v in s.rel)
        if not rs:
            return s.lemma(hs, (l, r), lambda n: simp)
        env = {}
        for v in sorted([v for v in U if v in s.defs], key=s.order.get):
            env[v] = poly(s.defs[v][0], env)
        rs.sort(key=lambda v: -s.order.get(v, -1e9))
        key = lambda m: (tuple(dict(m).get(v, 0) for v in rs), sum(k for _, k in m), m)
        Ts = [s.rel[v].T for v in rs if variables(s.rel[v].T)]
        for times in range(4 if Ts else 1):      # the identity may hold only after a denominator is cancelled
            by = pw(mul(*Ts), times) if times else N(1)
            rels = s.divide(pmul(poly(d, env), poly(by, env)), rs, env, key)
            if rels is not None:
                break
        else:
            raise Fail('%s: no cofactors for %s = %s' % (what, show(l), show(r)))
        den = math.lcm(*[Fraction(c).denominator for _, q in rels for c in q.values()], 1)
        used = [(v, q) for v, q in rels if q]
        s.uses |= {v for v, _ in used}
        k = len(hs)
        hs += [(s.rel[v].left, s.rel[v].S, s.relation(v)) for v, _ in used]
        cof = lambda q, n: ' + '.join('(%d)%s' % (c * den, ''.join(' * %s%s' % (n(u), ' ^ %d' % e if e > 1 else '') for u, e in m))
                                      for m, c in sorted(q.items()))
        tac = lambda n: 'linear_combination (norm := %s) %s' % (simp, ' + '.join('(%s) * h%d' % (cof(q, n), k + i) for i, (_, q) in enumerate(used)))
        if den == 1 and not times:
            return s.lemma(hs, (l, r), tac)
        by = mul(N(den), by) if times else N(den)
        return '(mul_left_cancel₀ %s %s)' % (s.nonzero(by) if times else s.number(Fraction(den)), s.lemma(hs, (mul(by, l), mul(by, r)), tac))

    def divide(s, G, rs, env, key):
        """Cofactors of the relations, or None if a remainder is left."""
        rels = []
        for v in rs:
            R = padd(poly(s.rel[v].left, env), poly(s.rel[v].S, env), -1)
            rels.append((v, R, max(R, key=key), {}))
        while G:
            m = max(G, key=key)
            for v, R, lm, q in rels:
                dm = dict(m)
                if all(dm.get(u, 0) >= k for u, k in lm):
                    for u, k in lm:
                        dm[u] -= k
                    t = tuple(sorted((u, k) for u, k in dm.items() if k))
                    c = Fraction(G[m]) / R[lm]
                    q[t] = q.get(t, 0) + c
                    G = padd(G, pmul({t: c}, R), -1)
                    break
            else:
                return None
        return [(v, {m: c for m, c in q.items() if c}) for v, _, _, q in rels]

    def relation(s, v):
        r = s.rel[v]
        if r.make:
            make, r.make = r.make, None
            make()
        return r.h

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
                    s.atoms[v] = s.times(s.mono(s.rel[v].S), s.mono(s.rel[v].T), -1)
                else:
                    d = s.defs[v][0] if v in s.defs else e
                    while d[0] == 'neg':
                        d = d[1]
                    s.atoms[v] = s.atom(e) if d == e or d[0] in '+-' and s.val(d[1]) and s.val(d[2]) else s.mono(s.defs[v][0])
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
        for x, y, sg in ((e[1], e[2], 1), (e[2], e[1], 1 if t == '+' else -1)):
            if not s.val(y):        # a summand that is 0
                return s.times((Fraction(sg), {}), s.mono(x))
        return s.atom(e)

    @staticmethod
    def times(u, v, k=1):
        return u[0] * v[0] ** k, vadd(u[1], v[1], k)

    def expr(s, u, dry=False):
        """A monomial as a polynomial expression."""
        def clear(m, depth, seen):      # quotients whose product takes the negative exponents away
            a = next((a for a, k in m.items() if k < 0), None)
            if a is None:
                return []
            key = tuple(sorted(m.items()))
            if depth and key not in seen:
                seen.add(key)
                for v in s.rel:
                    if s.mono(V(v))[1].get(a, 0) < 0:
                        r = clear(vadd(m, s.mono(V(v))[1], -1), depth - 1, seen)
                        if r is not None:
                            return [v] + r
            return None
        vs, extra = clear(u[1], 24, set()), {}
        if vs is None:
            raise Fail('%s does not divide' % [a for a, k in u[1].items() if k < 0])
        for v in vs:
            u, extra[v] = s.times(u, s.mono(V(v)), -1), extra.get(v, 0) + 1
        c, m = u[0], dict(u[1])
        for v, q in (('half', 2), ('third', 3)):
            while c.denominator % q == 0:
                c, extra[v] = q * c, extra.get(v, 0) + 1
        if c.denominator != 1:
            raise Fail('a factor %s' % c)
        if dry:
            return c, m, extra
        s.uses |= set(extra)
        for a in sorted(s.unborn & set(m)):      # a name for a sum that has no line of its own
            s.out.append('obtain ⟨%s, ε_%s⟩ : ∃ τ, τ = %s := ⟨_, rfl⟩' % (a, a, lean(s.defs[a][0])))
            s.unborn.remove(a)
            s.fold(a)
        fs = [pw(V(a), k) for a, k in list(sorted(m.items(), key=lambda x: s.order.get(x[0], 0))) + sorted(extra.items())]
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

    def name(s, e):
        """A small multiple of a line's value that equals e, or e."""
        if s.names is None:
            s.names = {}
            for c in SMALL:
                for v in sorted(s.defs, key=s.order.get, reverse=True):
                    if v[0] != 'κ':
                        s.names.setdefault(s.val(V(v)) * fmod(c) % P, (c, v))
        hit = s.names.get(s.val(e))
        return s.scaled(hit[0], V(hit[1])) if hit else e

    def scaled(s, c, e):
        return e if c == 1 else neg(e) if c == -1 else mul(s.expr((c, {})), e)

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
                r = s.rel[v]
                side = 'left' if r.left[1][0] == V(v) else 'right'
                h = '(%s_ne_zero_of_mul_eq_one %s)' % (side, s.relation(v)) if r.S == N(1) else '(%s_ne_zero_of_mul (ne_of_eq_of_ne %s %s))' % (
                    side, s.relation(v), s.nonzero(r.S))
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
        new = [a for a in variables(s.expr(u)) if a not in s.nz and a not in s.rel]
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
        sh = s.shape(rep)
        m = dict(zip(rep.coords, a))
        return tuple(e and s.g.x(subst(e, m)) for e in sh[:4])

    def shape(s, rep):
        """(frame, X, N, twice the tangent's numerator, its equation, other equations) of scaled Jacobian or affine coordinates."""
        c, one = rep.fin, {}
        if rep.inf or c.sample:
            raise Fail('steps over frames do not know the coordinates ' + rep.name)
        X = Y = Z = L = iL = None
        rest = []
        for i, (l, r, v) in enumerate(c.eqs):
            p = poly(('-', l, r))
            hit = [(m, k) for m, k in p.items() if {'x', 'y'} & set(dict(m))]
            if hit:
                (m, k), d = hit[0], dict(hit[0][0])
                w, others = 'x' if 'x' in d else 'y', [u for u in d if u not in 'xy']
                if len(hit) > 1 or d[w] > 1 or len(d) > 2 or (others and d[others[0]] != (2 if w == 'x' else 3)):
                    raise Fail('steps over frames do not know the coordinates ' + rep.name)
                Z = V(others[0]) if others else N(1)
                q = {n: Fraction(-j * (1 if w == 'x' else 2)) / k for n, j in p.items() if n != m}
                den = math.lcm(*[j.denominator for j in q.values()])
                g = math.gcd(*[int(j * den) for j in q.values()])
                e = s.scaled(Fraction(g, den), from_poly({n: j * den / g for n, j in q.items()}))
                X, Y = (e, Y) if w == 'x' else (X, e)
            elif 'a' in variables(l) + variables(r):
                iL = i
            else:
                rest.append(i)
        if X is None or Y is None or c.nonzero != ([Z] if Z != N(1) else []):
            raise Fail('steps over frames do not know the coordinates ' + rep.name)
        if iL is not None:
            l, r, _ = c.eqs[iL]
            k, p = linear_in(poly(('-', l, r)), 'a')
            k = k.get(tuple(poly(pw(Z, 4)))[0])
            if not k:
                raise Fail('steps over frames do not know the coordinates ' + rep.name)
            num = lambda e: poly(e, {'half': {(): Fraction(1, 2)}, 'third': {(): Fraction(1, 3)}})
            q = padd(num(mul(N(6), pw(X, 2))), num(unhalf(from_poly({n: j for n, j in p.items()}))), Fraction(-2) / k)
            den = math.lcm(*[Fraction(j).denominator for j in q.values()])
            L = s.scaled(Fraction(1, den), from_poly({n: j * den for n, j in q.items()}))
        return Z, X, Y, L, iL, rest

    def bridge(s, rep, inward):
        """A lemma between the coordinates and Over; returns its name applied to the facts about 2 and 3."""
        Z, X, Y, L, iL, rest = s.shape(rep)
        c, t = rep.fin, Frames(s.g)
        t.order = {v: i for i, v in enumerate(rep.coords)}
        over = 'Over 𝑃 %s %s %s' % (lean(Z, 3), lean(X, 3), lean(Y, 3))
        lhs = mul(N(2), ('+', mul(N(3), pw(X, 2)), mul(V('a'), pw(Z, 4))))
        more = ['%s ≠ 0' % lean(z) for z in c.nonzero] + (['%s = %s' % (lean(lhs), lean(L))] if L else []) + [lean_eq(*c.eqs[i][:2]) for i in rest]
        R = 'Rep.%s 𝑃 %s' % (rep.name, ' '.join(map(ln, rep.coords)))
        ex, ey = mul(V('x'), pw(Z, 2)), mul(N(2), V('y'), pw(Z, 3))
        ns = ['n%d' % i for i in range(len(c.nonzero))]
        solved = lambda l, r: next(v for v in reversed(variables(l)) if v in rep.coords)
        if inward:
            t.out.append('obtain ⟨x, y, h, %s⟩ := h' % ', '.join(ns + ['e%d' % i for i in range(len(c.eqs))]))
            for i, (l, r, v) in enumerate(c.eqs):
                if i not in rest:
                    t.tie(unhalf(l), unhalf(r), v, 'e%d' % i)
            ts = ['⟨x, y, h, %s, %s⟩' % (t.prove(X, ex), t.prove(Y, ey))] + ns + ([t.prove(lhs, L)] if L else []) + ['e%d' % i for i in rest]
            head, concl = '(h : %s)' % R, ' ∧ '.join([over] + more)
        else:
            t.out.append('obtain ⟨x, y, h, eX, eY⟩ := h')
            t.tie(X, ex, solved(X, ex), 'eX')
            t.tie(Y, ey, solved(Y, ey), 'eY')
            if L:
                t.tie(lhs, L, c.eqs[iL][2], 'eL')
            ts = ['x', 'y', 'h'] + ns + ['e%d' % i if i in rest else t.prove(unhalf(l), unhalf(r)) for i, (l, r, _) in enumerate(c.eqs)]
            head = ' '.join('(%s : %s)' % x for x in zip(['h'] + ns + ['eL'] * bool(L) + ['e%d' % i for i in rest], [over] + more))
            concl = R
        hv = [v for v in ('half', 'third') if v in t.uses or any(v in variables(e) for e in (X, Y, L or X))]
        s.uses |= set(hv)
        t.out.append('exact ⟨%s⟩' % ', '.join(ts) if len(ts) > 1 else 'exact ' + ts[0])
        text = ' (h₂ : (2 : 𝔽) ≠ 0) (h₃ : (3 : 𝔽) ≠ 0) {a b %s : 𝔽} {𝑃 : Pt a b}%s\n    %s :\n    %s := by\n%s\n' % (
            ' '.join(list(map(ln, rep.coords)) + hv), ''.join(' (ε_%s : %d * %s = 1)' % (v, 2 + (v == 'third'), v) for v in hv),
            head, concl, '\n'.join('  ' + x for x in t.out))
        return s.state(text.replace('𝑃', 'P₀'), ['h₂', 'h₃'] + ['ε_' + v for v in hv])[1:-1]

    def signed(s, m, sg):
        return m if sg > 0 else Mark(vadd({}, m.vec, -1), m.f, m.X, neg(m.N) if m.N[0] != 'neg' else ('neg', m.N), m.hyp + '.neg', m.tan, m.tv)

    def lhs(s, X, f):
        return mul(N(2), ('+', mul(N(3), pw(X, 2)), mul(s.g.x(V('a')), pw(f, 4))))

    def tangent(s, m, value=None):
        """By the line that made the point, or else (or if that has not the wanted value) by the curve's coefficient."""
        return m.tan() if m.tan and value in (None, m.tv) else (s.lhs(m.X, m.f), 'rfl')

    def lifted(s, m, f, X=None, Nn=None, vec=None):
        t = s.expr(s.times(s.mono(f), s.mono(m.f), -1))
        if X is None and t == N(1) and f == m.f:
            return m
        X0, N0 = mul(m.X, pw(t, 2)), mul(m.N, pw(t, 3))
        X, Nn, n = X or X0, Nn or N0, s.fresh('o')
        hf, hX = s.prove(f, mul(m.f, t), 'frame'), s.prove(X, X0, 'X')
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
        return Mark(m.vec, f, X, Nn, n, tan if m.tan else None, m.tan and m.tv * s.val(t) ** 4 % P)

    def typed(s, m):
        """The proof of the mark, with its point in normal form."""
        if m.hyp.endswith('.neg'):
            if m.hyp not in s.negs:
                s.negs[m.hyp] = n = s.fresh('o')
                s.out.append('have %s : Over %s %s %s %s := %s.congr %s rfl rfl rfl' % (n, s.term(m.vec), lean(m.f, 3), lean(m.X, 3), lean(m.N, 3), m.hyp, s.group(
                    None, lambda n: ('-(%s)' % named(vadd({}, m.vec, -1), n), named(m.vec, n)))))
            return s.negs[m.hyp]
        return m.hyp

    def common(s, A, B):
        (c, u), (d, v) = s.mono(A.f), s.mono(B.f)
        w = {a: max(u.get(a, 0), v.get(a, 0)) for a in set(u) | set(v)}
        f = A.f if w == u and (c / d).denominator == 1 else B.f if w == v and (d / c).denominator == 1 else s.expr((c * d, w))
        return s.lifted(A, f), s.lifted(B, f)

    def three(s, A, B, C):
        d = lambda u, v: ('-', u, v)
        h1, h2, h3, c1, c2 = d(A.X, B.X), d(A.X, C.X), d(B.X, C.X), d(A.N, B.N), d(A.N, C.N)
        n = d(mul(c1, h2), mul(c2, h1))
        u = lambda n: d(mul(N(4), pw(mul(h1, h2), 2), h3), mul(n, ('+', mul(c1, h2), mul(c2, h1))))
        eX = lambda n, u: ('+', mul(h3, u), mul(A.X, pw(n, 2)))
        eN = lambda n, u: ('neg', ('+', mul(A.N, pw(n, 3)), mul(u, ('+', mul(N(4), mul(h1, h2, pw(h3, 2))), mul(n, d(C.N, B.N))))))
        s.u = u
        return n, u(n), eX, eN

    def diffs(s, ops, n, g, X, name=lambda e: e):
        """The rule of three points that reads the y-coordinates by differences: t, v, c, q, X and twice N."""
        A, B, C = ops
        d, sm = lambda u, v: ('-', u, v), lambda u, v: ('+', u, v)
        t0, c0 = mul(n, g), mul(d(C.X, B.X), d(C.X, A.X), g)
        t, c = name(t0), name(c0)
        v0 = mul(N(2), d(B.X, A.X), c)
        q0 = mul(d(C.N, A.N), sm(mul(N(2), d(B.N, A.N), d(C.X, B.X)), mul(d(C.N, B.N), d(B.X, A.X))), g)
        v, q = name(v0), name(q0)
        eX = sm(sm(pw(v, 2), mul(N(2), c, d(B.N, A.N), t)), mul(d(sm(A.X, B.X), C.X), pw(t, 2)))
        eN = sm(mul(pw(t, 2), d(q, mul(d(B.N, A.N), t))), mul(N(2), v, d(mul(N(3), X), pw(v, 2))))
        return (t, t0), (c, c0), (v, v0), (q, q0), eX, eN

    def prepare(s, i):
        """Operands of step i at one scale, its denominator, the conditions and the lemma that ties them."""
        if i not in s.dens:
            name, terms, _ = s.steps[i]
            ms = [s.signed(s.marks[p], k) for p, k in terms]
            if len(ms) == 1:
                A = ms[0]
                s.dens[i] = dict(ops=[A], den=A.N, conds=[vadd(A.vec, A.vec)], shapes=['{0} + {0}'], iff='Over.n_ne_zero_iff')
            elif len(ms) == 3:
                A, B = s.common(ms[0], ms[1])
                A, C = s.common(A, ms[2])
                f, X, Nn = s.convert(*s.steps[i][2])[:3]
                perms = list(itertools.permutations([A, s.lifted(B, A.f), C]))
                gof = lambda ops: N(s.val(f) * pow(s.val(mul(A.f, s.three(*ops)[0])), -1, P) % P)
                perms.sort(key=lambda ops: s.val(mul(N(2), Nn)) != s.val(s.diffs(ops, s.three(*ops)[0], gof(ops), X)[-1]))
                for ops in perms:     # the rule is not symmetric
                    n, u, eX, eN = s.three(*ops)
                    g = s.val(f) * pow(s.val(mul(A.f, n)), -1, P) % P
                    if s.val(X) == s.val(eX(n, u)) * g * g % P:
                        break
                A, B, C = ops
                s.dens[i] = dict(ops=list(ops), den=n, iff='Over.three_ne_zero_iff h₂', shapes=['{0} - {1}', '{0} - {2}', '{1} - {2}', '{0} + {1} + {2}'],
                                 conds=[vadd(A.vec, B.vec, -1), vadd(A.vec, C.vec, -1), vadd(B.vec, C.vec, -1), vadd(vadd(A.vec, B.vec), C.vec)])
                s.g.three = True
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
            d['terms'] = [lambda n, t=t: t.format(*['(%s)' % named(o.vec, n) if '{%d}' % j in t else '' for j, o in enumerate(d['ops'])]) for t in d['shapes']]
        return s.dens[i]

    def denmono(s, d):
        e, f = d['den'], s.mono(d['ops'][0].f)
        if len(d['ops']) == 1 or s.val(e) in s.byval:
            return s.mono(e)
        k = 2 if d['iff'].startswith('Over.sub') else 5 if len(d['ops']) == 3 else 6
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
        for p, rep, _ in s.f.points:      # an input point is not O
            if multiple({p: 1}, c) is not None:
                return 'fun ζ => %s.ne_zero %s' % (s.marks[p].hyp, s.group(lambda n: (t(n), '0'), lambda n: (n(p), '0'), multiple({p: 1}, c)))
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
            right = 'fun ξ ζ₀ => %s.2 %s %s' % (iff, '⟨%s⟩' % ', '.join(ts) if len(ts) > 1 else '(%s)' % ts[0], s.vanish(mu, m, a, 'ζ₀'))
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
            s.oks += [(c, d['terms'][j], d['ok'] + '.2' * j + ('.1' if j + 1 < len(d['conds']) else '')) for j, c in enumerate(d['conds'])]

    def need(s, a):
        if a not in s.nz:
            for i, (name, terms, _) in enumerate(s.steps):
                if (len(terms) > 1 or abs(terms[0][1]) == 2) and all(p in s.marks for p, _ in terms) and a in s.prepare(i)['mono'][1]:
                    s.open_den(i)
                    if a in s.nz:
                        break
            else:
                raise Fail('%s is not known to differ from 0' % a)
        return s.nz[a]

    def step(s, i):
        name, terms, (rep, args) = s.steps[i]
        f, X, Nn, L2 = s.convert(rep, args)
        if len(terms) == 1 and abs(terms[0][1]) == 1:
            A = s.signed(s.marks[terms[0][0]], terms[0][1])
            m = s.lifted(A, f, X, Nn)
        else:
            s.open_den(i)
            d = s.dens[i]
            A, B = d['ops'][0], d['ops'][-1]
            u = s.times(s.mono(f), s.mono(A.f), -1)
            t, g = s.expr(u), s.expr(s.times(u, d['mono'], -1))
            n, hf = s.fresh('o'), s.nonzero(f)
            given = "(f' := %s) (X%s := %s) (N%s := %s) h₂ %s" % (lean(f), "'" * (abs(terms[0][1]) == 2 and B is not A), lean(X), "'" * (
                abs(terms[0][1]) == 2 and B is not A), lean(Nn), ' '.join('(%s)' % s.typed(o) for o in d['ops']))
            t2, t3, tan, e = pw(t, 2), pw(t, 3), None, None
            if len(terms) == 3:
                _, _, eX, eN = s.three(*d['ops'])
                E = s.expr(d['mono'])
                u0 = s.u(E)
                if s.val(Nn) == s.val(mul(eN(E, u0), pw(g, 3))):
                    u = s.name(u0)
                    s.out.append('have %s := Over.three %s %s %s %s %s\n    %s %s %s\n    %s %s' % (
                        n, given, lean(E, 3), lean(g, 3), lean(u, 3), hf, s.prove(f, mul(A.f, mul(E, g)), 'frame'), s.prove(E, d['den'], 'n'),
                        s.prove(u, u0, 'u'), s.prove(X, mul(eX(E, u), pw(g, 2)), 'X'), s.prove(Nn, mul(eN(E, u), pw(g, 3)), 'N')))
                elif s.val(mul(N(2), Nn)) == s.val(s.diffs(d['ops'], E, g, X)[-1]):       # the y-coordinate from differences
                    *nm, eX, eN = s.diffs(d['ops'], E, g, X, s.name)
                    s.out.append('have %s := Over.three_diffs %s %s %s %s %s\n    %s %s %s\n    %s %s' % (
                        n, given, lean(E, 3), lean(g, 3), ' '.join(lean(a, 3) for a, _ in nm), hf, s.prove(f, mul(A.f, mul(E, g)), 'frame'),
                        s.prove(E, d['den'], 'n'), ' '.join(s.prove(a, b, 'part') for a, b in nm), s.prove(X, eX, 'X'), s.prove(mul(N(2), Nn), eN, 'N')))
                    s.g.diffs = True
                else:       # the y-coordinate from the sums of the coordinates
                    P1, P2, P3 = d['ops']
                    df, sm = lambda u, v: ('-', u, v), lambda u, v: ('+', u, v)
                    t0, d0 = mul(E, g), mul(N(2), mul(df(P1.X, P2.X), df(P1.X, P3.X), df(P2.X, P3.X)), g)
                    k0 = mul(df(mul(df(P1.N, P3.N), df(P1.X, P2.X), sm(P1.X, P2.X)), mul(df(P1.N, P2.N), df(P1.X, P3.X), sm(P1.X, P3.X))), g)
                    t1, d1, k1 = s.name(t0), s.name(d0), s.name(k0)
                    eX = df(df(pw(d1, 2), mul(N(2), mul(t1, k1))), mul(sm(sm(P1.X, P2.X), P3.X), pw(t1, 2)))
                    eN = df(mul(sm(sm(P1.N, P2.N), P3.N), pw(t1, 3)), mul(N(2), mul(d1, df(pw(d1, 2), mul(N(3), mul(t1, k1))))))
                    s.out.append('have %s := Over.three_sums %s %s %s %s %s %s %s\n    %s %s %s\n    %s %s\n    %s %s' % (
                        n, given, lean(E, 3), lean(g, 3), lean(t1, 3), lean(d1, 3), lean(k1, 3), hf, s.prove(f, mul(A.f, mul(E, g)), 'frame'),
                        s.prove(E, d['den'], 'n'), s.prove(t1, t0, 't'), s.prove(d1, d0, 'd'), s.prove(k1, k0, 'k'), s.prove(X, eX, 'X'), s.prove(Nn, eN, 'N')))
                    s.g.sums = True
                vec, h1 = d['conds'][-1], n
            elif B is not A and abs(terms[0][1]) == 2:
                h, r, E = ('-', B.X, A.X), ('-', B.N, A.N), s.expr(d['mono'])
                j = mul(N(4), pw(h, 3), A.N)
                k0 = ('+', mul(r, E), j)
                k = s.name(k0)
                eX = mul(('+', mul(B.X, pw(E, 2)), mul(N(4), h, A.N, k)), pw(g, 2))
                eN = mul(('-', mul(N(2), k, ('+', mul(N(2), A.N, ('+', k, j)), pw(E, 2))), mul(B.N, pw(E, 3))), pw(g, 3))
                s.out.append('have %s := Over.twice_add %s %s %s %s %s\n    %s %s %s\n    %s %s' % (
                    n, given, lean(E, 3), lean(g, 3), lean(k, 3), hf, s.prove(f, mul(A.f, mul(E, g)), 'frame'), s.prove(E, d['den'], 'E'),
                    s.prove(k, k0, 'k'), s.prove(X, eX, 'X'), s.prove(Nn, eN, 'N')))
                vec, h1 = vadd(B.vec, A.vec, 2), n
            else:
                if B is A:
                    own = A.tan and (A.tv * s.val(g)) ** 2 % P == s.val(('+', mul(N(4), X), mul(N(8), A.X, t2)))
                    L, hL = s.tangent(A, None if own else -1)
                    M0, rule = mul(L, g), 'Over.tangent (L₂ := %s) %s %s' % (lean(L), given, hL)
                else:
                    M0, rule = mul(('-', A.N, B.N), g), 'Over.chord ' + given
                M = s.name(M0)      # a name for twice the slope's numerator keeps the identities small
                eX = ('-', pw(M, 2), mul(N(8), A.X, t2) if B is A else mul(N(4), ('+', A.X, B.X), t2))
                eN = ('-', mul(M, ('-', mul(A.X, t2), X)), mul(A.N, t3))
                s.out.append('have %s := %s %s %s %s %s\n    %s %s %s\n    %s %s' % (
                    n, rule, lean(g, 3), lean(t, 3), lean(M, 3), hf, s.prove(f, mul(A.f, t), 'frame'), s.prove(t, mul(d['den'], g), 'factor'),
                    s.prove(M, M0, 'slope'), s.prove(mul(N(4), X), eX, 'X'), s.prove(Nn, eN, 'N')))
                dA, dB = ('-', X, mul(A.X, t2)), ('-', X, mul(B.X, t2))
                e = ('-', mul(N(2), pw(dA, 2) if B is A else mul(dA, dB)), mul(M, Nn))
                vec, h1, tan = vadd(A.vec, B.vec), n + '.1', (lambda e=e, n=n: (e, n + '.2'))
            k = s.fresh('o')
            s.out.append('have %s : Over %s %s %s %s := %s.congr %s rfl rfl rfl' % (k, s.term(vec), lean(f, 3), lean(X, 3), lean(Nn, 3), h1,
                                                                                 s.group(None, lambda n: (d['terms'][-1](n), named(vec, n)))))
            m = Mark(vec, f, X, Nn, k, tan, e and s.val(e))
        if L2 is not None:
            e, h = s.tangent(m, s.val(L2))
            k = s.fresh('t')
            s.out.append('have %s : %s = %s := Eq.trans %s %s' % (k, lean(s.lhs(X, f)), lean(L2), h, s.prove(e, L2, 'tangent')))
            m.tan, m.tv = (lambda: (L2, k)), s.val(L2)
        s.marks[name] = m

    def result(s, vec, rep, args):
        f, X, Nn, L2 = s.convert(rep, args)
        for m in reversed(list(s.marks.values())):
            for sg in (1, -1):
                if not vadd(vec, m.vec, -sg):
                    try:
                        A = s.signed(m, sg)
                        t = s.expr(s.times(s.mono(f), s.mono(A.f), -1))
                    except Fail:
                        continue
                    if s.val(X) == s.val(mul(A.X, pw(t, 2))) and s.val(Nn) == s.val(mul(A.N, pw(t, 3))):
                        same = (f, X, Nn) == (A.f, A.X, A.N)
                        r = A if same else s.lifted(A, f, X, Nn)
                        o = '(%s)' % s.typed(r)
                        if lvec(r.vec) != lvec(vec):
                            o = '(%s.congr %s rfl rfl rfl)' % (o, s.group(None, lambda n: (named(r.vec, n), named(vec, n))))
                        k = rep.name
                        if k not in BASIC:
                            m1, rest = dict(zip(rep.coords, map(s.g.x, args))), s.shape(rep)[5]
                            ts = [o] + ([s.nonzero(f)] if rep.fin.nonzero else [])
                            if L2:
                                e, h = s.tangent(r, s.val(L2))
                                ts.append('(Eq.trans %s %s)' % (h, s.prove(e, L2, 'tangent')))
                            ts += [s.prove(*[s.g.x(subst(y, m1)) for y in rep.fin.eqs[i][:2]], 'coordinate') for i in rest]
                            return '%s %s' % (s.bridge(rep, False), ' '.join(ts))
                        if k == 'jacL':
                            e, h = s.tangent(r, s.val(L2))
                            return 'Over.jacL h₂ %s %s (Eq.trans %s %s)' % (o, s.nonzero(f), h, s.prove(e, L2, 'tangent'))
                        return 'Over.%s%s %s%s' % (k, ' h₂' if k in ('aff', 'jac') else '', o, ' ' + s.nonzero(f) if k[0] == 'j' else '')
        raise Fail('no step gives %s as it is claimed' % show_vec(vec))

    def tie(s, l, r, v, h):
        """h : l = r defines v."""
        if l == V(v):
            s.defs[v] = (r, h)
            return
        c, rest = linear_in(poly(('-', l, r)), v)
        sg = 1 if sorted(c.items())[0][1] > 0 else -1
        T, S, n = from_poly(padd({}, c, sg)), from_poly(padd({}, rest, -sg)), s.fresh('ρ')
        s.out.append('have %s : %s = %s := %s' % (n, lean(mul(V(v), T)), lean(S), s.lemma(
            [(l, r, h)], (mul(V(v), T), S), lambda _: 'linear_combination (%d) * h0' % sg)))
        s.rel[v] = Rel(T, S, mul(V(v), T), n)

    def open(s):
        """The lines, the hypotheses and the input points."""
        g, f = s.g, s.f
        pat = [ln(v) for v in g.inner] + ['ε_' + ln(l['var']) for l in g.real]
        s.out += ['refine lines ε ?_', 'intro ' + ' '.join(pat)]
        for l in g.hidden:
            s.out.append('obtain ⟨%s, ε_%s⟩ : ∃ τ, τ = %s := ⟨_, rfl⟩' % (ln(l['var']), ln(l['var']), lean(g.x(l['expr']))))
        for i, (l, r, v) in enumerate(f.where):
            s.order[v] = i - len(f.where)
            s.tie(g.x(l), g.x(r), v, 'ω_%d' % i)
        for i, l in enumerate(f.lines, 1):
            v = l['var']
            s.order[v] = i
            if l['kind'] in ('line', 'ghost'):
                s.defs[v] = (g.x(l['expr']), 'ε_' + ln(v))
            elif l['kind'] == 'inv':
                T = g.x(l['expr'])
                s.rel[v] = Rel(T, N(1), mul(V(v), T), 'γ₁_' + ln(v), lambda v=v, T=T: s.out.append(
                    'have γ₁_%s : %s * %s = 1 := inv_of_ne γ_%s %s' % (ln(v), ln(v), lean(T, 2), ln(v), s.nonzero(T))))
            else:
                raise Fail('steps over frames do not know lines of the kind ' + l['kind'])
        opened = {}
        for p, rep, args in f.points:
            if rep.name in BASIC + ('affHalf',):
                n = (rep.name[0] == 'j') + (rep.name == 'jacL')
                opened[p] = ['π_%s.over%s' % (ln(p), '.2' * i + ('.1' if i < n else '')) for i in range(n + 1)]
                continue
            sh, h = s.shape(rep), s.fresh('π')
            s.out.append('have %s := %s π_%s' % (h, s.bridge(rep, True), ln(p)))
            n = len(rep.fin.nonzero) + bool(sh[3]) + len(sh[5])
            opened[p] = [h + '.2' * i + ('.1' if i < n else '') for i in range(n + 1)]
            m1 = dict(zip(rep.coords, map(g.x, args)))
            for j, i in enumerate(sh[5]):       # further coordinates are tied like the lines of where
                l, r, v = rep.fin.eqs[i]
                if v and m1[v][0] == 'v' and m1[v][1] not in s.defs and m1[v][1] not in s.rel:
                    s.order[m1[v][1]] = -len(f.where) - .5
                    s.tie(g.x(subst(l, m1)), g.x(subst(r, m1)), m1[v][1], opened[p][n - len(sh[5]) + 1 + j])
        for v in f.ins + sorted(s.defs, key=s.order.get):
            if v not in g.A:
                s.mono(V(v))
        zs = [s.single] if s.single else [c for c in f.cases if c['conds'] == 'exceptional']
        s.zero = g.x(zs[0]['concl'][0][1]) if zs else None
        if zs:
            s.zmono = s.mono(s.zero)
            m = s.zexpr = s.expr(s.zmono)
            s.out.append('have μ₀ : %s = %s := %s' % (lean(s.zero), lean(m), s.prove(s.zero, m, 'product')))
        s.marks = {}
        for p, rep, args in f.points:
            fr, X, Nn, L2 = s.convert(rep, args)
            h = opened[p]
            if rep.fin.nonzero:
                s.learn(fr, h[1])
            s.marks[p] = Mark({p: 1}, fr, X, Nn, h[0], (lambda L2=L2, h=h[1 + len(rep.fin.nonzero)]: (L2, h)) if L2 else None, L2 and s.val(L2))
        for i, z in enumerate(f.nonzero):
            s.learn(g.x(z), 'ν_%d' % i)

    def run(s, script, hidden, single=None):
        """single: a case that names one item of unless; then only these items are concluded, not those of excluding."""
        g, f, s.single = s.g, s.f, single
        s.open()
        s.steps = []
        for k, text, line, _ in script:
            lhs, _, r = text.partition(':')
            name, _, comb = lhs.partition('=')
            terms = sorted([(m[0][0], int(c)) for m, c in poly(parse_expr(comb)).items()], key=lambda t: -abs(t[1]))
            s.steps.append((name.strip(), terms, f.point_rep(r)))
        for i, st in enumerate(s.steps):
            try:
                s.step(i)
            except Fail as e:
                raise Fail('step %s: %s' % (st[0], e))
        ts = [s.result(v, r, args) for v, _, r, args in f.results]
        ts += [s.prove(g.x(l), g.x(r), 'claim') if op == '=' else s.nonzero(g.x(l)) for op, l, r in f.claims]
        ts = [ln(v) for v in hidden] + ts
        res = '⟨%s⟩' % ',\n    '.join(ts) if len(ts) > 1 else ts[0]
        if s.zero is None:
            s.out.append('exact ' + res)
        else:
            xs = []
            for cl in [c for c, e in zip(f.unless, f.exact_items) if e or not single]:
                u = vadd(cl[0][1], cl[0][2], -1)
                hit = [(multiple(c, u), t, h) for c, t, h in s.oks if multiple(c, u) is not None]
                if not hit:
                    raise Fail('%s = O is no case of a step' % show_vec(u))
                m, t, h = hit[0]
                xs.append('fun ζ => %s %s' % (h, s.group(lambda n: (named(cl[0][1], n), named(cl[0][2], n)), lambda n: (t(n), '0'), m)))
            s.out.append('exact ⟨%s, %s,\n    %s⟩' % (s.nonzero(s.zero), '⟨%s⟩' % ',\n    '.join(xs) if len(xs) > 1 else xs[0], res))
        return s.out


class FrameGen(Gen):
    def theorem(self, name, doc, results, claims, hyps, points, setup, scripts, extra=()):
        f = self.f
        exceptional = name != 'correct' and f.cases[int(name[4:]) - 1]['conds'] == 'exceptional'
        items = [c for c, e in zip(f.unless, f.exact_items) if e]
        case = None if name == 'correct' else f.cases[int(name[4:]) - 1]
        single = case and not f.exact and not case['proof'] and case['conds'] in items and not results and len(claims) == 1 and claims[0][2] == N(0)
        if name != 'correct' and not exceptional and not single:
            return super().theorem(name, doc, results, claims, hyps, points, setup, [s for s in scripts if s is not f.proof], extra)
        used = [a for r in f.results for a in r[3]] + [y for c in f.claims for y in c[1:]]
        b, hv = self.binders(True, (), used)
        names = ' '.join(w for x in b for w in ([x[1:].split(' :')[0]] if x[0] == '(' else []) if w != 'h₂')
        k, text, ab = len(f.unless), '', '(b := b)' if self.A else '(a := a) (b := b)'
        if name == 'correct':
            hid = [l['var'] for l in self.hidden if l['var'] in {v for e in used for v in variables(e)}]
            concl = ' ∧\n    '.join(self.conj(results, claims))
            concl = '∃ %s, %s' % (' '.join(map(ln, hid)), concl) if hid else concl
            fr, err = Frames(self), None
            try:
                body = fr.run(f.proof[0][3], hid)
                body = ["obtain ⟨%s, ε_%s⟩ := exists_inv' %s" % (v, v, h) for v, h in (('half', 'h₂'), ('third', 'h₃'))
                        if v in fr.uses and v not in hv] + body
            except Fail as e:
                err, body = str(e), ['sorry -- ' + str(e)]
            self.thms.append((name, err))
            self.zero = any(c['conds'] == 'exceptional' for c in f.cases)
            none = ' ∧ '.join(llit(cl[0], True) for cl in f.unless) or 'True'
            z = [c for c in f.cases if c['conds'] == 'exceptional']
            z = lean(self.x(z[0]['concl'][0][1])) + ' ≠ 0' if z else None
            text += 'set_option maxHeartbeats 4000000 in\n/-- %s -/\ntheorem core %s\n    (Θ : %s) :\n    %s := by\n%s\n\n' % (
                'If %s or no exceptional case occurs, then both hold and the results are right.' % z if z else 'The steps.',
                '\n    '.join(b), '%s ∨ (%s)' % (z, none) if z else none,
                '%s ∧ (%s) ∧\n    (%s)' % (z, none, concl) if z else concl, '\n'.join('  ' + x for x in body))
            xi = '⟨%s⟩' % ', '.join('ξ_%d' % i for i in range(k)) if k > 1 else 'ξ_0' if k else 'trivial'
            pf = '(core %s h₂ h₃ %s (Or.inr %s)).2.2' % (ab, names, xi) if z else 'core %s h₂ h₃ %s %s' % (ab, names, xi)
            return text + '/-- %s -/\ntheorem correct %s :\n    %s :=\n  %s\n\n' % ('\n'.join(textwrap.wrap(doc, 100, break_on_hyphens=False)), '\n    '.join(b + hyps), concl, pf)
        if single:      # beside excluding: the steps once more, from a product that is not 0
            z = lean(self.x(claims[0][1]))
            if z not in self.exact:
                self.exact[z] = 'exact%d' % (len(self.exact) + 1)
                fr, err = Frames(self), None
                try:
                    body = fr.run(f.proof[0][3], [], case)
                    body = ["obtain ⟨%s, ε_%s⟩ := exists_inv' %s" % (v, v, h) for v, h in (('half', 'h₂'), ('third', 'h₃'))
                            if v in fr.uses and v not in hv] + body
                except Fail as e:
                    err, body = str(e), ['sorry -- ' + str(e)]
                self.thms.append((self.exact[z], err))
                text += 'set_option maxHeartbeats 4000000 in\n/-- If %s ≠ 0, none of the cases occurs in which the formula fails, and the results are right. -/\ntheorem %s %s\n    (Θ : %s ≠ 0 ∨ (%s)) :\n    %s ≠ 0 ∧ (%s) ∧\n    (%s) := by\n%s\n\n' % (
                    z, self.exact[z], '\n    '.join(b), z, ' ∧ '.join(llit(cl[0], True) for cl in f.unless), z,
                    ' ∧ '.join(llit(cl[0], True) for cl in items), ' ∧\n    '.join(self.conj(f.results, f.claims)), '\n'.join('  ' + x for x in body))
            self.thms.append((name, None))
            j = items.index(case['conds'])
            pf = 'by_contra fun η => (%s %s h₂ h₃ %s (Or.inl η)).2.1%s χ' % (self.exact[z], ab, names, '.2' * j + '.1' * (j + 1 < len(items)))
            return text + '/-- %s -/\ntheorem %s %s :\n    %s :=\n  %s\n\n' % ('\n'.join(textwrap.wrap(doc, 100, break_on_hyphens=False)), name, '\n    '.join(b + hyps), z + ' = 0', pf)
        if len(claims) != 1 or results:
            raise FormatError('%s: over frames, "case exceptional" states that one product is 0' % f.id)
        self.thms.append((name, None))

        pf = ['by_contra η', 'obtain ⟨-, %s, -⟩ := core %s h₂ h₃ %s (Or.inl η)' % (
            '⟨%s⟩' % ', '.join('ξ_%d' % i for i in range(k)) if k > 1 else 'ξ_0', ab, names),
              'rcases χ with %s' % ' | '.join('χ' for _ in range(k))] + ['· exact ξ_%d χ' % i for i in range(k)]
        if k == 1:
            pf[2:] = ['exact ξ_0 χ']
        return '/-- %s -/\ntheorem %s %s :\n    %s := by\n%s\n\n' % ('\n'.join(textwrap.wrap(doc, 100, break_on_hyphens=False)), name, '\n    '.join(b + hyps),
                                                                   ' ∧ '.join(self.conj(results, claims)), '\n'.join('  ' + x for x in pf))

    def text(self):
        self.exact = {}
        t = super().text()
        return t.replace('import ', 'import NistP.Formulas.OverRep\n%simport ' % ('import NistP.Formulas.OverThree\n' * hasattr(self, 'three') + 'import NistP.Formulas.OverSums\n' * hasattr(self, 'sums') + 'import NistP.Formulas.OverDiffs\n' * hasattr(self, 'diffs')), 1).replace('tools/gen_lean.py', 'tools/gen_common.py', 1)


def over_frames(f):
    return bool(f.proof) and f.proof[0][0] == 'frames'


def main(args):
    out = OUT
    if args[:1] == ['-o']:
        out, args = args[1], args[2:]
    reps, bad = load_reps(), 0
    for path in catalogue(args):
        f = parse_formula(path, reps)
        if not over_frames(f):
            continue
        g = FrameGen(f)
        write(os.path.join(out, *module(f).split('.')) + '.lean', g.text())
        errs = [(n, e) for n, e in g.thms if e]
        bad += bool(errs)
        print('%-5s %s%s' % ('open' if errs else 'ok', module(f), ''.join('\n      %s: %s' % e for e in errs)), flush=True)
    return bad > 0


if __name__ == '__main__':
    sys.setrecursionlimit(20000)
    sys.exit(main(sys.argv[1:]))
