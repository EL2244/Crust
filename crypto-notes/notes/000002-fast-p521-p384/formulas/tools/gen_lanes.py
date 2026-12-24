#!/usr/bin/env python3
"""gen_lanes.py [-o DIR] [FILE | FAMILY | ID ..]: Lean files for long programs of doublings and additions.

The proof block names only the chain of points:

    proof
      chain
        step R2 = 2 R            tangent
        step S = R2 + T          chord
        step Q = 2 R2 - T        both in one step ("by tangent E": the line of E uses the tangent at R2)
        begin Q                  the result holds Q with its doubling begun

Each step is a rule of NistP/Formulas/Over.lean. The coordinates of the new point are those of the rule, and are
replaced by values of the program wherever these agree at random numbers, up to factors 2^i 3^j. Side conditions are
closed by unfolding a few lines and ring. Standard library only; Lean checks the result."""
import sys, textwrap
from lane_base import *

CONST = {}
for _j in range(-20, 21):
    for _i in range(-60, 61):
        _c = Fraction(2)**_i * Fraction(3)**_j
        CONST[fmod(_c)], CONST[fmod(-_c)] = _c, -_c
two = lambda e: mul(N(2), e)
plus = lambda *es: es[0] if len(es) == 1 else ('+', plus(*es[:-1]), es[-1])
minus = lambda u, v: ('-', u, v)


def scaled(c, e):
    return e if c == 1 else neg(e) if c == -1 else mul(N(int(c)), e) if c > 0 else neg(mul(N(int(-c)), e))


class Lanes(Steps):
    def __init__(s, g):
        super().__init__(g)
        s.alist, s.inv, s.pool, s.raw = [], {}, [], []

    def letter(s, e):
        """A whole multiple of a value of the program that equals e, or None."""
        hit = sorted((abs(c), c, v) for c, v in s.look(s.val(e), s.pool) if c.denominator == 1)
        return scaled(hit[0][1], V(hit[0][2])) if hit else None

    # ---- values up to a factor
    def ratio(s, x, e):
        k = lean(e)
        if k not in s.inv:
            v = s.val(e)
            s.inv[k] = pow(v, -1, P) if v else 0
        return CONST.get(x * s.inv[k] % P)

    def look(s, x, names):
        return [(c, v) for v in names for c in [s.ratio(x, V(v))] if c is not None]

    def squares(s, e, depth=0):
        """Pairs (u, w) such that (u + w)^2 or (u - w)^2 occurs in the sum e."""
        out = []
        for v in variables(e):
            d = s.defs.get(v, (None,))[0]
            if d and d[0] == '^' and d[2] == 2 and d[1][0] in '+-':
                ts, todo = [], [d[1]]
                while todo:
                    t = todo.pop()
                    if t[0] in '+-':
                        todo += [t[1], t[2]]
                    else:
                        ts.append(t)
                out += [(u, w) for i, u in enumerate(ts) for w in ts[:i]]
            elif d and depth < 2 and d[0] in ('+', '-', 'neg'):
                out += s.squares(d, depth + 1)
        for t in walk(e):
            if t[0] == '^' and t[2] == 2 and t[1][0] in '+-':
                out.append((t[1][1], t[1][2]))
        return out

    def atom(s, e):
        x = s.val(e)
        hit = s.look(x, s.alist)
        if hit:
            return hit[0][0], {hit[0][1]: 1}
        for u, w in s.squares(s.defs[e[1]][0] if e[0] == 'v' and e[1] in s.defs else e):
            c = s.ratio(x, mul(u, w))
            if c is not None:
                return s.times((c, {}), s.times(s.mono(u), s.mono(w)))
        if e[0] != 'v':
            e = s.name(e)
        s.alist.append(e[1])
        return Fraction(1), {e[1]: 1}

    def name(s, e):
        v = s.fresh('κ')
        s.out.append('obtain ⟨%s, ε_%s⟩ : ∃ τ, τ = %s := ⟨_, rfl⟩' % (v, v, lean(e)))
        s.defs[v], s.order[v] = (e, 'ε_' + v), max([s.order.get(u, 0) for u in variables(e)] + [0]) + .5 + s.n * 1e-6
        s.pool.append(v)
        return V(v)

    def denmono(s, d):
        e, f = d['den'], s.mono(d['ops'][0].f)
        if len(d['ops']) == 1 or s.look(s.val(e), s.alist):
            return s.mono(e)
        k = 2 if d['iff'].startswith('Over.sub') else 6
        for m in s.marks.values():
            q = s.times(f, s.mono(m.f), -1)
            if all(x > 0 for x in q[1].values()):
                hit = s.look(s.val(e) * pow(s.val(s.expr((Fraction(1), q[1]))), -k, P) % P, s.alist)
                if hit:
                    return s.times((hit[0][0], {hit[0][1]: 1}), (Fraction(1), q[1]), k)
        return s.mono(e)

    def from_unless(s, c, t):
        for m in s.marks.values():      # a point that is known is not O
            k = multiple(m.vec, c)
            if k is not None:
                return 'fun ζ => %s.ne_zero %s' % (m.hyp, s.group(lambda n: (t(n), '0'), lambda n: (named(m.vec, n), '0'), k))
        return super().from_unless(c, t)

    def common(s, A, B):
        (c, u), (d, v) = s.mono(A.f), s.mono(B.f)
        w = {a: max(u.get(a, 0), v.get(a, 0)) for a in sorted(set(u) | set(v))}
        k = c if (c / d).denominator == 1 else d if (d / c).denominator == 1 else c * d
        f = A.f if (k, w) == (c, u) else B.f if (k, w) == (d, v) else s.expr((k, w))
        return s.lifted(A, f), s.lifted(B, f)

    # ---- coordinate systems: denominator, X, N, twice the tangent's numerator
    def convert(s, rep, args, z=None):
        a, k = [s.g.x(x) for x in args], rep.name
        sq = lambda e: pw(e, 2)
        if k in ('aff', 'affN', 'affHalf', 'jac', 'jacN', 'jacL'):
            return super().convert(rep, args)
        if k == 'jacYL':
            return a[2], a[0], two(a[1]), two(a[3])
        if k == 'jacUVF':
            return a[2], a[0], a[1], two(plus(minus(mul(a[3], a[4]), a[5]), sq(a[1])))
        if k == 'jacUVkl':
            return a[2], a[0], a[1], two(plus(minus(mul(a[3], a[4]), mul(a[5], a[6])), sq(a[1])))
        if k == 'jacTI':
            return a[2], a[0], a[1], plus(minus(sq(a[3]), sq(a[1])), a[4])
        if k == 'jacUVI':
            return a[2], a[0], a[1], plus(mul(N(2), a[3], a[4]), a[5], mul(N(2), sq(a[1])))
        if k == 'jac3L':
            return mul(N(3), a[2]), mul(N(3), a[0]), mul(N(27), a[1]), mul(N(162), a[3])
        if k == 'jacLlag':
            return mul(N(2), a[2], a[3]), a[0], a[1], two(a[4])
        if k in ('xnzz', 'xyzz', 'xnzzUVF'):
            if z is None:
                z = s.expr(s.times(s.mono(a[3]), s.mono(a[2]), -1))
            return z, a[0], two(a[1]) if k == 'xyzz' else a[1], two(plus(minus(mul(a[4], a[5]), a[6]), sq(a[1]))) if k == 'xnzzUVF' else None
        if k == 'begun':
            n = plus(mul(N(2), a[1], a[0]), a[2])
            return a[4], a[3], n, two(plus(sq(a[0]), mul(a[1], n)))
        if k == 'aheadSq':
            return mul(N(3), a[4]), mul(N(12), minus(a[2], a[0])), neg(mul(N(108), plus(mul(N(2), a[0], a[1]), mul(N(8), a[3])))), None
        raise Fail('unknown coordinates ' + k)

    def witness(s, rep, args):
        """The expression that the coordinate system says is not 0."""
        a = [s.g.x(x) for x in args]
        return mul(a[2], a[3]) if rep.name == 'jacLlag' else a[4] if rep.name in ('begun', 'aheadSq') else a[2]

    def tangent(s, m):
        """Twice the tangent's numerator, by a value of the program if there is one."""
        if not hasattr(m, 'best'):
            up = getattr(m, 'up', None)
            cands = ([m.tan()] if m.tan and not up else []) + [(s.lhs(m.X, m.f), 'rfl')]
            m.best = cands[0]
            xs = [s.val(up[0].tan()[0]) * pow(up[1], -4, P) % P] if up and up[0].tan else []
            for x in xs + [s.val(e) for e, _ in cands]:
                hit = [(c, v) for c, v in s.look(x, s.pool) if c.denominator == 1]
                if hit:
                    c, v = min(hit, key=lambda t: abs(t[0]))
                    L, k = scaled(c, V(v)), s.fresh('t')
                    s.out.append('have %s : %s = %s := %s' % (k, lean(s.lhs(m.X, m.f)), lean(L), s.tangent_is(m, L)))
                    m.best = (L, k)
                    break
            else:
                m.best = next((c for c in cands if s.look(s.val(c[0]), s.pool)), cands[0])
        return m.best

    def signed(s, m, sg):
        if sg > 0:
            return m
        r = super().signed(m, sg)
        r.tan = lambda: s.tangent(m)
        return r

    def tangent_is(s, m, L2):
        cands = ([m.tan()] if m.tan and not hasattr(m, 'up') else []) + [(s.lhs(m.X, m.f), 'rfl')]
        cands = [c for c in cands if s.val(c[0]) == s.val(L2)]
        if cands:      # by the last line through the point or by the curve, whichever is nearer
            e, h = min(cands, key=lambda c: s.depth(c[0], L2))
            return '(Eq.trans %s %s)' % (h, s.prove(e, L2, 'tangent'))
        if hasattr(m, 'up'):
            r, c, hf, hX = m.up
            return '(Over.unlift_tangent (f := %s) (X := %s) %s %d %s %s %s rfl)' % (
                lean(m.f), lean(m.X), s.tangent_is(r, mul(L2, pw(N(c), 4))), c, s.number(Fraction(c)), hf, hX)
        raise Fail('the tangent is not ' + show(L2))

    def unlifted(s, r, c, f, X, Nn):
        """The mark r over its denominator divided by the number c."""
        C, n = N(c), s.fresh('o')
        hf, hX = s.prove(r.f, mul(f, C), 'denominator'), s.prove(r.X, mul(X, pw(C, 2)), 'X')
        s.out.append('have %s : Over %s %s %s %s := Over.unlift (%s) %d %s %s %s %s' % (
            n, s.term(r.vec), lean(f, 3), lean(X, 3), lean(Nn, 3), s.typed(r), c, s.number(Fraction(c)), hf, hX, s.prove(r.N, mul(Nn, pw(C, 3)), 'N')))
        m = Mark(r.vec, f, X, Nn, n, None)
        m.up, m.tan = (r, c, hf, hX), lambda: s.tangent(m)
        return m

    def reduced(s, m):
        """Numbers that stand in front of the denominator and of both coordinates are divided out."""
        num = lambda e: next(iter(poly(e).items()))
        (vx, cx), (vn, cn), u, c = num(m.X), num(m.N), s.mono(m.f), 1
        for q in (2, 3):
            while u[0] % (c * q) == 0 and cx % (c * q)**2 == 0 and cn % (c * q)**3 == 0:
                c *= q
        if c == 1:
            return m
        return s.unlifted(m, c, s.expr((u[0] / c, u[1])), scaled(cx // c**2, V(vx[0][0])), scaled(cn // c**3, V(vn[0][0])))

    def match(s, X1, N1):
        """(k, X, N): k^2 X1 = X and k^3 N1 = N, in values of the program where possible."""
        hx, hn = s.look(s.val(X1), s.pool), s.look(s.val(N1), s.pool)
        best = None
        for k in (1, 2, 3, 4, 6, 8, 9, 12, 16, 32, 64):
            cx = sorted((abs(c * k**2), c * k**2, v) for c, v in hx if (c * k**2).denominator == 1)
            cn = sorted((abs(c * k**3), c * k**3, v) for c, v in hn if (c * k**3).denominator == 1)
            if best is None or bool(cx) + bool(cn) > best[0]:
                best = (bool(cx) + bool(cn), k, cx, cn)
        _, k, cx, cn = best
        return k, scaled(cx[0][1], V(cx[0][2])) if cx else None, scaled(cn[0][1], V(cn[0][2])) if cn else None

    def from_tangent(s, i, v):
        """The line of v is the denominator of step i by the tangent: v gets the other form as its definition."""
        ms = [s.signed(s.marks[p], k) for p, k in s.steps[i][1]]
        L, hL = s.tangent(ms[0])
        A, B = s.common(*ms)
        L, hL = s.tangent(A)
        h, r = minus(B.X, A.X), minus(B.N, A.N)
        e0 = minus(mul(N(2), h, L), mul(N(2), A.N, r))
        e1 = minus(pw(r, 2), mul(N(4), pw(h, 2), plus(B.X, mul(N(2), A.X))))
        n = s.fresh('δ')
        s.out.append('have %s : %s = %s := Eq.trans %s (Over.den_from_tangent (%s) (%s) %s)' % (
            n, ln(v), lean(e1), s.prove(V(v), e0, 'denominator'), s.typed(A), s.typed(B), hL))
        s.defs[v] = (e1, n)
        s.full.clear()
        s.inv.clear()

    def rule(s, d, both, g, f):
        """The rule of a step, its operands, its side condition and the kind of its result."""
        name = 'Over.twice_add' if both else 'Over.tangent' if len(d['ops']) == 1 else 'Over.chord'
        return name, [s.typed(o) for o in d['ops']], s.nonzero(f), 'Over'

    def depth(s, l, r):
        """The number of lines that a proof of l = r unfolds."""
        d = minus(l, r)
        U = s.reach(d, None)
        for v in sorted(U, key=lambda v: (v not in s.rel, -s.order.get(v, 0), v)):
            if v in U and not s.value(d, U - {v}, {}):
                U = s.reach(d, U - {v})
        return len(U)

    def step(s, i):
        name, terms, how = s.steps[i]
        if how.startswith('by tangent'):
            s.from_tangent(i, how.split()[2])
        s.open_den(i)
        if name is None:
            return
        d = s.dens[i]
        A, B = d['ops'][0], d['ops'][-1]
        both = B is not A and abs(terms[0][1]) == 2
        E = s.expr(d['mono'])
        if both:
            h0, r0 = minus(B.X, A.X), minus(B.N, A.N)
            h, r = s.letter(h0) or h0, s.letter(r0) or r0
            j = mul(N(4), pw(h, 3), A.N)
            k0 = plus(mul(r, E), j)
            hit = [(c, v) for c, v in s.look(s.val(k0), s.pool) if c.denominator == 1]
            k = scaled(hit[0][0], V(hit[0][1])) if hit else s.name(k0)
            fX = lambda g, W=B.X: mul(plus(mul(W, pw(E, 2)), mul(N(4), h, A.N, k)), pw(N(g), 2))
            fN = lambda g, W=B.N: mul(minus(mul(N(2), k, plus(mul(N(2), A.N, plus(k, j)), pw(E, 2))), mul(W, pw(E, 3))), pw(N(g), 3))
            g, X, Nn = s.match(fX(1), fN(1))
            X, Nn = X or s.name(fX(g)), Nn or s.name(fN(g))
        else:
            if B is A:
                L, hL = s.tangent(A)
                num = L
            else:
                num = minus(A.N, B.N)
            hit = sorted(((c.denominator, abs(c)), c, v) for c, v in s.look(s.val(num), s.pool))
            g0 = (hit[0][1] / 2).denominator if hit else 2
            half = (lambda g: scaled(hit[0][1] * g / 2, V(hit[0][2]))) if hit else (lambda g: mul(N(g // 2), num))
            t = lambda g: s.expr(s.times(d['mono'], (Fraction(g), {})))
            fX = lambda g: minus(pw(half(g), 2), mul(two(A.X) if B is A else plus(A.X, B.X), pw(t(g), 2)))
            fN = lambda g, X: minus(mul(two(half(g)), minus(mul(A.X, pw(t(g), 2)), X)), mul(A.N, pw(t(g), 3)))
            g, X, Nn = s.match(fX(g0), fN(g0, fX(g0)))
            g *= g0
            X = X or s.name(fX(g))
            Nn = Nn or s.name(fN(g, X))
        f = s.expr(s.times(s.times(s.mono(A.f), d['mono']), (Fraction(g), {})))
        n = s.fresh('o')
        rule, ops, hf, ns = s.rule(d, both, g, f)
        q = "'" * both
        named = "(f' := %s) (X%s := %s) (N%s := %s) h₂ %s" % (lean(f), q, lean(X), q, lean(Nn), ' '.join('(%s)' % o for o in ops))
        tan = None
        if both:
            # the second point's coordinates in the form that needs the fewest lines
            W = min((B.X, plus(A.X, h)), key=lambda w: s.depth(X, fX(g, w)))
            U = min((B.N, plus(A.N, r)), key=lambda w: s.depth(Nn, fN(g, w)))
            es = [minus(pw(r, 2), mul(N(4), pw(h, 2), w)) for w in (plus(W, two(A.X)), minus(mul(N(3), W), two(h)))]
            e, m = min(es, key=lambda w: s.depth(E, w)), s.fresh('ϑ')
            side = lambda first, p: '(Or.in%s %s)' % ('l' if first else 'r', p)
            s.out.append("have %s := Over.twice_letters %s\n    %s %s %s %s %s\n    %s %s %s" % (
                m, ' '.join('(%s := %s)' % (a, lean(x)) for a, x in zip(('X', 'N', 'X₁', 'N₁', "X'", "N'", 'h', 'r', 'W', 'V', 'E', 'g', 'k'),
                                                                     (A.X, A.N, B.X, B.N, X, Nn, h, r, W, U, E, N(g), k))),
                s.prove(h, h0, 'h'), s.prove(r, r0, 'r'), side(W is B.X, 'rfl'), side(U is B.N, 'rfl'), side(e is es[0], s.prove(E, e, 'E')),
                s.prove(k, k0, 'k'), s.prove(X, fX(g, W), 'X'), s.prove(Nn, fN(g, U), 'N')))
            s.out.append('have %s := %s %s %s %d %s %s\n    %s %s.1 %s.2.1 %s.2.2.1 %s.2.2.2' % (
                n, rule, named, lean(E, 3), g, lean(k, 3), hf, s.prove(f, mul(A.f, mul(E, N(g))), 'denominator'), m, m, m, m))
            vec, h1 = vadd(B.vec, A.vec, 2), n
        else:
            rule = '%s (L₂ := %s) %s %s' % (rule, lean(L), named, hL) if B is A else rule + ' ' + named
            T, M = t(g), two(half(g))
            t2, t3 = pw(T, 2), pw(T, 3)
            eX = minus(pw(M, 2), mul(N(8), A.X, t2) if B is A else mul(N(4), plus(A.X, B.X), t2))
            eN = minus(mul(M, minus(mul(A.X, t2), X)), mul(A.N, t3))
            s.out.append('have %s := %s %d %s %s %s\n    %s %s %s\n    %s %s' % (
                n, rule, g, lean(T, 3), lean(M, 3), hf, s.prove(f, mul(A.f, T), 'denominator'), s.prove(T, mul(d['den'], N(g)), 'factor'),
                s.prove(M, mul(num, N(g)), 'slope'), s.prove(mul(N(4), X), eX, 'X'), s.prove(Nn, eN, 'N')))
            dA, dB = minus(X, mul(A.X, t2)), minus(X, mul(B.X, t2))
            e = minus(mul(N(2), pw(dA, 2) if B is A else mul(dA, dB)), mul(M, Nn))
            vec, h1, tan = vadd(A.vec, B.vec), n + '.1', (lambda e=e, n=n: (e, n + '.2'))
        k = s.fresh('o')
        s.out.append('have %s : %s %s %s %s %s := %s.congr (by module) rfl rfl rfl' % (k, ns, s.term(vec), lean(f, 3), lean(X, 3), lean(Nn, 3), h1))
        s.raw.append(Mark(vec, f, X, Nn, k, tan))
        s.raw[-1].ns = ns
        s.marks[name] = s.reduced(s.raw[-1])

    def candidates(s, vec):
        return [s.signed(m, sg) for m in reversed(list(s.marks.values()) + s.raw) for sg in (1, -1) if not vadd(vec, m.vec, -sg)]

    def as_point(s, m, vec):
        return '((%s).congr (Q := %s) (by module) rfl rfl rfl)' % (s.typed(m), s.term(vec))

    def split(s, u):
        """u = v / k with a number k and a monomial v with a whole coefficient."""
        return s.expr((Fraction(u[0].numerator), u[1])), u[0].denominator

    def begun(s, vec, rep, args):
        a = [s.g.x(x) for x in args]
        for A in s.candidates(vec):
            t, k = s.split(s.times(s.mono(a[4]), s.mono(mul(A.f, A.N)), -1))
            L, hL = s.tangent(A)
            K, n2 = N(k), (pw(A.N, 2), pw(t, 2))
            if rep.name == 'begun':
                D, l, G, X, z = a
                eqs = [(mul(K, z), mul(A.f, A.N, t)), (mul(N(2), K, l), mul(L, t)), (mul(pw(K, 3), G), mul(pw(A.N, 4), pw(t, 3))),
                       (mul(pw(K, 2), minus(pw(l, 2), D)), mul(N(3), A.X, *n2)), (mul(pw(K, 2), minus(pw(l, 2), X)), mul(N(2), A.X, *n2))]
            else:
                U, n, B, G, z = a
                eqs = [(mul(K, z), mul(A.f, A.N, t)), (mul(N(4), K, n), neg(mul(L, t))), (B, pw(n, 2)),
                       (mul(pw(K, 2), plus(two(U), mul(N(4), B))), mul(N(3), A.X, *n2)), (mul(N(32), pw(K, 3), G), mul(pw(A.N, 4), pw(t, 3)))]
            return 'Over.%s h₂ %s %s %s %d %s %s\n    %s' % (rep.name, s.as_point(A, vec), hL, lean(t, 3), k, s.number(Fraction(k)), s.nonzero(z),
                                                          ' '.join(s.prove(l, r, 'state') for l, r in eqs))
        raise Fail('no step gives ' + show_vec(vec))

    def result(s, vec, rep, args):
        k, a = rep.name, [s.g.x(x) for x in args]
        if k in ('begun', 'aheadSq'):
            return s.begun(vec, rep, args)
        if k == 'overCube':
            c, w = s.mono(a[2])
            r = next(r for r in sorted(CONST.values(), key=abs) if r ** 3 == c)
            f = s.expr((r, {v: e // 3 for v, e in w.items()}))
            hit = s.look(s.val(a[0]) * pow(s.val(f), -1, P) % P, s.pool)
            X, Nn, L2 = scaled(hit[0][0], V(hit[0][1])), a[1], None
        else:
            f, X, Nn, L2 = s.convert(rep, args)
        for A in s.candidates(vec):
            try:
                t, c = s.split(s.times(s.mono(f), s.mono(A.f), -1))
            except Fail:
                continue
            if s.val(mul(X, N(c**2))) != s.val(mul(A.X, pw(t, 2))) or s.val(mul(Nn, N(c**3))) != s.val(mul(A.N, pw(t, 3))):
                continue
            if c == 1:
                r = A if (f, X, Nn) == (A.f, A.X, A.N) else s.lifted(A, f, X, Nn)
            else:
                r = s.unlifted(A if t == N(1) else s.lifted(A, mul(A.f, t)), c, f, X, Nn)
            o, tan = s.as_point(r, vec), L2 and s.tangent_is(r, L2)
            pre = {'affN': '', 'jacN': '', 'xnzz': '', 'overCube': '', 'jac3L': ' h₂ h₃'}.get(k, ' h₂')
            post = []
            if k[0] == 'j':
                post = [s.nonzero(s.witness(rep, args))]
            elif k[0] == 'x':
                post = [s.nonzero(f), s.prove(a[2], pw(f, 2), 'square'), s.prove(a[3], pw(f, 3), 'cube')]
            elif k == 'overCube':
                post = [s.nonzero(f), s.prove(a[0], mul(X, f), 'X'), s.prove(a[2], pw(f, 3), 'cube')]
            return 'Over.%s%s %s %s' % (k, pre, o, ' '.join(post + ([tan] if tan else [])))
        raise Fail('no step gives %s as it is claimed' % show_vec(vec))

    # ---- the whole proof
    def setup(s, points):
        g, f = s.g, s.f
        pat = [ln(v) for v in g.inner] + ['ε_' + ln(l['var']) for l in g.real]
        s.out += ['refine lines ε ?_', 'intro ' + ' '.join(pat)]
        for l in g.hidden:
            s.out.append('obtain ⟨%s, ε_%s⟩ : ∃ τ, τ = %s := ⟨_, rfl⟩' % (ln(l['var']), ln(l['var']), lean(g.x(l['expr']))))
        s.roots, late = {}, []
        for p, rep, args in (f.points if points else []):
            if rep.name[0] == 'x':
                z = s.roots[p] = V('z_' + ln(p))
                s.out.append('obtain ⟨%s, ρ₂_%s, ρ₃_%s, π_%s⟩ := π_%s.over' % ((z[1],) + (ln(p),) * 4))
                for e, k in ((args[2], 2), (args[3], 3)):
                    s.defs[e[1]], s.order[e[1]] = (pw(z, k), 'ρ%s_%s' % ('₂₃'[k - 2], ln(p))), -100 - len(s.order)
        for i, (l, r, v) in enumerate(f.where if points else []):
            l, r = g.x(l), g.x(r)
            if r == N(1) and l[0] == '*' and l[1][1:] == [V(v)]:
                s.out.append('have ω%d : %s * %s = 1 := (mul_comm _ _).trans ω_%d' % (i, ln(v), lean(l[1][0]), i))
                s.rel[v] = (l[1][0], 'ω%d' % i, True)
            elif l == V(v):
                s.defs[v], s.order[v] = (r, 'ω_%d' % i), i - len(f.where)
            elif r[0] == 'v' and r[1] in s.defs:     # a product that a line of the program multiplies out
                late.append((l, i) + s.defs[r[1]])
            else:       # solved for a variable of the right side with the coefficient 1 or -1
                q = poly(minus(l, r))
                u = next((u for u in variables(r) if (linear_in(q, u) or [0])[0] in ({(): 1}, {(): -1}) and u not in s.defs), None)
                if u is None:
                    raise Fail('where: cannot solve %s = %s' % (show(l), show(r)))
                c = linear_in(q, u)[0][()]
                e = minus(V(u), minus(l, r)) if c == 1 else plus(V(u), minus(l, r))
                e = gen_lean.poly_expr(poly(e))
                s.out.append('have ω%d : %s = %s := by linear_combination (%d) * ω_%d' % (i, ln(u), lean(e), c, i))
                s.defs[u], s.order[u] = (e, 'ω%d' % i), i - len(f.where)
        for i, l in enumerate(f.lines, 1):
            if l['kind'] not in ('line', 'ghost'):
                raise Fail('no lines of the kind ' + l['kind'])
            s.order[l['var']], s.defs[l['var']] = i, (g.x(l['expr']), 'ε_' + ln(l['var']))
        for l, i, e, h in late:
            v = next(x['var'] for x in f.lines if poly(x['expr']) == poly(l))
            s.out.append('have δ_%s : %s = %s := by linear_combination ε_%s + ω_%d + %s' % (ln(v), ln(v), lean(e), ln(v), i, h))
            s.defs[v] = (e, 'δ_' + ln(v))
        names = [v for v in f.ins + f.ghosts() if v not in g.A and v not in s.rel] + [z[1] for z in s.roots.values()]
        s.pool = names + [l['var'] for l in f.lines]
        for v in sorted(s.pool, key=lambda v: s.order.get(v, -1000)):
            if v not in s.defs or s.defs[v][0][0] in '+-':
                s.mono(V(v))
            if v in s.defs and 'half' in variables(s.defs[v][0]) and s.squares(s.defs[v][0]):
                u = s.mono(V(v))        # a product made by a square and a halving is from here on a product
                if v not in u[1] and u[0].denominator == 1:
                    m = s.expr(u)
                    s.out.append('have δ_%s : %s = %s := %s' % (ln(v), ln(v), lean(m), s.prove(V(v), m, 'product')))
                    s.defs[v] = (m, 'δ_' + ln(v))

    def product(s, e, name):
        u = s.mono(e)
        m = s.expr(u)
        s.out.append('have %s : %s = %s := %s' % (name, lean(e), lean(m), s.prove(e, m, 'product')))
        return u

    def run(s, script, hidden):
        s.chain(script, [c for c in s.f.cases if c['conds'] == 'exceptional'])
        return s.finish()

    def chain(s, script, zs):
        g, f = s.g, s.f
        s.setup(True)
        s.zero = g.x(zs[0]['concl'][0][1]) if zs else None
        if zs:
            s.zmono = s.product(s.zero, 'μ₀')
            s.zexpr = s.expr(s.zmono)
        s.marks = {}
        for p, rep, args in f.points:
            k = rep.name
            fr, X, Nn, L2 = s.convert(rep, args, s.roots.get(p))
            h = 'π_' + ln(p) + ('' if k[0] == 'x' else '.over') if k != 'aheadSq' else '(π_%s.over h₂)' % ln(p)
            if k[:3] != 'aff':
                s.learn(s.roots.get(p) or s.witness(rep, args), h + ('.2.1' if L2 else '.2'))
            vec, hyp = {p: {'begun': -2, 'aheadSq': 2}.get(k, 1)}, h + ('' if k[:3] == 'aff' else '.1')
            if vec[p] != 1:
                hyp = '(%s.congr (Q := %s) (by module) rfl rfl rfl)' % (hyp, s.term(vec))
            s.marks[p] = Mark(vec, fr, X, Nn, hyp, (lambda L2=L2, h=h: (L2, h + '.2.2')) if L2 else None)
        for i, z in enumerate(f.nonzero):
            s.learn(g.x(z), 'ν_%d' % i)
        s.steps = []
        for k, text, line, _ in script:
            if k == 'begin':
                s.steps.append((None, [(text, 2)], ''))
                continue
            name, _, comb = text.partition('=')
            comb, by, how = comb.partition(' by ')
            terms = sorted([(m[0][0], int(c)) for m, c in poly(parse_expr(comb)).items()], key=lambda t: -abs(t[1]))
            s.steps.append((name.strip(), terms, (by + how).strip()))
        for i, st in enumerate(s.steps):
            try:
                s.step(i)
            except Fail as e:
                raise Fail('step %s: %s' % (st[0], e))

    def finish(s):
        g, f = s.g, s.f
        ts = [s.result(v, r, args) for v, _, r, args in f.results]
        ts += [s.prove(g.x(l), g.x(r), 'claim') if op == '=' else s.nonzero(g.x(l)) for op, l, r in f.claims]
        res = '⟨%s⟩' % ',\n    '.join(ts) if len(ts) > 1 else ts[0]
        if s.zero is None:
            s.out.append('exact ' + res)
            return s.out
        xs = []
        for cl in f.unless:
            u = vadd(cl[0][1], cl[0][2], -1)
            hit = [(multiple(c, u), t, h) for c, t, h in s.oks if multiple(c, u) is not None]
            if not hit:
                raise Fail('%s = O is no case of a step' % show_vec(u))
            m, t, h = hit[0]
            xs.append('fun ζ => %s %s' % (h, s.group(lambda n: (named(cl[0][1], n), named(cl[0][2], n)), lambda n: (t(n), '0'), m)))
        s.out.append('exact ⟨%s, %s,\n    %s⟩' % (s.nonzero(s.zero), '⟨%s⟩' % ',\n    '.join(xs) if len(xs) > 1 else xs[0], res))
        return s.out

    def identity(s, conds, claims):
        """The conditions define inputs; every value that becomes 0 is shown to be 0, line by line."""
        s.setup(False)
        for i, (l, r, v) in enumerate(conds):
            if l != V(v):
                raise Fail('identity: not solved for ' + v)
            s.defs[v], s.order[v] = (s.g.x(r), 'χ_%d' % i), i - len(conds)
        s.full.clear()
        goals = [minus(s.g.x(l), s.g.x(r)) for _, l, r in claims]
        wanted = set().union(*[s.reach(e, None) for e in goals])
        for l in s.f.lines:
            v = l['var']
            if v in wanted and not s.val(V(v)):
                s.out.append('have θ_%s : %s = 0 := %s' % (ln(v), ln(v), s.prove(V(v), N(0), 'zero')))
                s.defs[v] = (N(0), 'θ_' + ln(v))
        ts = [s.prove(s.g.x(l), s.g.x(r), 'identity') for _, l, r in claims]
        s.out.append('exact ' + ('⟨%s⟩' % ', '.join(ts) if len(ts) > 1 else ts[0]))
        return s.out

    def cube(s, u, w):
        s.setup(True)
        s.product(u, 'μ₂')
        s.product(w, 'μ₃')
        s.out.append('rw [μ₂, μ₃]; kring')
        return s.out


class LaneGen(Gen):
    def attempt(self, name, go, hv, cls=Lanes):
        fr, err = cls(self), None
        try:
            body = go(fr)
            text = '\n'.join(body)
            body = ["obtain ⟨%s, ε_%s⟩ := exists_inv' h%s" % (h, h, k) for h, k in (('half', '₂'),) if h in text and h not in hv] + body
        except Fail as e:
            err, body = str(e), ['sorry -- ' + str(e)]
        self.thms.append((name, err))
        return '\n'.join('  ' + x for x in body)

    def theorem(self, name, doc, results, claims, hyps, points, setup, scripts, extra=()):
        f = self.f
        wrap = lambda d: '\n'.join(textwrap.wrap(d, 100, break_on_hyphens=False))
        big = 'set_option maxHeartbeats 4000000 in\n'
        case = None if name == 'correct' else f.cases[int(name[4:]) - 1]
        if case and case['kind'] == 'identity':
            b, hv = self.binders(False, extra, [y for c in claims for y in c[1:]])
            body = self.attempt(name, lambda fr: fr.identity(case['conds'], claims), hv)
            if self.thms[-1][1] is None:
                return big + '/-- %s -/\ntheorem %s %s :\n    %s := by\n%s\n\n' % (wrap(doc), name, '\n    '.join(b + hyps), ' ∧ '.join(self.conj([], claims)), body)
            self.thms.pop()
        if case and case['kind'] != 'identity' and case['conds'] != 'exceptional' and not case['proof']:
            from lane_cases import Cases
            b, hv = self.binders(True, extra, [a for r in results for a in r[3]] + [y for c in claims for y in c[1:]])
            body = self.attempt(name, lambda fr: fr.case(f.proof[0][3], case['conds'], results, claims), hv, Cases)
            return big + '/-- %s -/\ntheorem %s %s :\n    %s := by\n%s\n\n' % (
                wrap(doc), name, '\n    '.join(b + hyps), ' ∧ '.join(self.conj(results, claims)), body)
        if case and case['conds'] != 'exceptional':
            return super().theorem(name, doc, results, claims, hyps, points, setup, [s for s in scripts if s is not f.proof], extra)
        used = [a for r in f.results for a in r[3]] + [y for c in f.claims for y in c[1:]]
        b, hv = self.binders(True, (), used)
        names = ' '.join(w for x in b for w in ([x[1:].split(' :')[0]] if x[0] == '(' else []) if w != 'h₂')
        k = len(f.unless)
        xi = '⟨%s⟩' % ', '.join('ξ_%d' % i for i in range(k)) if k > 1 else 'ξ_0' if k else 'trivial'
        if not case:
            concl = ' ∧\n    '.join(self.conj(results, claims))
            body = self.attempt(name, lambda fr: fr.run(f.proof[0][3], []), hv)
            none = ' ∧ '.join(llit(cl[0], True) for cl in f.unless) or 'True'
            z = [c for c in f.cases if c['conds'] == 'exceptional']
            z = lean(self.x(z[0]['concl'][0][1])) + ' ≠ 0' if z else None
            text = big + '/-- %s -/\ntheorem core %s\n    (Θ : %s) :\n    %s := by\n%s\n\n' % (
                'If %s or no exceptional case occurs, then both hold and the results are right.' % z if z else 'The steps.',
                '\n    '.join(b), '%s ∨ (%s)' % (z, none) if z else none, '%s ∧ (%s) ∧\n    (%s)' % (z, none, concl) if z else concl, body)
            pf = '(core h₂ h₃ %s (Or.inr %s)).2.2' % (names, xi) if z else 'core h₂ h₃ %s %s' % (names, xi)
            return text + '/-- %s -/\ntheorem correct %s :\n    %s :=\n  %s\n\n' % (wrap(doc), '\n    '.join(b + hyps), concl, pf)
        if len(claims) > 2 or results:
            raise FormatError('%s: "case exceptional" states that a product is 0, or a square and the cube that goes with it' % f.id)
        u, text = self.x(claims[0][1]), ''
        pf = ['have η₀ : %s = 0 := by' % lean(u), '  by_contra η', '  obtain ⟨-, %s, -⟩ := core h₂ h₃ %s (Or.inl η)' % (xi, names)]
        pf += ['  rcases χ with %s' % ' | '.join('χ' for _ in range(k))] + ['  · exact ξ_%d χ' % i for i in range(k)] if k > 1 else ['  exact ξ_0 χ']
        if len(claims) == 2:
            w = self.x(claims[1][1])
            text = big + '/-- The two powers of the denominator belong together in every case. -/\ntheorem cube %s :\n    %s = %s := by\n%s\n\n' % (
                '\n    '.join(b), lean(pw(w, 2)), lean(pw(u, 3)), self.attempt('cube', lambda fr: fr.cube(u, w), hv))
            pf.append('exact ⟨η₀, pow_eq_zero_iff two_ne_zero |>.1 (by rw [cube h₂ h₃ %s, η₀] <;> kring)⟩' % names)
        else:
            pf.append('exact η₀')
        self.thms.append((name, None))
        return text + '/-- %s -/\ntheorem %s %s :\n    %s := by\n%s\n\n' % (
            wrap(doc), name, '\n    '.join(b + hyps), ' ∧ '.join(self.conj(results, claims)), '\n'.join('  ' + x for x in pf))

    def text(self):
        t = super().text().replace('import ', 'import NistP.Formulas.OverAny\nimport ', 1)
        if 'unnecessarySeqFocus' not in t:
            t = t.replace('set_option maxRecDepth', 'set_option linter.unnecessarySeqFocus false\nset_option maxRecDepth', 1)
        return t.replace('tools/gen_lean.py', 'tools/gen_lanes.py')


def main(args):
    out = OUT
    if args[:1] == ['-o']:
        out, args = args[1], args[2:]
    reps, bad = load_reps(), 0
    for path in catalogue(args):
        f = parse_formula(path, reps)
        if not (f.proof and f.proof[0][0] == 'chain'):
            continue
        g = LaneGen(f)
        write(os.path.join(out, *module(f).split('.')) + '.lean', g.text())
        errs = [(n, e) for n, e in g.thms if e]
        bad += bool(errs)
        print('%-5s %s%s' % ('open' if errs else 'ok', module(f), ''.join('\n      %s: %s' % e for e in errs)), flush=True)
    return bad > 0


if __name__ == '__main__':
    sys.setrecursionlimit(20000)
    sys.exit(main(sys.argv[1:]))
