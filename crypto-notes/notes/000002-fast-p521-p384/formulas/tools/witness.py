"""Inputs over the rationals at which a formula is right, or wrong, in a case of excluding (see ../FORMAT.md)."""
from formula import *


def value(e, E):
    return Fraction(poly(e, {v: {(): E[v]} if E[v] else {} for v in variables(e)}).get((), 0))


def slope(P, Q, a):
    return (3 * P[0]**2 + a) / (2 * P[1]) if P[0] == Q[0] else (P[1] - Q[1]) / (P[0] - Q[0])


def add(P, Q, a):
    if P is None or Q is None:
        return P or Q
    if P[0] == Q[0] and P[1] + Q[1] == 0:
        return None
    l = slope(P, Q, a)
    x = l * l - P[0] - Q[0]
    return (x, l * (P[0] - x) - P[1])


class Run:
    """The values E of all variables and the points at of one witness, made to meet the case cl if it does not."""
    def __init__(self, f, text, cl):
        self.f, self.E, self.at = f, {'half': Fraction(1, 2), 'third': Fraction(1, 3)}, {}
        E, at, names = self.E, self.at, [p[0] for p in f.points]
        for part in split_top(text):
            *vs, r = [x.strip() for x in part.split('=')]
            xs = [Fraction(x.strip()) for x in r.strip('()').split(',')]
            for v in vs:
                if v not in names + f.ins + f.ghosts() + ['a', 'b'] + [l['var'] for l in f.lines if l['kind'] in ('sqrt', 'given')]:
                    raise FormatError('witness: %s is no input' % v)
                if (v in names) != (len(xs) == 2):
                    raise FormatError('witness: a point takes a pair, a variable a number: ' + part)
                (at if v in names else E)[v] = tuple(xs) if v in names else xs[0]
        if f.curve_a and E.setdefault('a', value(f.curve_a, E)) != value(f.curve_a, E):
            raise FormatError('witness: the curve fixes a: ' + text)
        a, b = E['a'], E['b']
        if set(at) != set(names) or any(y * y != x**3 + a * x + b for x, y in at.values()) or 4 * a**3 + 27 * b * b == 0:
            raise FormatError('witness: a point is missing or not on the curve: ' + text)
        v = vadd(cl[0][1], cl[0][2], -1)
        last = list(v)[-1]
        self.moved = not self.holds(cl) and len(cl) == 1 and cl[0][0] == '=' and len(v) > 1 and abs(v[last]) == 1
        if self.moved:
            at[last] = self.point({p: -k * v[last] for p, k in v.items() if p != last}) or at[last]
        eqs = [w[:2] for w in f.where]
        for p, rep, args in f.points:
            m = dict(zip(rep.coords, args), x=('v', p + '.x'), y=('v', p + '.y'))
            E[p + '.x'], E[p + '.y'] = at[p]
            eqs += [(subst(l, m), subst(r, m)) for l, r, _ in rep.fin.eqs]
        again = True
        while again:        # an equation with one unknown, in which it is linear, gives its value
            again = False
            for l, r in eqs:
                q = poly(('-', l, r), {u: {(): x} if x else {} for u, x in E.items()})
                us = {u for m in q for u, _ in m}
                s = len(us) == 1 and linear_in(q, min(us))
                if s:
                    E[min(us)], again = -Fraction(s[1].get((), 0)) / s[0][()], True
        open_ = [u for u in f.ins + f.ghosts() if u not in E]
        if open_:
            raise FormatError('witness: no value for %s: %s' % (' '.join(open_), text))
        if any(value(('-', l, r), E) for l, r in eqs) or not all(value(z, E) for z in f.nonzero) or not all(
                self.rep({p: 1}, r, args) is None for p, r, args in f.points):
            raise FormatError('witness: the hypotheses do not hold: ' + text)
        for l in f.lines:
            u, k = l['var'], l['kind']
            if k in ('sqrt', 'given'):
                x, y = l['expr'] if k == 'given' else (('^', ('v', u), 2), l['expr'])
                if u not in E or value(('-', x, y), E):
                    raise FormatError('witness: no fitting value for ' + u)
                continue
            t = value(l['expr'], E)
            E[u] = (1 / t if t else t) if k == 'inv' else Fraction(t == 0) if k == 'iszero' else t

    def point(self, v):
        S, a = None, self.E['a']
        for p, k in v.items():
            for _ in range(abs(k)):
                S = add(S, (self.at[p][0], self.at[p][1] * (1 if k > 0 else -1)), a)
        return S

    def holds(self, cl):
        return all((self.point(vadd(l, r, -1)) is None) == (op == '=') for op, l, r in cl)

    def rep(self, vec, rep, args):
        """None if the arguments represent the point; else 'O', or the place of a condition that fails."""
        P = self.point(vec)
        if rep.inf:
            raise FormatError('witness: coordinates with a point at infinity are not provided for')
        if P is None:
            return 'O'
        L = dict(zip(rep.coords, [value(x, self.E) for x in args]), a=self.E['a'], b=self.E['b'], x=P[0], y=P[1])
        tests = [value(z, L) != 0 for z in rep.fin.nonzero] + [value(('-', l, r), L) == 0 for l, r, _ in rep.fin.eqs]
        return None if all(tests) else tests.index(False)

    def wrong(self):
        """The first statement that fails, as (its place, why), or None."""
        r = [self.rep(v, rep, args) for v, _, rep, args in self.f.results]
        r += [None if (value(('-', l, x), self.E) == 0) == (op == '=') else 'claim' for op, l, x in self.f.claims]
        return next(((i, w) for i, w in enumerate(r) if w is not None), None)


def witnesses(f):
    """For each case of excluding: (its place, a run that is right, a run that is wrong in this case alone)."""
    out, used = [], set()
    if bool(f.exactly) != ('excluding' in f.kinds):
        raise FormatError('excluding and exactly go together')
    for i in [i for i, k in enumerate(f.kinds) if k == 'excluding']:
        found = {}
        for kind, text, line in f.witnesses:
            w = Run(f, text, f.unless[i])
            if (w.wrong() is None) != (kind == 'right'):
                if w.moved:
                    continue
                raise FormatError('line %d: the result is not %s' % (line, kind))
            met = [j for j, cl in enumerate(f.unless) if w.holds(cl)]
            if i in met and (kind == 'right') != all((value(('-', l, r), w.E) == 0) == (op == '=') for op, l, r in f.exactly[0]):
                raise FormatError('line %d: exactly fails here' % line)
            if i in met and (kind == 'right' or met == [i]) and kind not in found:
                found[kind] = w
                used.add(line)
        if len(found) < 2:
            raise FormatError('excluding needs a witness that is right and one that is wrong in this case alone: ' +
                              ' and '.join('%s %s %s' % (show_vec(l), op, show_vec(r)) for op, l, r in f.unless[i]))
        out.append((i, found['right'], found['wrong']))
    if used != {w[2] for w in f.witnesses}:
        raise FormatError('a witness serves no case')
    return out
