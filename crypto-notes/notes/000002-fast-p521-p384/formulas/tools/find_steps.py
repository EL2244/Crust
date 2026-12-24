#!/usr/bin/env python3
"""find_steps.py [-w] FILE | ID ..: finds the steps at a common scale of a program and prints them, or (-w) writes them into
the file as its proof block (see ../FORMAT.md, "Proofs over frames"). Standard library only.

The program is run twice on random points. If two values X and N are x f^2 and 2 y f^3 for a point (x, y), up to
small factors, then X^3 / N^2 changes from one run to the other as x^3 / y^2 does, whatever f is. So sums of points
known so far are looked up among all pairs of values, ghost lines included. Sums of three points in one step are
looked for when sums of two do not suffice. A result that no step reaches is named, the file is left as it is and the exit status is 1. Nothing here has to be trusted: Lean checks the steps."""
import itertools
import check
from gen_common import *

inv = lambda x: pow(x, -1, P)
CONST = {fmod(c): c for c in (s * Fraction(2)**i * Fraction(3)**j for s in (1, -1) for i in range(-40, 41) for j in range(-20, 21))}
freeze = lambda v: tuple(sorted(v.items()))


class Finder:
    def __init__(z, f):
        z.f, z.g = f, FrameGen(f)
        s = z.s = Frames(z.g)
        s.open()
        rng, ch, z.runs = random.Random(2), check.Checker(f, random.Random(3)), []
        while len(z.runs) < 2:
            E = ch.params(P)
            a, b, pts = ch.a(E, P) if ch.a else rng.randrange(P), rng.randrange(P), []
            while len(pts) < len(f.points):
                x = rng.randrange(P)
                pts += [(x, y) for y in check.sqrts(x**3 + a * x + b, P)[:1]]
            ch.fill(pts, a, b, P, E)
            E = dict(ch.run(E, P)[0], half=inv(2), third=inv(3))
            z.runs.append((E, a, dict(zip(ch.pts, pts))))
        z.ratios = {}

    def at(z, e, k):
        return z.s.value(e, None, z.runs[k][0])

    def ratio(z, e):
        return z.at(e, 0) * inv(z.at(e, 1)) % P

    def mratio(z, m):
        r = 1
        for a, k in m.items():
            if a not in z.ratios:
                z.ratios[a] = z.ratio(V(a))
            r = r * pow(z.ratios[a], k, P) % P
        return r

    def mval(z, u):
        r = fmod(u[0])
        for a, k in u[1].items():
            r = r * pow(z.s.val(V(a)), k, P) % P
        return r

    def fits(z, u):
        try:
            return z.s.expr(u, dry=True)
        except Fail:
            return None

    def text(z, c, e):
        t = show(e, 3 if c == 1 else 1)
        if c == 1:
            return t if e[0] != '^' else '(%s)' % t
        k = '' if abs(c.numerator) == 1 else '%d ' % abs(c.numerator)
        return '(%s%s%s%s)' % ('-' if c < 0 else '', k, t, ' / %d' % c.denominator if c.denominator > 1 else '')

    def frame_text(z, u):
        s = z.s
        for v in sorted(s.defs, key=s.order.get):
            if v[0] != 'κ' and s.mono(V(v))[0] and s.mono(V(v))[1] == u[1] and (u[0] / s.mono(V(v))[0]).denominator == 1:
                return z.text(u[0] / s.mono(V(v))[0], V(v))
        c, m, extra = z.fits(u)
        c = c / 2 ** extra.pop('half', 0) / 3 ** extra.pop('third', 0)
        full = lambda e: subst(e, {v: full(s.defs[v][0]) for v in variables(e) if v[0] == 'κ'})
        fs = [pw(full(V(a)), k) for a, k in list(m.items()) + list(extra.items())]
        if not fs:
            return str(c)
        return z.text(c, fs[0] if len(fs) == 1 else ('*', fs))

    def points(z, three):
        """All sums that some pair of values stands for: {vector: (points, pairs)}, and the ways to make them."""
        f = z.f
        ghosts = set(f.ghosts())
        vs = [V(v) for v in f.ins + [l['var'] for l in f.lines] if v not in ghosts and v not in z.g.A and z.at(V(v), 0) and z.at(V(v), 1)]
        r = [(e, z.ratio(e)) for e in vs]
        r = [(e, x) for e, x in r if x != 1]
        cubes, squares, pairs = [(e, pow(x, 3, P)) for e, x in r], [(e, pow(x, -2, P)) for e, x in r], {}
        for X, c in cubes:
            for Nn, q in squares:
                pairs.setdefault(c * q % P, []).append((X, Nn))
        wanted = {freeze(v) for v, *_ in f.results} | {freeze(vadd({}, v, -1)) for v, *_ in f.results}
        key = lambda S: pow(S[0][0] * inv(S[1][0]), 3, P) * pow(S[0][1] * inv(S[1][1]), -2, P) % P
        known, ways = {}, {}
        todo = [({p: 1}, [z.runs[k][2][p] for k in (0, 1)]) for p, *_ in f.points]
        add = lambda A, B: [check.add(A[k], B[k], z.runs[k][1], P) for k in (0, 1)]
        minus = lambda A: [(x, -y % P) for x, y in A]
        seen = {freeze(v) for v, _ in todo}
        while todo:
            va, A = todo.pop(0)
            known[freeze(va)] = (va, A, pairs.get(key(A), []), add(A, A))
            A2 = known[freeze(va)][3]
            cand, K = [((2, va), A2)], list(known.values())
            for i, (vb, B, _, B2) in enumerate(K):
                if vb is not va:
                    for sg, C in ((1, B), (-1, minus(B))):
                        D = add(A, C)
                        cand += [((1, va), (sg, vb), D), ((2, va), (sg, vb), add(A2, C))]
                        if three and None not in D:
                            cand += [((1, va), (sg, vb), (k, vc), add(D, E)) for vc, E0, *_ in K[:i] for k, E in ((1, E0), (-1, minus(E0)))]
                    cand += [((2, vb), (sg, va), add(B2, C)) for sg, C in ((1, A), (-1, minus(A)))]
            for *ts, S in cand:
                v = {}
                for k, w in ts:
                    v = vadd(v, w, k)
                if None in S or not v or not all(S[0] + S[1]):
                    continue
                sg = 1
                if freeze(vadd({}, v, -1)) in seen:
                    v, sg = vadd({}, v, -1), -1
                if freeze(v) not in seen:
                    if key(S) not in pairs and freeze(v) not in wanted:
                        continue
                    seen.add(freeze(v))
                    todo.append((v, S))
                ways.setdefault(freeze(v), []).append([(sg * k, freeze(w)) for k, w in ts])
        return known, ways

    def table(z):
        s, T = z.s, {1: {}}
        for v in list(z.f.ins) + list(s.defs):
            if v not in z.g.A:
                m = s.mono(V(v))[1]
                for k in (1, 2, 3):
                    if all(e % k == 0 for e in m.values()):
                        w = {a: e // k for a, e in m.items()}
                        T.setdefault(z.mratio(w), w)
        return T

    def find_frame(z, S, X, Nn, marks, T):
        rho = z.ratio(Nn) * inv(z.ratio(X)) * S[0][0] * inv(S[1][0]) * S[1][1] * inv(S[0][1]) % P
        for r, m in z.frames.items():
            t = T.get(rho * inv(r) % P)
            if t is not None:
                return vadd(m, t)
        for r, m in z.frames.items():
            q = rho * inv(r) % P
            for a in z.sums:
                t = T.get(q * z.sums[a] % P)
                if t is not None:
                    return vadd(vadd(m, t), {a: 1})
        return None

    def common(z, A, B):
        s = z.s
        (c, u), (d, v) = A['u'], B['u']
        w = {a: max(u.get(a, 0), v.get(a, 0)) for a in set(u) | set(v)}
        w = {a: k for a, k in w.items() if k}
        fc = A['u'] if w == u and (c / d).denominator == 1 else B['u'] if w == v and (d / c).denominator == 1 else (c * d, w)
        ts = [s.times(fc, m['u'], -1) for m in (A, B)]
        return (fc, [z.mval(t) for t in ts]) if all(z.fits(t) for t in ts) else (None, None)

    def den(z, x, fc, k, marks):
        s = z.s
        if x in s.byval:
            return s.byval[x][1], {s.byval[x][0]: 1}
        for m in marks:
            q = s.times(fc, m['u'], -1)[1]
            if q and all(e > 0 for e in q.values()):
                y = x * pow(z.mval((Fraction(1), q)), -k, P) % P
                if y in s.byval:
                    return s.times((s.byval[y][1], {s.byval[y][0]: 1}), (Fraction(1), q), k)
        return None

    def derive(z, m, ways, by, marks):
        """How the mark m follows from those that stand: (terms, value of the tangent) or None."""
        s = z.s
        X, Nn, f = m['x'], m['n'], z.mval(m['u'])
        for A in reversed(by.get(m['v'], [])):
            u = s.times(m['u'], A['u'], -1)
            t = z.mval(u)
            for sg in (1, -1):
                if m['sg'] * A['sg'] == sg and (X, Nn) == (A['x'] * t * t % P, sg * A['n'] * t**3 % P) and z.fits(u):
                    return [(sg, A)], A['tv'] and A['tv'] * t**4 % P
        for way in ways.get(m['v'], []):
            if not all(by.get(w) for _, w in way):
                continue
            if len(way) == 3:
                d = z.parabola(m, way, by, marks)
                if d:
                    return d, None
                continue
            for A in reversed(by[way[0][1]]):
                ka = way[0][0] * m['sg'] * A['sg']
                sa = 1 if ka > 0 else -1
                if len(way) == 1:
                    u = s.times(m['u'], A['u'], -1)
                    t = z.mval(u)
                    g = t * inv(sa * A['n']) % P
                    for L in filter(None, (A['tv'], 2 * (3 * A['x']**2 + z.a * z.mval(A['u'])**4) % P)):
                        M = L * g % P
                        if (4 * X - M * M + 8 * A['x'] * t * t) % P == 0 and (Nn - M * (A['x'] * t * t - X) + sa * A['n'] * t**3) % P == 0 \
                                and z.fits(u) and z.fits(s.times(u, A['nm'], -1)):
                            return [(ka, A)], (2 * (X - A['x'] * t * t)**2 - M * Nn) % P
                    continue
                true = True
                for B in reversed(by[way[1][1]]):
                    kb = way[1][0] * m['sg'] * B['sg']
                    fc, ts = z.common(A, B)
                    if not fc:
                        continue
                    xa, na, xb, nb = A['x'] * ts[0]**2 % P, sa * A['n'] * ts[0]**3 % P, B['x'] * ts[1]**2 % P, kb * B['n'] * ts[1]**3 % P
                    u = s.times(m['u'], fc, -1)
                    t, tv = z.mval(u), None
                    if abs(ka) == 1:
                        d = (xa - xb) % P
                        M = (na - nb) * t * inv(d) % P
                        true = (4 * X - M * M + 4 * (xa + xb) * t * t) % P == 0 and (Nn - M * (xa * t * t - X) + na * t**3) % P == 0
                        tv = (2 * (X - xa * t * t) * (X - xb * t * t) - M * Nn) % P
                    else:
                        h, r = xb - xa, nb - na
                        d = (r * r - 4 * h * h * (xb + 2 * xa)) % P
                        g, j = t * inv(d), 4 * h**3 * na
                        k = r * d + j
                        true = (X - (xb * d * d + 4 * h * na * k) * g * g) % P == 0 and (Nn - (2 * k * (2 * na * (k + j) + d * d) - nb * d**3) * g**3) % P == 0
                    if not true:
                        break
                    dm = z.fits(u) and z.den(d, fc, 2 if abs(ka) == 1 else 6, marks)
                    if dm and z.fits(s.times(u, dm, -1)):
                        return [(ka, A), (kb, B)], tv
                if not true:
                    break
        return None

    def parabola(z, m, way, by, marks):
        """Three marks whose sum is m, if the frame of m is theirs times the denominator of the rule."""
        s = z.s
        for ms in itertools.product(*(reversed(by[w]) for _, w in way)):
            fc = z.common(*ms[:2])[0]
            fc = fc and z.common(dict(u=fc), ms[2])[0]
            if not fc:
                continue
            ks = [k * m['sg'] * A['sg'] for (k, _), A in zip(way, ms)]
            ts = [z.mval(s.times(fc, A['u'], -1)) for A in ms]
            (xa, na), (xb, nb), (xc, nc) = ((A['x'] * t * t, k * A['n'] * t**3) for A, k, t in zip(ms, ks, ts))
            u = s.times(m['u'], fc, -1)
            dm = z.fits(u) and z.den(((na - nb) * (xa - xc) - (na - nc) * (xa - xb)) % P, fc, 5, marks)
            if dm and z.fits(s.times(u, dm, -1)):
                return list(zip(ks, ms))

    def steps(z, three=False):
        s, f = z.s, z.f
        z.a = s.val(z.g.x(V('a')))
        known, ways = z.points(three)
        T = z.table()
        z.sums = {a: inv(z.mratio({a: 1})) for a in {a for a, _ in s.byval.values()}}
        mark = lambda v, sg, u, X, Nn, **k: dict(v=v, sg=sg, u=u, x=s.val(X), n=s.val(Nn), nm=s.mono(Nn), tv=None, **k)
        marks = [dict(mark(freeze(m.vec), 1, s.mono(m.f), m.X, m.N, name=p, terms=[]), tv=m.tv) for p, m in s.marks.items()]
        z.frames = {1: {}}
        z.frames.update({z.mratio(m['u'][1]): m['u'][1] for m in marks})
        pos = lambda *es: max(s.order.get(v, -1e9) for e in es for v in variables(e))
        cand = sorted([(pos(X, Nn), v, X, Nn) for v, (_, S, prs, _) in known.items() for X, Nn in prs], key=lambda c: c[0])
        goals = []
        for v, _, rep, args in f.results:
            fr, X, Nn, L = s.convert(rep, args)
            sg = 1 if freeze(v) in known else -1
            text = '%s %s' % (rep.name, ' '.join(show(a, 3) for a in args))
            goals.append(mark(freeze(vadd({}, v, sg)), sg, s.mono(fr), X, Nn, text=text, pos=pos(X, Nn)))
        by = {}
        for m in marks:
            by.setdefault(m['v'], []).append(m)
        made, again = {}, True
        while again:
            again, later = False, []
            for c in sorted(cand + [(m['pos'] + .5, m) for m in goals if 'terms' not in m], key=lambda c: c[0]):
                if len(c) == 2:
                    m = c[1]
                else:
                    _, v, X, Nn = c
                    if (X, Nn) not in made:
                        S = known[v][1]
                        w = z.find_frame(S, X, Nn, marks, T)
                        if w is None or not z.fits((Fraction(1), w)):
                            later.append(c)
                            continue
                        f0 = math.prod(pow(z.at(V(a), 0), k, P) for a, k in w.items()) % P
                        cX, cN = CONST.get(S[0][0] * f0**2 * inv(z.at(X, 0)) % P), CONST.get(2 * S[0][1] * f0**3 * inv(z.at(Nn, 0)) % P)
                        if cX is None or cN is None:
                            continue
                        size = lambda q: (cX * q * q).denominator * (cN * q**3).denominator * 64 * q.denominator + abs(cX * q * q) + abs(cN * q**3) / 4
                        q = min((q for q in SMALL if q > 0), key=size)
                        cX, cN = cX * q * q, cN * q**3
                        sg = 1 if cN > 0 else -1
                        text = 'jac %s %s' % (z.text(cX, X), show(Nn)) if abs(cN) == 2 else 'jacN %s %s' % (z.text(cX, X), z.text(abs(cN), Nn))
                        made[X, Nn] = mark(v, sg, (q, w), s.scaled(cX, X), s.scaled(abs(cN), Nn), text=text + ' ' + z.frame_text((q, w)))
                    m = made[X, Nn]
                    if any((A['u'], A['x'], A['sg'] * A['n'] % P) == (m['u'], m['x'], m['sg'] * m['n'] % P) for A in by.get(v, [])):
                        continue
                d = z.derive(m, ways, by, marks)
                if d:
                    m['terms'], m['tv'] = d
                    marks.append(m)
                    by.setdefault(m['v'], []).append(m)
                    z.frames.setdefault(z.mratio(m['u'][1]), m['u'][1])
                    again = True
                elif len(c) > 2:
                    later.append(c)
            cand = later
        missing = [m['text'] for m in goals if 'terms' not in m]
        used = set()

        def use(m):
            if id(m) not in used:
                used.add(id(m))
                for _, A in m['terms']:
                    use(A)
        for m in goals if not missing else marks:
            use(m)
        out, taken = [], set(f.names)
        read = {id(A) for m in marks if id(m) in used for _, A in m['terms']}
        for m in marks:
            if id(m) in used and 'name' not in m:
                if any(m is x for x in goals) and len(m['terms']) == 1 and abs(m['terms'][0][0]) == 1 and id(m) not in read:
                    continue        # a result that is a lift needs no step
                m['name'] = next(n for n in ('S%d' % i for i in range(len(out) + 1, 10**6)) if n not in taken)
                taken.add(m['name'])
                out.append('step %s = %s : %s' % (m['name'], show_vec({A['name']: k for k, A in m['terms']}), m['text']))
        return out, missing


def main(args):
    store = args[:1] == ['-w']
    import formula
    formula.dead = lambda f: f.unused      # a script may lend lines to the search
    reps, bad = load_reps(), 0
    for path in catalogue(args[store:]):
        src = open(path).read()
        out, missing = Finder(parse_formula(path, reps)).steps()
        if missing:
            out, missing = Finder(parse_formula(path, reps)).steps(True)
        print('%s: %d steps%s' % (path, len(out), ''.join('\n  no way found to ' + m for m in missing)))
        bad += bool(missing)
        if store and not missing:
            src = re.sub(r'(?ms)^proof\n.*?^end\n', '', src)
            if not re.search(r'(?m)^generator ', src):
                src = re.sub(r'(?m)^(cost .*\n)', r'\1generator gen_common.py\n', src, count=1)
            open(path, 'w').write(src.rstrip('\n') + '\nproof\n  frames\n' + ''.join('    %s\n' % x for x in out) + 'end\n')
        else:
            print('\n'.join('    ' + x for x in out))
    return bad > 0


if __name__ == '__main__':
    sys.setrecursionlimit(20000)
    sys.exit(main(sys.argv[1:]))
