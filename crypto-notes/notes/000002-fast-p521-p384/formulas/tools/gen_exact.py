#!/usr/bin/env python3
"""gen_exact.py [-o DIR] [FILE | FAMILY | ID ..]: the Lean file NistP/Formulas/Exact/Family/Id.lean of each formula with
exceptional cases (see ../FORMAT.md, "What Lean proves"): fails (in each case of unless a statement is false), sharp (correct
without the hypotheses against the cases of needless), exactly (when they hold in the cases of excluding), right1, wrong1, .. (inputs over
the rationals for each of these cases)."""
import sys, json, copy, math, textwrap
import gen_common
from gen_lean import Gen, lvec, llit, lclause, module, prefix, camel, ident, write, OUT, HEAD
from prover import *
from witness import witnesses, slope

ONE, V = {(): 1}, lambda s: ('v', s)
diff = lambda c: vadd(c[1], c[2], -1)
proj = lambda h, i, n: h + '.2' * i + '.1' * (i + 1 < n)
words = lambda cls: ' or '.join(('(%s)' if len(cl) > 1 < len(cls) else '%s') % ' and '.join(
    '%s %s %s' % (show_vec(l), op, show_vec(r)) for op, l, r in cl) for cl in cls[:6]) + (
    ' or .. (%d cases)' % len(cls)) * (len(cls) > 6)
either = lambda cls: ' ∨ '.join('(%s)' % lclause(a) if len(cls) > 1 else lclause(a) for a in cls)
inject = lambda h, i, n: '(Or.inr ' * i + ('(Or.inl %s)' % h if i + 1 < n else h) + ')' * i


def exact_module(f):
    return module(f).replace('.Formulas.', '.Formulas.Exact.', 1)


def quotient(p, q):
    """p / q, or None if q does not divide p."""
    vs = sorted(pvars(p) | pvars(q))
    key = lambda m: [dict(m).get(v, 0) for v in vs]
    lm, r = max(q, key=key), {}
    while p:
        m = max(p, key=key)
        d = mono_div(dict(m), dict(lm))
        if any(k < 0 for k in d.values()):
            return None
        t = {tuple(sorted(d.items())): Fraction(p[m]) / q[lm]}
        r, p = padd(r, t), padd(p, pmul(t, q), -1)
    return r


def refute(eqs, nz):
    """eqs: (polynomial, proof that it is 0); nz: (polynomial, proof that it is not). A product of members of nz as a
    combination of the equations: ([(place in nz, power)], {place in eqs: cofactor}), or None."""
    es = [(p, {i: ONE}) for i, (p, _) in enumerate(eqs) if p]
    zs = [(p, {}) for p, _ in nz]            # p is the member minus the combination
    comb = lambda c, k, d: {i: padd(c.get(i, {}), pmul(k, d.get(i, {}))) for i in set(c) | set(d)}
    while True:
        for j, (p, c) in enumerate(zs):
            if not p:
                return [(j, 1)], c
        for r, c in es:                      # r divides a product of members
            rest, use = r, {}
            low = {v: min(dict(m).get(v, 0) for m in r) for v in pvars(r)}
            parts = [{((v, 1),): 1} for v, k in sorted(low.items()) for _ in range(k)]
            rest = quotient(r, {tuple(sorted((v, k) for v, k in low.items() if k)): 1})
            while pvars(rest):
                j = next((j for j, (p, _) in enumerate(zs) if pvars(p) and pvars(p) <= pvars(rest) and len(p) > 1 and quotient(rest, p)), None)
                if j is None:
                    break
                parts.append(zs[j][0])
                rest = quotient(rest, zs[j][0])
            parts += [rest] * bool(pvars(rest))
            js = [next((j for j, (p, _) in enumerate(zs) if pvars(x) <= pvars(p) and quotient(p, x)), None) for x in parts]
            if None in js or not pvars(rest) and not (smooth(abs(Fraction(rest[()]).numerator)) and smooth(Fraction(rest[()]).denominator)):
                continue
            for j in js:
                use[j] = use.get(j, 0) + 1
            N, cof = ONE, {}
            for j in js:                     # (N + cof) (p + d) = N p + cof (p + d) + N d
                cof = comb({i: pmul(x, nz[j][0]) for i, x in cof.items()}, N, zs[j][1])
                N = pmul(N, zs[j][0])
            return sorted(use.items()), comb(cof, quotient(N, r), c)
        hit = next(((k, v, s) for k, (r, _) in enumerate(es) for v in sorted(pvars(r), reverse=True) for s in [unit_solve(r, v)] if s), None)
        if not hit:
            return None
        k, v, (u, rest) = hit
        (r, c), s = es.pop(k), padd({}, rest, -1 / u)
        cut = lambda p: (psub(p, v, s), quotient(padd(p, psub(p, v, s), -1), r)) if v in pvars(p) else (p, {})
        es = [(a, comb(d, padd({}, q, -1), c)) for p, d in es for a, q in [cut(p)] if a]
        zs = [(a, comb(d, q, c)) for p, d in zs for a, q in [cut(p)]]


class Place:
    """What is known at a place of a proof by contradiction: about points (vector, proof) and about numbers (polynomial, proof)."""
    def __init__(self):
        self.zeros, self.finite, self.eqs, self.nz, self.out = [], [], [], [], []

    def fork(self):
        b = Place()
        b.zeros, b.finite, b.eqs, b.nz = list(self.zeros), list(self.finite), list(self.eqs), list(self.nz)
        return b

    def join(self, b):
        self.out += [('· ' if i == 0 else '  ') + x for i, x in enumerate(b.out)]

    def combo(self, cs, extra=()):
        ts = ['(%d : ℤ) • %s' % (c, h) for c, h in list(extra) + [(c, z[1]) for c, z in zip(cs, self.zeros)] if c]
        return '(by linear_combination (norm := abel1) %s)' % ' + '.join(ts) if ts else '(by abel1)'

    def is_zero(self, v):
        c = int_solve([z[0] for z in self.zeros], v)
        return None if c is None else self.combo(c)

    def holds(self, lit):
        if lit[0] == '=':
            return self.is_zero(diff(lit))
        for w, h in self.finite:
            c = int_solve([diff(lit)] + [z[0] for z in self.zeros], w)
            if c is not None:
                return '(fun ζ => %s %s)' % (h(), self.combo(c[1:], [(c[0], 'ζ')]))
        return None

    def assume(self, lit, h):
        if lit[0] == '=':
            self.zeros.append((diff(lit), h))
        else:
            self.finite.append((diff(lit), lambda: h))

    def closed(self):
        """A point that is not O is O."""
        for w, h in self.finite:
            p = self.is_zero(w)
            if p:
                self.out.append('exact %s %s' % (h(), p))
                return True
        return False


# Coordinate systems that hold no point P with n P = O, for these n.
NOT_HELD = dict(aheadL=[2], aheadHalf=[2], aheadSq=[2], aheadD=[2], begun=[2], tateD=[2], planeCut=[2, 3], planeCutEta=[2, 3], plane=[3, 4], planeEta=[3, 4])


def small_order(f, cl):
    """In this case a result is O or has a small order that its coordinate system does not hold."""
    from algebra import int_solve
    zeros = [vadd(l, r, -1) for op, l, r in cl if op == '=']
    return any(int_solve(zeros, {p: n * k for p, k in v.items()}) is not None for v, _, rep, _ in f.results for n in NOT_HELD.get(rep.name, []))


class Exact(Gen):
    def __init__(self, f):
        super().__init__(f)
        self.certs = self.certs[:-5] + '.exact.json'
        STORED.clear()
        if os.path.exists(self.certs):
            STORED.update(json.load(open(self.certs)))
        self.used = [a for r in f.results for a in r[3]] + [y for c in f.claims for y in c[1:]]
        if {l['var'] for l in self.hidden} & {v for e in self.used for v in variables(e)}:
            raise FormatError('a statement names a ghost that is no binder')
        self.b, self.hv = self.binders(True, (), self.used)
        self.says, self.n = self.conj(f.results, f.claims), 0

    def fresh(self, p):
        self.n += 1
        return '%s%d' % (p, self.n)

    def names(self, b):
        return ['h₂', 'h₃'] + [x[1:].split(' :')[0] for x in b[1:] if x[0] == '(']

    # ---- proofs by contradiction
    def opened(self, out, term, rep, c, head):
        """Functions that give the names of the parts of a clause; the first call writes the line that opens it."""
        ns = []

        def part(i):
            def get():
                if not ns:
                    ns.extend(self.fresh('ϱ') for _ in range(head + len(c.nonzero) + len(c.eqs)))
                    out.append('obtain ⟨%s⟩ := %s' % (', '.join(ns), term))
                return ns[i]
            return get
        return part

    def learn(self, at, vec, rep, args, c, part):
        """The facts of the clause c of coordinates; of its equations those without x and y, which are returned."""
        m, head = dict(zip(rep.coords, args)), 1 if c is rep.inf else 3
        if c is rep.inf:
            at.zeros.append((vec, part(0)()))
        else:
            at.finite.append((vec, lambda: part(2)() + '.ne_zero'))
        at.nz += [(poly(self.x(subst(z, m))), part(head + i)) for i, z in enumerate(c.nonzero)]
        return [(poly(self.x(subst(('-', l, r), m))), part(head + len(c.nonzero) + i)) for i, (l, r, _) in enumerate(c.eqs)
                if not {'x', 'y'} & set(variables(l) + variables(r))]

    def relation(self, at, op, l, r, h):
        p = poly(self.x(('-', l, r)))
        if op == '=':
            return [(p, lambda: h)]
        at.nz.append((p, lambda: h if r == ('n', 0) else '(sub_ne_zero.2 %s)' % h))
        return []

    def algebra(self, at, more=()):
        """The equations at this place, and more, make a number 0 that is not."""
        ghosts = [(poly(('-', V(l['var']), self.x(l['expr']))), lambda l=l: 'ε_' + ln(l['var'])) for l in reversed(self.explicit)]
        eqs = at.eqs + list(more)
        vs = set().union(*[pvars(p) for p, _ in eqs])
        for es in (eqs, ghosts + eqs, ghosts + eqs + [x for x in self.side if pvars(x[0]) & vs]):
            es = es + [(padd({((h, 1),): k}, ONE, -1), lambda h=h: self.unit(h)) for h, k in (('half', 2), ('third', 3))
                       if any(h in pvars(p) for p, _ in es + at.nz)]
            try:
                use, cof = refute(es, at.nz) or (None, None)
            except TooBig:
                continue
            d = cof and math.lcm(1, *[Fraction(k).denominator for q in cof.values() for k in q.values()])
            if d and smooth(d):
                ts = (['(pow23_ne h₂ h₃ %d %d)' % exps(d)] if d > 1 or not use else []) + [
                    at.nz[j][1]() if k == 1 else '(pow_ne_zero %d %s)' % (k, at.nz[j][1]()) for j, k in use]
                at.out.append('exact %s (by linear_combination %s)' % (product_ne(ts), ' + '.join(
                    '(%s) * %s' % (lean_poly({m: int(k * d) for m, k in q.items()}), es[i][1]()) for i, q in sorted(cof.items()) if q)))
                return True
        return False

    def unit(self, h):
        if h not in self.have:
            self.have.append(h)
            self.pre.insert(0, "obtain ⟨%s, ε_%s⟩ := exists_inv' h%s" % (h, h, '₂' if h == 'half' else '₃'))
        return 'ε_' + h

    def call(self, n, c):
        f = self.f
        items = [cl for cl, e in zip(f.unless, f.exact_items) if e]
        plain = len(c['concl']) == 1 and c['concl'][0][0] != 'rep' and c['concl'][0][2] == ('n', 0)
        main = f.generator and c['conds'] == 'exceptional' or (
            f.generator == 'gen_common.py' and not f.exact and not c['proof'] and c['conds'] in items and plain)
        b, hv = self.binders(True, (), self.used if main else [y for k in c['concl'] for y in (k[4] if k[0] == 'rep' else k[1:])])
        for h in hv:
            self.unit(h)
        return 'case%d %s' % (n, ' '.join(self.names(b)))

    def branches(self, at, term, vec, rep, args, go):
        """Both clauses of coordinates that may hold O; go(place, equations) ends a branch or says that it cannot."""
        h, bs = self.fresh('ϖ'), []
        for c in (rep.inf, rep.fin):
            b = at.fork()
            eqs = self.learn(b, vec, rep, args, c, self.opened(b.out, h, rep, c, 1 if c is rep.inf else 3))
            if not (b.closed() or go(b, eqs)):
                return False
            bs.append(b)
        at.out.append('rcases %s with %s | %s' % (term, h, h))
        for b in bs:
            at.join(b)
        return True

    def against(self, at):
        """The facts at this place contradict the statements."""
        if at.closed() or self.algebra(at) or self.claimed and self.algebra(at, self.claimed):
            return True
        for term, vec, rep, args, eqs in self.stated:
            if not rep.inf and eqs and self.algebra(at, eqs + self.claimed):
                return True
            if rep.inf and self.branches(at, term, vec, rep, args, lambda b, e: self.algebra(b, e + self.claimed)):
                return True
        return False

    def by_case(self, at, n, c, chi):
        b, k = at.fork(), self.fresh('κ')
        have, pre = list(self.have), list(self.pre)
        b.out.append('have %s := %s %s' % (k, self.call(n, c), chi))

        def rest(b, i):
            if i == len(c['concl']):
                return self.against(b)
            x, h = c['concl'][i], proj(k, i, len(c['concl']))
            if x[0] != 'rep':
                b.eqs += self.relation(b, *x, h)
            elif not x[3].inf:
                b.eqs += self.learn(b, x[1], x[3], x[4], x[3].fin, self.opened(b.out, h, x[3], x[3].fin, 3))
            elif b.is_zero(x[1]) or b.holds(('!=', x[1], {})):
                return self.branches(b, h, x[1], x[3], x[4], lambda d, e: (d.eqs.extend(e), rest(d, i + 1))[1])
            return rest(b, i + 1)
        if rest(b, 0):
            at.out += b.out
            return True
        return False

    def solve(self, at, item, chi, depth=0):
        """False, from the case number item of the formula (its proof is chi) and what is known."""
        f = self.f
        if at.closed():
            return True
        cases = [(n, c) for n, c in enumerate(f.cases, 1) if c['kind'] == 'case']
        for n, c in cases:
            ps = [inject(chi, item, len(f.unless))] if c['conds'] == 'exceptional' else [at.holds(x) for x in c['conds']]
            if all(ps) and self.by_case(at, n, c, ps[0] if len(ps) == 1 else '⟨%s⟩' % ', '.join(ps)):
                return True
        if self.against(at):
            return True
        flip, tried = lambda x: ('=' if x[0] == '!=' else '!=',) + x[1:], []
        for n, c in cases if depth < 4 else []:
            conds = [] if c['conds'] == 'exceptional' else c['conds']
            if any(at.holds(x) for x in conds) and not any(at.holds(flip(x)) for x in conds):
                for x in [x for x in conds if not at.holds(x) and diff(x) not in tried]:
                    tried.append(diff(x))
                    h, bs = self.fresh('ζ'), [at.fork(), at.fork()]
                    for b, op in zip(bs, ('=', '!=')):
                        b.assume((op,) + x[1:], h)
                    if all(self.solve(b, item, chi, depth + 1) for b in bs):
                        at.out.append('by_cases %s : %s' % (h, llit(('=',) + x[1:])))
                        for b in bs:
                            at.join(b)
                        return True
        return False

    def start(self, statements):
        """The hypotheses and, if wanted, the statements (named Ω) as facts."""
        f, at = self.f, Place()
        self.pre, self.have, self.stated, self.claimed, self.side = [], list(self.hv), [], [], []
        for p, rep, args in f.points:
            if not rep.inf:
                self.side += self.learn(at, {p: 1}, rep, args, rep.fin, self.opened(self.pre, 'id π_' + ln(p), rep, rep.fin, 3))
        at.nz += [(poly(self.x(z)), lambda i=i: 'ν_%d' % i) for i, z in enumerate(f.nonzero)]
        self.side += [(poly(self.x(('-', l, r))), lambda i=i: 'ω_%d' % i) for i, (l, r, _) in enumerate(f.where)]
        for l in f.lines:
            if l['kind'] in ('sqrt', 'given'):
                x, y = l['expr'] if l['kind'] == 'given' else (('^', V(l['var']), 2), l['expr'])
                self.side.append((poly(self.x(('-', x, y))), lambda l=l: 'γ_' + ln(l['var'])))
        for i, x in enumerate(f.results + f.claims if statements else []):
            h = proj('Ω', i, len(self.says))
            if i >= len(f.results):
                self.claimed += self.relation(at, *x, h)
            elif x[2].inf:
                self.stated.append((h, x[0], x[2], x[3], None))
            else:
                self.stated.append((h, x[0], x[2], x[3], self.learn(at, x[0], x[2], x[3], x[2].fin, self.opened(self.pre, h, x[2], x[2].fin, 3))))
        return at

    def each(self, at, places, name):
        """One branch for each of these cases."""
        f = self.f
        for i in places:
            b, cl = at.fork(), f.unless[i]
            for j, x in enumerate(cl):
                b.assume(x, proj(name, j, len(cl)))
            if not self.solve(b, i, name):
                raise Fail('no contradiction found for ' + words([cl]))
            yield b

    def tidy(self, lines):
        """Without the openings that were written for attempts that failed."""
        keep = list(lines)
        for x in [x for x in lines if x.lstrip('· ').startswith('obtain ⟨ϱ') or x.startswith(('obtain ⟨half', 'obtain ⟨third'))]:
            ns = re.findall(r'[^⟨⟩, ]+', x.split(':=')[0].split('⟨')[1])
            if not any(re.search(r'(?<![\w])%s(?![\w])' % n, y) for y in keep if y is not x for n in ns):
                i = next(i for i, y in enumerate(keep) if y is x)
                if x.lstrip().startswith('·'):
                    keep[i + 1] = x[:x.index('·') + 2] + keep[i + 1].lstrip()
                del keep[i]
        return keep

    def state(self, name, doc, hyps, concl, body):
        try:
            text, err = body(), None
        except Fail as e:
            text, err = ['sorry -- ' + str(e)], str(e)
        self.thms.append((name, err))
        return '/-- %s -/\ntheorem %s %s :\n    %s := by\n%s\n\n' % (
            '\n'.join(textwrap.wrap(doc, 100, break_on_hyphens=False)), name, '\n    '.join(self.b + hyps), concl, '\n'.join('  ' + x for x in text))

    def fails(self):
        f = self.f
        places = [i for i, k in enumerate(f.kinds) if k == 'unless']

        def body():
            at = self.start(True)
            whole = [(n, c) for n, c in enumerate(f.cases, 1) if c['conds'] == 'exceptional' and f.exact]
            if not any(self.by_case(at, n, c, 'χ') for n, c in whole):
                bs = list(self.each(at, places, 'χ'))
                at.out += ['rcases χ with ' + ' | '.join('χ' for _ in bs)] if len(bs) > 1 else bs[0].out
                for b in bs if len(bs) > 1 else []:
                    at.join(b)
            return self.tidy(['intro Ω'] + self.pre + at.out)
        cls = [f.unless[i] for i in places]
        inf = [c for c in cls if at_infinity(f, c)]
        low = [c for c in cls if c not in inf and small_order(f, c)]
        what = 'O or a point of small order' if low else 'O'
        doc = ('%s, the cases of unless: under the hypotheses of its main theorem on the inputs, '
               'if %s, then its statements about the results are not all true.' % (f.id, words(cls)))
        if f.test:
            doc = 'STATUS: ' + doc + ' These are the cases in which the test accepts.'
        elif len(inf + low) == len(cls):
            doc += ' This holds for every program: a result is then %s, which its coordinates do not hold.' % what
        else:
            doc = 'STATUS: ' + doc + (' If %s, a result is %s, which its coordinates do not hold; in the other cases the formula fails.' % (
                words([c for c in cls if c in inf + low]), what)) * bool(inf + low)
        return self.state('fails', doc,
                          ['(χ : %s)' % either(cls)], '¬ (%s)' % ' ∧\n    '.join(self.says), body)

    def sharp(self):
        f = self.f
        places = [i for i, k in enumerate(f.kinds) if k == 'needless']
        doc = 'STATUS: %s: the main theorem holds without its hypotheses against %s.' % (f.id, words([f.unless[i] for i in places]))
        xi = lambda i, cl: '(ξ_%d : %s)' % (i, llit(cl[0], True) if len(cl) == 1 else '¬ (%s)' % lclause(cl))
        if f.sharp or gen_common.over_frames(f):     # the proof once more
            g = copy.copy(f)
            g.unless, g.exact_items, g.kinds = ([x for x, k in zip(xs, f.kinds) if k != 'needless'] for xs in (f.unless, f.exact_items, f.kinds))
            g.cases, self.f = [], g
            hy = [xi(i, cl) for i, cl in enumerate(g.unless)]

            def setup(br, go):
                br.clauses = [(cl, 'ξ_%d' % i) for i, cl in enumerate(g.unless)]
                br.start(go)
            if f.sharp:
                t = Gen.theorem(self, 'sharp', doc, f.results, f.claims, hy, True, setup, [f.sharp])
            else:
                t = gen_common.FrameGen.theorem(self, 'correct', doc, f.results, f.claims, hy, True, setup, [f.proof])
                t = t.replace('theorem core ', 'theorem steps ').replace('theorem correct ', 'theorem sharp ').replace('  core (', '  steps (')
                self.thms[-1] = ('sharp', self.thms[-1][1])
            self.f = f
            return t

        def body():                                  # the hypotheses cannot be met in these cases
            at = self.start(False)
            bs = list(self.each(at, places, 'χ'))
            at.out.append('refine correct %s %s' % (' '.join(self.names(self.b)), ' '.join(
                '(fun χ => ?_)' if i in places else 'ξ_%d' % i for i in range(len(f.unless)))))
            for b in bs:
                at.join(b)
            return self.tidy(self.pre + at.out)
        return self.state('sharp', doc, [xi(i, cl) for i, cl in enumerate(f.unless) if i not in places], ' ∧\n    '.join(self.says), body)

    def exactly(self):
        f = self.f
        places = [i for i, k in enumerate(f.kinds) if k == 'excluding']
        cls, (conds, text) = [f.unless[i] for i in places], f.exactly

        def body():
            self.start(False)
            out, zero, said = [], set(), set()
            for n, c in enumerate(f.cases, 1):
                if 'κ%d' % n in text:
                    chi = 'χ' if c['conds'] != 'exceptional' else '(by rcases χ with %s; exacts [%s])' % (
                        ' | '.join('χ' for _ in places), ', '.join(inject('χ', i, len(f.unless)) for i in places))
                    out.append('have κ%d := %s %s' % (n, self.call(n, c), chi))
            if 'ε_' in text or 'zeros' in text:
                out += ['refine lines ε ?_', 'intro ' + ' '.join([ln(v) for v in self.inner] + ['ε_' + ln(l['var']) for l in self.real])]
            for x in text.split('\n'):
                if x.split()[0] != 'zeros':
                    out.append(x)
                    continue
                said |= set(x.split()[1:])           # with z_v : v = 0 for these, the lines that vanish and are named in the text
                zero |= said
                for l in self.real:
                    if not poly(self.x(l['expr']), {v: {} for v in zero}):
                        zero.add(l['var'])
                need = {v for v in zero - said if re.search(r"z_%s(?![\w'])" % ln(v), text)}
                for l in reversed(self.real):
                    need |= (set(variables(l['expr'])) & zero) - said if l['var'] in need else set()
                for l in [l for l in self.real if l['var'] in need]:
                    out.append('%shave z_%s : %s = 0 := by rewrite [%s]; ring' % (x[:x.index('z')], ln(l['var']), ln(l['var']), ', '.join(
                        ['ε_' + ln(l['var'])] + ['z_' + ln(v) for v in variables(l['expr']) if v in zero])))
                said |= need
            return self.tidy(self.pre + out)
        return self.state('exactly', 'STATUS: %s: under the hypotheses of its main theorem on the inputs, if %s, then its statements about the '
                          'results are all true exactly if %s.' % (f.id, words(cls), ', '.join('%s %s %s' % (show(l), op, show(r)) for op, l, r in conds)),
                          ['(χ : %s)' % either(cls)], '(%s) ↔\n    (%s)' % (' ∧\n    '.join(self.says), ' ∧\n    '.join(self.conj([], conds))), body)

    # ---- witnesses over the rationals
    def witness(self, name, i, w):
        f, E, at, out = self.f, w.E, Place(), []
        num = lambda x: '(%s : ℚ)' % (str(x).replace('/', ' / '))
        known, a, b = [], num(E['a']), num(E['b'])

        def meet(vec, P, h):
            """A new point; its relations to the points known so far."""
            for v, Q, k in known + [(vec, P, h)]:
                for s in (1, -1):
                    d = vadd(vec, v, -s)
                    if P == (Q[0], s * Q[1]) and not at.is_zero(d):
                        n = self.fresh('ζ')
                        out.append('have %s : (%s : Pt %s %s) = 0 := Witness.%s %s %s (by norm_num) (by norm_num) (by abel1)' % (
                            n, lvec(d), a, b, 'equal' if s == 1 else 'opposite', h, k))
                        at.zeros.append((d, n))
            known.append((vec, P, h))

        def point(vec):
            """A proof of IsAff vec x y with numbers x and y."""
            P = w.point(vec)
            for v, Q, k in known:
                for s in (1, -1):
                    p = at.is_zero(vadd(vec, v, -s))
                    if p:
                        return '(Witness.move %s %s (by norm_num : %s = %s))' % (k if s == 1 else k + '.neg', p, num(P[1]), num(Q[1]) if s == 1 else '-' + num(Q[1]))
            q = max(vec, key=lambda q: abs(vec[q]))
            u = {q: 1 if vec[q] > 0 else -1}
            rest = vadd(vec, u, -1)
            if w.point(rest) is None:
                zero(rest)
                return point(vec)
            n, (A, B) = self.fresh('π'), (w.point(rest), w.point(u))
            out.append('have %s : IsAff (%s : Pt %s %s) %s %s :=\n    Witness.sum (P := %s) (Q := %s) %s %s %s (by abel1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)' % (
                n, lvec(vec), a, b, num(P[0]), num(P[1]), lvec(rest), lvec(u), point(rest), point(u), num(slope(A, B, E['a']))))
            meet(vec, P, n)
            return n

        def zero(vec):
            if not at.is_zero(vec):
                q = max(vec, key=lambda q: abs(vec[q]))
                rest = vadd(vec, {q: 1 if vec[q] > 0 else -1}, -1)
                point(rest)
            return at.is_zero(vec)

        def literal(op, l, r):
            d = vadd(l, r, -1)
            if op == '=':
                return zero(d)
            return '(fun ζ => IsAff.ne_zero (P := %s) %s (by linear_combination (norm := abel1) ζ))' % (lvec(d), point(d))

        def rep(vec, r, args):
            P = w.point(vec)
            return '⟨%s, %s, %s%s⟩' % (num(P[0]), num(P[1]), point(vec), ', by norm_num' * (len(r.fin.nonzero) + len(r.fin.eqs)))
        for p, _, _ in f.points:
            out.append('obtain ⟨%s, π_%s⟩ := IsAff.of_eqn (a := %s) (b := %s) (x := %s) (y := %s) (by norm_num) (by norm_num) (by norm_num)' % (
                ln(p), ln(p), a, b, num(w.at[p][0]), num(w.at[p][1])))
            meet({p: 1}, w.at[p], 'π_' + ln(p))
        vs = self.b[1][1:].split(' :')[0].split()
        hyps = [x for x in self.b[2:] if x[0] == '(']
        back = {ln(v): v for v in E}
        ts = [num(E[back[v]]) for v in vs] + [ln(p) for p, _, _ in f.points]
        for x in hyps:
            k = x[1:].split(' :')[0]
            p = next((p for p in f.points if k == 'π_' + ln(p[0])), None)
            ts.append(rep({p[0]: 1}, *p[1:]) if p else 'by decide +kernel' if k == 'ε' else 'by norm_num')
        said = [x[1:-1].split(' : ', 1)[1] for x in hyps] + [llit(x) for x in f.unless[i]]
        ts += [literal(*x) for x in f.unless[i]]
        bad = w.wrong()
        if bad is None:
            said += self.says
            ts += [rep(v, r, args) for v, _, r, args in f.results] + ['by norm_num'] * len(f.claims)
            last = []
        else:
            for cl in f.unless[:i] + f.unless[i + 1:]:
                j = next(j for j, x in enumerate(cl) if not w.holds([x]))
                t = literal('=' if cl[j][0] == '!=' else '!=', *cl[j][1:])
                said.append(llit(cl[0], True) if len(cl) == 1 else '¬ (%s)' % lclause(cl))
                ts.append(t if len(cl) == 1 else '(fun χ => absurd %s %s)' % ((proj('χ', j, len(cl)), t) if cl[j][0] == '=' else (t, proj('χ', j, len(cl)))))
            said.append('¬ (%s)' % ' ∧\n      '.join(self.says))
            ts.append('fun Ω => ?_')
            h = proj('Ω', bad[0], len(self.says))
            if bad[1] == 'claim':
                last = ['exact absurd %s (by norm_num)' % h]
            else:
                v, _, r, _ = f.results[bad[0]]
                n = len(r.fin.nonzero) + len(r.fin.eqs)
                last = ['obtain ⟨ϱx, ϱy, ϱ, %s⟩ := %s' % (', '.join('ϱ%d' % j for j in range(n)), h)]
                last += ['exact ϱ.ne_zero ' + zero(v)] if bad[1] == 'O' else [
                    'obtain ⟨rfl, rfl⟩ := ϱ.unique ' + point(v), 'exact absurd ϱ%d (by norm_num)' % bad[1]]
        out += ['%s ⟨%s⟩' % ('refine' if last else 'exact', ',\n    '.join(ts))] + last
        doc = 'STATUS: %s: over the rationals there are inputs that meet the hypotheses, with %s, at which %s.' % (
            f.id, words([f.unless[i]]), 'all statements are true' if bad is None else 'no other exceptional case occurs and a statement is false')
        text = '∃ (%s : ℚ) (%s : %s),\n    %s' % (' '.join(vs), ' '.join(ln(p[0]) for p in f.points), self.pt(), ' ∧\n    '.join(said))
        self.thms.append((name, None))
        return '/-- %s -/\ntheorem %s :\n    %s := by\n%s\n\n' % ('\n'.join(textwrap.wrap(doc, 100, break_on_hyphens=False)), name, text.replace('𝔽', 'ℚ'), '\n'.join('  ' + x for x in out))

    def text(self):
        f = self.f
        ts = (self.fails() if 'unless' in f.kinds else '') + (self.sharp() if 'needless' in f.kinds else '') + (self.exactly() if f.exactly else '')
        ws = ''.join(self.witness('right%d' % k, i, r) + self.witness('wrong%d' % k, i, w) for k, (i, r, w) in enumerate(witnesses(f), 1))
        s = HEAD.replace('gen_lean', 'gen_exact') % ('catalogue/%s/%s.formula' % (f.family, f.id))
        s += 'import NistP.Formulas.Accident\nimport NistP.Formulas.Witness\n' * bool(ws) + 'import %s\n\n/-! # The exceptional cases of %s -/\n' % (module(f), f.id)
        s += 'set_option autoImplicit false\nset_option linter.unusedVariables false\nset_option linter.unusedSectionVars false\nset_option maxRecDepth 100000\n\n'
        s += 'namespace NistP.Formulas.%s\n\nvariable {𝔽 : Type*} [Field 𝔽]\n\n' % ident(f.id)
        s += ''.join('private theorem aux%d%s\n' % (i + 1, a) for i, a in enumerate(self.aux))
        if os.environ.get('FORMULA_STORED_ONLY'):
            if set(STORED) != set(USED):
                raise FormatError('the certificates are not those that the proof uses')
        elif STORED and not USED:
            os.remove(self.certs)
        elif USED:
            write(self.certs, json.dumps(USED, indent=0, sort_keys=True) + '\n')
        return s + 'variable [DecidableEq 𝔽]\n\n' + ts + ws + 'end NistP.Formulas.%s\n' % ident(f.id)


def main(args):
    out = OUT
    if args[:1] == ['-o']:
        out, args = args[1], args[2:]
    reps, bad = load_reps(), 0
    for path in catalogue(args):
        try:
            f = parse_formula(path, reps)
            if not f.unless or exact_module(f) == module(f):      # nor for further catalogues
                print('ok    %s: nothing to write' % f.id)
                continue
            g = Exact(f)
            write(os.path.join(out, *exact_module(f).split('.')) + '.lean', g.text())
        except (FormatError, RecursionError) as e:
            bad += 1
            print('FAIL  %s: %s' % (path, e))
            continue
        errs = [(n, e) for n, e in g.thms if e]
        bad += bool(errs)
        print('%-5s %s%s' % ('open' if errs else 'ok', exact_module(f), ''.join('\n      %s: %s' % e for e in errs)), flush=True)
    return bad > 0


if __name__ == '__main__':
    sys.setrecursionlimit(20000)
    sys.exit(main(sys.argv[1:]))
