#!/usr/bin/env python3
"""compare_lean.py [-d DUMP] [FORMULAS [FILTER]]: compares what Lean has elaborated with the .formula files.

DUMP is the output of proofs/scripts/DumpFormulas.lean; if no file is given, NistP.Formulas.All is built and dumped.
Compared are the coordinate systems, the programs (by their values at pseudo-random inputs), for every theorem all
binders, hypotheses and conclusions, the schedules (marks, width, depth, counts; there the programs line by line) and the costs.
Constants and instances other than the expected ones, axioms other than Lean's three, and programs or coordinate systems
without a file are refused. It has a parser of its own and imports none of the other tools, so that an error of a
generator does not hide itself. Comments are not compared. Taken as read: Spec/Short.lean, Formulas/Slp.lean,
Formulas/Rounds.lean and Formulas/Cost.lean (the definitions), Mathlib, and that the compiled files are what Lean's kernel accepted."""

import re, sys, glob, os, hashlib, json, subprocess
from collections import Counter

p = next(q for q in iter(lambda: int.from_bytes(os.urandom(32), 'big') | 1 << 255 | 1, 0) if pow(2, q - 1, q) == 1)  # a random prime
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ARGS = sys.argv[1:]
DUMP = ARGS[1] if ARGS[:1] == ['-d'] else None
ARGS = ARGS[2:] if DUMP else ARGS
ROOT = ARGS[0] if ARGS else HERE
sys.setrecursionlimit(100000)


def H(n, salt):
    return int(hashlib.sha256((salt + n).encode()).hexdigest(), 16) % p


KW = set('''at by do fun if in end let have show then else with from open def for where match Type Prop Sort prog lines
correct shape using mut calc suffices notation local section variable theorem example instance class macro syntax prefix
infix import export try catch return unless break nomatch obtain extends deriving universe private partial unsafe exists
forall'''.split())  # names that get an underscore in Lean
# ---------- expressions of the formula files, by their values
TOK = re.compile(r"\s*(\d+|[A-Za-z][A-Za-z0-9_']*|[-+*/^()\[\],])")


def toks(s):
    o = []
    i = 0
    s = s.strip()
    while i < len(s):
        m = TOK.match(s, i)
        if not m:
            raise Exception('tok ' + s[i:] + ' IN ' + s)
        o.append(m.group(1))
        i = m.end()
    return o


class E:
    def __init__(s, t, env):
        s.t = t
        s.i = 0
        s.env = env

    def pk(s):
        return s.t[s.i] if s.i < len(s.t) else None

    def nx(s):
        s.i += 1
        return s.t[s.i - 1]

    def sum(s):
        if s.pk() == '-':
            s.nx()
            v = -s.prod()
        else:
            v = s.prod()
        while s.pk() in ('+', '-'):
            o = s.nx()
            w = s.prod()
            v = v + w if o == '+' else v - w
        return v % p

    def prod(s):
        v = s.pw()
        while True:
            k = s.pk()
            if k == '*':
                s.nx()
                v = v * s.pw() % p
            elif k == '/':
                s.nx()
                v = v * pow(int(s.nx()), -1, p) % p
            elif k is not None and (k[0].isalnum() or k in '(['):
                v = v * s.pw() % p
            else:
                return v

    def pw(s):
        v = s.at()
        if s.pk() == '^':
            s.nx()
            v = pow(v, int(s.nx()), p)
        return v

    def at(s):
        k = s.nx()
        if k.isdigit():
            return int(k)
        if k in '([':
            v = s.sum()
            c = s.nx()
            assert c == (')' if k == '(' else ']'), s.t
            return v
        if k == 'sel' and s.pk() == '(':
            s.nx()
            m = s.sum()
            s.nx()
            u = s.sum()
            s.nx()
            w = s.sum()
            s.nx()
            return (m * u + (1 - m) * w) % p
        return s.env(k)


def ev(s, env):
    e = E(toks(s), env)
    v = e.sum()
    assert e.pk() is None, (s, e.t[e.i :])
    return v


def atoms(s, env):
    e = E(toks(s), env)
    o = []
    while e.pk() is not None:
        o.append(e.at())
    return tuple(o)


def names(s):
    return [
        t
        for t in toks(s.replace('=', ' + ').replace('!', '').replace('≠', '+'))
        if t[0].isalpha() and t not in ('sel', 'inv', 'sqrt', 'iszero')
    ]


def split(s, sep=','):
    o = []
    d = 0
    c = ''
    i = 0
    while i < len(s):
        ch = s[i]
        d += ch in '([{⟨'
        d -= ch in ')]}⟩'
        if d == 0 and s.startswith(sep, i):
            o.append(c.strip())
            c = ''
            i += len(sep)
            continue
        c += ch
        i += 1
    o.append(c.strip())
    return [x for x in o if x]


# ---------- formula files
def read(path):
    L = open(path).read().split('\n')
    assert not any(c.isspace() and c != ' ' for r in L for c in r), 'white space other than blanks'
    F = dict(ins=[], let=[], nz=[], wh=[], out=[], claim=[], unl=[], kind=[], exactly=[], cases=[], mac={}, curve=None, const=[], mask=[],
             lanes=None, rounds=None, marks=[])
    i = 0

    def body(i):
        o = []
        while L[i].rstrip() != 'end':
            c = L[i].split('#')[0].strip()
            if c:
                o.append(c)
                m = re.match(r'\s*(-?\d+)(\s|$)', L[i].partition('#')[2])
                F['marks'].append(m and int(m[1]))
            i += 1
        return o, i + 1

    while i < len(L):
        r = L[i]
        i += 1
        if not r or r[0] in ' #':
            continue
        k = r.split()[0]
        t = r[len(k) :]
        if k in ('title', 'note', 'cite', 'status'):
            continue
        t = t.split('#')[0].strip()
        while t.endswith('|') or t.endswith(','):
            t += ' ' + L[i].split('#')[0].strip()
            i += 1
        if k == 'curve':
            F['curve'] = None if t == 'any' else t.split('=')[1]
        elif k == 'in':
            F['ins'].append(tuple(x.strip() for x in t.split(':')))
        elif k == 'let':
            F['let'].append(tuple(x.strip() for x in t.split('=')))
        elif k == 'nonzero':
            F['nz'].append(t)
        elif k == 'const':
            F['const'] += t.split()
        elif k == 'mask':
            F['mask'] += t.split()
        elif k == 'cost':
            F['cost'] = t
        elif k in ('lanes', 'rounds'):
            F[k] = t.split()
        elif k == 'where':
            F['wh'] += [re.sub(r'\s+for\s+\S+$', '', x) for x in split(t)]
        elif k == 'macro':
            m = re.match(r'(\w+)\((.*)\)\s*->\s*(.*)', t)
            b, i = body(i)
            F['mac'][m[1]] = (split(m[2]), m[3].replace(',', ' ').split(), b)
        elif k == 'program':
            a, b = t.split('->')
            F['pin'], F['pout'] = a.split(), b.split()
            F['marks'] = []
            F['prog'], i = body(i)
            F['pmarks'] = F['marks'][:]
        elif k == 'out':
            F['out'].append(tuple(x.strip() for x in t.split(':')))
        elif k == 'claim':
            F['claim'] += split(t)
        elif k in ('unless', 'excluding', 'needless'):
            for it in t.split('|'):
                if '+-' in it:
                    a, b = it.rsplit('+-', 1)
                    F['unl'] += [a + b, a + ' -(' + b + ')']
                else:
                    F['unl'].append(it)
            F['kind'] += [k] * (len(F['unl']) - len(F['kind']))
        elif k == 'exactly':
            F['exactly'] += split(t)
        elif k in ('case', 'identity'):
            F['cases'].append((k, t))
        elif k == 'proof':
            _, i = body(i)
        else:
            assert k in ('formula', 'leaves', 'rare', 'generator', 'import', 'unused', 'test'), 'unknown keyword ' + k
    return F


def find(i):
    return glob.glob(ROOT + '/catalogue/*/' + i + '.formula')[0]


def run(F, lines, env, top, special, ghosts, pref=None, ghostall=False):
    """env: dict name->value; special(name, kind, text, env) gives oracle values"""
    for c in lines:
        g = ghostall
        if c.startswith('ghost '):
            g = True
            c = c[6:]
        if c.startswith('given '):
            v, eq = c[6:].split(':', 1)
            v = v.strip()
            env[v] = special(pref(v) if pref else v, 'given', eq, env, v)
            continue
        l, r = c.split('=', 1)
        l = l.strip()
        r = r.strip()
        m = re.match(r'(call\s+)?([A-Za-z][-\w]*)\((.*)\)$', r)
        if m and (m[1] or m[2] in F['mac']):
            if m[1]:
                G = read(find(m[2]))
                ps, rs, b = G['pin'], G['pout'], [x for x in G['prog'] if not x.startswith('ghost')]
                FF = G
            else:
                ps, rs, b = F['mac'][m[2]]
                FF = F
            res = [x.strip() for x in l.split(',')]
            e2 = env.copy()
            for q, a in zip(ps, split(m[3])):
                e2[q] = ev(a, env.__getitem__)
            tag = res[0].replace("'", "p")
            pf = lambda v, rs=rs, res=res, tag=tag: (lambda w: pref(w) if pref else w)(
                res[rs.index(v)] if v in rs and res[rs.index(v)] != '_' else v.replace("'", "p") + '_' + tag
            )
            before = set(e2) - {x.split('=')[0].strip() for x in b}
            run(FF, b, e2, False, special, ghosts, pf, g)
            for q, a in zip(rs, res):
                if a != '_':
                    env[a] = e2[q]
            for v in set(e2) - before - set(rs):  # locals are visible by their new names
                env[v.replace("'", "p") + '_' + tag] = e2[v]
            continue
        m = re.match(r'(inv|sqrt|iszero)\((.*)\)$', r)
        if m:
            env[l] = special(pref(l) if pref else l, m[1], m[2], env, l)
            continue
        env[l] = ev(r, env.__getitem__)
        if g:  # a ghost is a letter with its equation
            env[l] = ghosts(pref(l) if pref else l, env[l])


# ---------- what Lean has elaborated
class Refused(Exception):
    pass


def need(c, what):
    if not c:
        raise Refused(what if isinstance(what, str) else 'unexpected term ' + json.dumps(what, ensure_ascii=False)[:120])


FLD = ['v', '𝔽']
lit = lambda n: ['OfNat.ofNat', FLD, ['n', str(n)]]
UNITS = [['Eq', FLD, ['HMul.hMul', FLD, FLD, FLD, lit(n), ['v', v]], lit(1)] for n, v in ((2, 'half'), (3, 'third'))]
unl = lambda v: v[:-1] if v.endswith('_') and v[:-1] in KW else v
signless = lambda op, d: (op, min(d % p, -d % p))


def number(t, ty):
    if t[:2] == ['Neg.neg', ty] and len(t) == 3:
        return -number(t[2], ty)
    need(t[:2] == ['OfNat.ofNat', ty] and len(t) == 3 and t[2][0] == 'n' and int(t[2][1]) < 2**200, t)
    return int(t[2][1])


def items(t):
    out = []
    while t[0] == 'List.cons' and len(t) == 4:
        out.append(t[2])
        t = t[3]
    need(t[0] == 'List.nil' and len(t) == 2, t)
    return out


def chain(t, op):
    return chain(t[1], op) + chain(t[2], op) if t[0] == op and len(t) == 3 else [t]


def value(t, env, ty=FLD):
    """A polynomial over the field, or (for the type of points) an integer combination of points."""
    k, go = t[0], lambda x: value(x, env, ty)
    if k == 'v' and len(t) == 2 and isinstance(t[1], str):
        return env(t[1])
    if k in ('HAdd.hAdd', 'HSub.hSub') and t[1:4] == [ty] * 3 and len(t) == 6:
        return (go(t[4]) + go(t[5]) if k == 'HAdd.hAdd' else go(t[4]) - go(t[5])) % p
    if k == 'Neg.neg' and t[1] == ty and len(t) == 3:
        return -go(t[2]) % p
    if ty != FLD:
        if k == 'HSMul.hSMul' and t[1:4] == [['Int'], ty, ty] and len(t) == 6:
            return number(t[4], ['Int']) * go(t[5]) % p
        need(number(t, ty) == 0, t)
        return 0
    if k == 'HMul.hMul' and t[1:4] == [ty] * 3 and len(t) == 6:
        return go(t[4]) * go(t[5]) % p
    if k == 'HPow.hPow' and t[1:4] == [ty, ['Nat'], ty] and len(t) == 6:
        return pow(go(t[4]), number(t[5], ['Nat']), p)
    return number(t, ty) % p


def relation(t, env, ty=FLD):
    need(t[0] in ('Eq', 'Ne') and t[1] == ty and len(t) == 4, t)
    return signless('=' if t[0] == 'Eq' else '!=', value(t[2], env, ty) - value(t[3], env, ty))


def binders(t, tag, decidable):
    """The binders after the field and its instances, and the body."""
    bs = []
    while t[0] == tag:
        bs.append(t[1:4])
        t = t[4]
    head = [['𝔽', False, ['sort', True]], ['inst', True, ['Field', FLD]]] + [['inst', True, ['DecidableEq', FLD]]] * decidable
    need([[b[0] if not b[1] else 'inst'] + b[1:] for b in bs[: len(head)]] == head, 'the field and its instances differ')
    bs = bs[len(head) :]
    need(not any(b[1] for b in bs), 'further instance binders')
    need(len({unl(b[0]) for b in bs} | {'𝔽'}) == len(bs) + 1, 'a name is bound twice')
    return bs, t


def witness(t):
    """The variables and the body of a statement that something exists over the rationals, with the field renamed."""
    go = lambda t: FLD if t == ['Rat'] else [go(x) for x in t] if isinstance(t, list) else t
    need('𝔽' not in json.dumps(t, ensure_ascii=False), 'a name is bound twice')
    t, bs = go(t), []
    while t[0] == 'Exists' and len(t) == 3 and t[2][0] == 'lam' and t[2][2:4] == [False, t[1]]:
        bs.append(t[2][1:4])
        t = t[2][4]
    need(len({unl(b[0]) for b in bs}) == len(bs), 'a name is bound twice')
    return bs, t


def slp(t, env):
    k, a = t[0].replace('NistP.Expr.', '', 1), t[1:]
    need(t[0] != k and len(a) == dict(var=1, const=1, neg=1, sq=1, add=2, sub=2, mul=2, smul=2).get(k), t)
    if k == 'var':
        need(number(a[0], ['Nat']) < len(env), 'a line reads a later value')
        return env[number(a[0], ['Nat'])]
    if k in ('const', 'smul'):
        return number(a[0], ['Int']) * (slp(a[1], env) if k == 'smul' else 1) % p
    x, y = slp(a[0], env), slp(a[-1], env) if len(a) > 1 else 0
    return dict(neg=-x, sq=x * x, add=x + y, sub=x - y, mul=x * y)[k] % p


def rel(s, env):
    l, r = re.split('!=|=', s)
    return signless('!=' if '!=' in s else '=', ev(l, env) - ev(r, env))


camel = lambda s: ''.join(w[:1].upper() + w[1:] for w in s.split('-'))
issues, info, D, seen = [], Counter(), {}, set()


def entry(name, module, theorem):
    need(name in D, name + ' is missing')
    d = D[name]
    seen.add(name)
    need(d['module'] == module and d['theorem'] == theorem, name + ' is of another kind or in another module')
    extra = set(d['axioms']) - {'propext', 'Classical.choice', 'Quot.sound'}
    if extra:
        issues.append('%s: axioms %s' % (name, sorted(extra)))
    return d['tree']


def reps(path, module):
    R, cur = {}, None
    for s in open(path):
        s = s.split('#')[0].strip()
        k, _, t = s.partition(' ')
        if k == 'rep':
            cur = []
            R[t.split()[0]] = (t.split()[1:], cur, None)
        elif k == 'infinity':
            n = list(R)[-1]
            cur = []
            R[n] = R[n][:2] + (cur,)
        elif k == 'nonzero':
            cur += [signless('!=', v) for v in atoms(t, lambda v: H(v, 'r'))]
        elif s and k not in ('title', 'sample', 'set'):
            cur.append(rel(re.sub(r'\s+for\s+\S+$', '', s), lambda v: H(v, 'r')))
    for n, (coords, fin, inf) in R.items():
        try:
            bs, t = binders(entry('NistP.Rep.' + n, module, False), 'lam', False)
            a, b, env = ['v', 'a'], ['v', 'b'], lambda v: H(unl(v), 'r')
            pt, P = ['NistP.Pt', FLD, a, b], ['v', bs[2][0]]
            need([(unl(x[0]), x[2]) for x in bs] == [('a', FLD), ('b', FLD), (P[1], pt)] + [(c, FLD) for c in coords], 'coordinates differ')
            if inf is not None:
                need(t[0] == 'Or' and len(t) == 3, t)
                c, t = chain(t[1], 'And'), t[2]
                need(c[0] == ['Eq', pt, P, ['OfNat.ofNat', pt, ['n', '0']]], c[0])
                need(Counter(relation(x, env) for x in c[1:]) == Counter(inf), 'conditions at infinity differ')
            for v in 'xy':
                need(t[:2] == ['Exists', FLD] and len(t) == 3 and t[2][:4] == ['lam', v, False, FLD], t)
                t = t[2][4]
            c = chain(t, 'And')
            need(c[0] == ['NistP.IsAff', FLD, a, b, P, ['v', 'x'], ['v', 'y']], c[0])
            need(Counter(relation(x, env) for x in c[1:]) == Counter(fin), 'conditions differ')
            info['coordinate systems'] += 1
        except Refused as e:
            issues.append('Rep.%s: %s' % (n, e))
    return set(R)


def one(path):
    fam, fid = path.split('/')[-2], os.path.basename(path)[:-8]
    ns, module, F = 'NistP.Formulas.' + fid.replace('-', '_'), 'NistP.Formulas.%s.%s' % (camel(fam), camel(fid)), read(path)

    def base(v):
        v = unl(v)
        if v in ('half', 'third'):
            return pow(2 if v == 'half' else 3, -1, p)
        return ev(F['curve'], base) if v == 'a' and F['curve'] else H(v, 's')

    # a run of the formula: results, side conditions and ghosts by their computed values
    class Env(dict):
        __missing__ = staticmethod(base)
        copy = lambda self: Env(self)

    env, extra, sides, ghosts = Env(), [], [], set()

    def special(name, kind, text, e, loc):
        extra.append(name)
        e = Env(e, **{loc: base(name)})
        sides.append((kind, name, ev(text, e.__getitem__)) if kind in ('inv', 'iszero') else
                     rel(text if kind == 'given' else loc + '^2 = ' + text, e.__getitem__))
        return base(name)

    def ghost(name, v):
        ghosts.add(signless('=', base(name) - v))
        return base(name)

    run(F, F['prog'], env, True, special, ghost)
    prog = entry(ns + '.prog', module, False)
    need(prog[0] == 'NistP.Slp.mk' and len(prog) == 4, prog)
    lines, outs = items(prog[2]), [number(x, ['Nat']) for x in items(prog[3])]
    info['programs'] += 1
    for x in F['nz'] + F['wh'] + F['exactly'] + [r.split(None, 1)[1] for _, r in F['ins']] + ([F['curve']] if F['curve'] else []):
        need(not set(names(x)) & (set(env) - set(F['pin'])), 'hypothesis on a computed value: ' + x)

    for r in [r for _, r in F['ins'] + F['out']] + [x.split(':')[1] for _, t in F['cases'] for x in split(t.partition('->')[2]) if ':' in x]:
        need(r.split()[0] in known, 'the coordinate system %s has no definition in the files' % r.split()[0])
    pts, values = {}, []
    penv = lambda v: 0 if v == 'O' else pts[v] if v in pts else H('P' + v, 's')
    for a, b in F['let']:
        pts[a] = ev(b, penv)
    frep = lambda pt, r: ('rep', r.split()[0], ev(pt, penv), atoms(r.split(None, 1)[1], base))
    concl = lambda xs: [frep(*x.split(':')) if ':' in x else rel(x, base) for x in xs]
    clause = lambda s: tuple(sorted(rel(x, penv) for x in s.split(' and ')))
    given = [frep(a, r) for a, r in F['ins']] + [signless('!=', v) for z in F['nz'] for v in atoms(z, base)] + [rel(w, base) for w in F['wh']]
    want = {}
    if F['out'] or F['claim']:
        want['correct'] = (True, [('not', clause(u)) for u in F['unl']], [frep(*o) for o in F['out']] + concl(F['claim']))
    for k, (kind, t) in enumerate(F['cases'], 1):
        a, _, b = t.partition('->')
        if kind == 'identity':
            a, b = (a, b) if b else ('', a)
            need(not set(names(a.replace(',', '+'))) & (set(env) - set(F['pin'])), 'hypothesis on a computed value: ' + a)
            want['case%d' % k] = (False, [rel(x, base) for x in split(a)], concl(split(b)))
        else:
            alts = F['unl'] if a.strip() == 'exceptional' else [a]
            want['case%d' % k] = (True, [('or', tuple(sorted(clause(u) for u in alts)))], concl(split(b)))
    of = lambda *ks: [clause(u) for u, k in zip(F['unl'], F['kind']) if k in ks]
    exact = module.replace('.Formulas.', '.Formulas.Exact.', 1)
    if F['unl'] and len(ARGS) > 1 and exact not in MODULES:
        info['without the theorems on exactness'] += 1
    elif F['unl']:
        says = want['correct'][2]
        if of('unless'):
            want['fails'] = (True, [('or', tuple(sorted(of('unless'))))], says)
        if of('needless'):
            want['sharp'] = (True, [('not', c) for c in of('unless', 'excluding')], says)
        if of('excluding'):
            want['exactly'] = (True, [('or', tuple(sorted(of('excluding'))))], says)
        for k, i in enumerate([i for i, k in enumerate(F['kind']) if k == 'excluding'], 1):
            met = [('not', (('=' if op == '!=' else '!=', d),)) for op, d in clause(F['unl'][i])]
            want['right%d' % k] = (True, met, says)
            want['wrong%d' % k] = (True, met + [('not', clause(u)) for u in F['unl'][:i] + F['unl'][i + 1 :]], says)
    have = {n[len(ns) + 1 :] for n in D if n.startswith(ns + '.')} - {'prog', 'rounds', 'cost'}
    need(have == set(want), 'theorems differ: %s in Lean, %s in the formula' % (sorted(have), sorted(want)))
    need(want, 'nothing is stated, so that the program cannot be compared')

    inputs, bound = [], []

    def theorem(name, points, hyps, conclusion):
        kind = name.rstrip('0123456789')
        tree = entry(ns + '.' + name, module if kind in ('correct', 'case') else exact, True)
        if kind in ('right', 'wrong'):      # the hypotheses of correct on the inputs, all of them; the case; the statements
            bs, con = witness(tree)
            parts, n = chain(con, 'And'), len(conclusion) if kind == 'right' else 1
            need(bs == bound, 'the variables are not those of correct')
            need(all(t in parts[:-n] for t in inputs + [u for u in UNITS if [u[2][5][1], False, FLD] in bs]), 'hypotheses differ')
            need(not F['curve'] or ['a', False, FLD] not in bs, 'curve differs')
            bs += [[None, False, t] for t in parts[:-n] + [['Ne', FLD, lit(k), lit(0)] for k in (2, 3)]]
            con = parts[-1]
            for t in reversed(parts[-n:-1]):
                con = ['And', t, con]
        else:
            bs, con = binders(tree, 'pi', True)
        if kind in ('fails', 'wrong'):
            need(con[0] == 'Not' and len(con) == 2, 'conclusion differs')
            con = con[1]
        if kind == 'exactly':
            need(con[0] == 'Iff' and len(con) == 3, 'conclusion differs')
            con, when = con[1:]
        if kind == 'correct':
            bound.extend(b for b in bs if b[2] == FLD or b[2][0] == 'NistP.Pt')
            inputs.extend(b[2] for b in bs if b[2] != FLD and b[2][0] != 'NistP.Pt' and b[2] not in [['Ne', FLD, lit(k), lit(0)] for k in (2, 3)]
                          and (b[2][0].startswith('NistP.Rep.') or b[2][1] in (FLD, ['List', FLD])))
        fields = {b[0] for b in bs if b[2] == FLD}
        pbs = [b for b in bs if b[2][0] == 'NistP.Pt']
        need([unl(b[0]) for b in pbs] == ([a for a, _ in F['ins']] if points else []), 'points differ')

        def only(allowed, env):
            def f(v):
                need(v in allowed, v + ' is no variable of this kind')
                return env(v)
            return f
        fe, pe = only(fields, base), only({b[0] for b in pbs}, lambda v: H('P' + unl(v), 's'))

        def curve(ty):
            need(ty[:2] == ['NistP.Pt', FLD] and len(ty) == 4 and [value(x, fe) for x in ty[2:]] == [base('a'), base('b')], 'curve differs')
            return ty

        def statement(t):
            if not t[0].startswith('NistP.Rep.'):
                return relation(t, fe)
            need(t[1] == FLD, t)
            return ('rep', t[0][10:], value(t[4], pe, curve(['NistP.Pt'] + t[1:4])), tuple(value(x, fe) for x in t[5:]))
        literals = lambda t: tuple(sorted(relation(x, pe, curve(x[1])) for x in chain(t, 'And')))
        rest = [b[2] for b in bs if b[2] != FLD and not (b in pbs and curve(b[2]))]
        evals = [t for t in rest if t[:2] == ['Eq', ['List', FLD]]]
        need(len(evals) == 1 and len(evals[0]) == 4 and evals[0][2][:3] == ['NistP.Slp.eval', FLD, [ns + '.prog']] and len(evals[0][2]) == 4, 'the run of the program differs')
        I, O = items(evals[0][2][3]), items(evals[0][3])
        L, n = [value(x, fe) for x in I], len(F['pin']) + len(extra)
        need(L[:n] == [base(v) for v in F['pin'] + extra] and I[n:] in ([], [['v', 'half']], [['v', 'third']], [['v', 'half'], ['v', 'third']]), 'inputs differ')
        need(number(prog[1], ['Nat']) == len(I) and len(outs) == len(O) and all(x[0] == 'v' and x[1] in fields for x in O), 'results differ')
        O = [x[1] for x in O]
        need([unl(v) for v in O[: len(F['pout'])]] == F['pout'] and len(set(O)) == len(O), 'results differ')
        need(all(unl(v) in env and unl(v) not in F['pin'] + extra for v in O), 'a result is no computed value')
        for x in lines:
            L.append(slp(x, L))
        need(all(L[j] == env[unl(v)] for v, j in zip(O, outs)), 'the program differs')
        values[:] = L
        computed = dict(zip(O, [L[j] for j in outs]))
        ce = lambda v: computed[v] if v in computed else fe(v)
        got = Counter()
        for t in rest:
            if t is evals[0]:
                continue
            rhs = t[3] if t[:2] == ['Eq', FLD] and len(t) == 4 and t[2][0] == 'v' and t[2][1] in fields else ['']
            if rhs[:2] == ['Inv.inv', FLD] and len(rhs) == 3:
                got['inv', unl(t[2][1]), value(rhs[2], ce)] += 1
            elif rhs[:2] == ['ite', FLD] and len(rhs) == 5 and rhs[2][:2] == ['Eq', FLD] and len(rhs[2]) == 4:
                need([number(x, FLD) for x in (rhs[2][3], rhs[3], rhs[4])] == [0, 1, 0], rhs)
                got['iszero', unl(t[2][1]), value(rhs[2][2], ce)] += 1
            elif t[0].startswith('NistP.Rep.'):
                got[statement(t)] += 1
            elif t[0] in ('Eq', 'Ne') and t[1] == FLD:
                r = relation(t, ce)
                if r in sides:
                    got[r] += 1
                elif r not in ghosts and t not in UNITS:
                    got[relation(t, fe)] += 1
            elif kind in ('case', 'fails', 'exactly'):
                got['or', tuple(sorted(literals(x) for x in chain(t, 'Or')))] += 1
            elif t[0] == 'Not' and len(t) == 2:
                got['not', literals(t[1])] += 1
            else:
                op, d = relation(t, pe, curve(t[1]))
                got['not', (('=' if op == '!=' else '!=', d),)] += 1
        exp = Counter([('!=', 2), ('!=', 3)] + (given if points else []) + sides + hyps)
        need(exp == got, 'hypotheses differ: %d only in Lean, %d only in the formula' % (len(got - exp), len(exp - got)))
        need(Counter(statement(x) for x in chain(con, 'And')) == Counter(conclusion), 'conclusion differs')
        need(kind != 'exactly' or Counter(relation(x, fe) for x in chain(when, 'And')) == Counter(concl(F['exactly'])), 'conditions differ')
        info['theorems'] += 1

    for name, w in want.items():
        try:
            theorem(name, *w)
        except Refused as e:
            issues.append('%s.%s: %s' % (fid, name, e))

    if COSTS:
        t, nat = entry(ns + '.cost', 'NistP.Formulas.Costs', True), lambda x: number(x, ['Nat'])
        need(t[0] == 'Eq' and len(t) == 4 and t[2][:2] == ['NistP.Slp.cost', [ns + '.prog']] and len(t[2]) == 3, 'cost: not that of this program')
        need(t[3][0] == 'Option.some' and t[3][2][0] == t[3][2][4][0] == 'Prod.mk', t)
        m, sq, c = nat(t[3][2][3]), nat(t[3][2][4][3]), nat(t[3][2][4][4])
        k = Counter({y: int(x) for x, y in re.findall(r'(\d+) *(D\d*|[MSC])', F['cost'])})
        d = sum(n * int(y[1:] or 2) for y, n in k.items() if y[0] == 'D')
        need(m + sq == k['M'] + k['S'] + d and m >= k['M'] and sq >= k['S'] and c == k['C'], 'cost: the numbers differ')
        need(all(x[0] == 'Prod.mk' and len(x) == 5 for x in items(t[2][2])), t)
        small = set(F['mask']) | {s[1] for s in sides if s[0] == 'iszero'}
        kinds = ['const' if v in F['const'] + ['a', 'b'] else 'small' if v in small else 'value' for v in F['pin'] + extra]
        kinds += ['small'] * (nat(prog[1]) - len(kinds))      # 1/2 and 1/3
        need([x[3] for x in items(t[2][2]) for _ in range(nat(x[4]))] == [['NistP.Kind.' + x] for x in kinds], 'cost: the kinds of the inputs differ')
        info['costs'] += 1
    cost = {x.strip()[-1]: int(x.strip()[:-1]) for x in F['cost'].split('+') if x.strip()[-1] in 'MS'}
    marked = any(m is not None for m in F['pmarks'])
    if not (marked and F['lanes'] and len(cost) == len(F['cost'].split('+'))):
        need(ns + '.rounds' not in D, 'a schedule in Lean that the formula does not have')
        info['with marks, without a proved schedule'] += marked
        return
    if not SCHEDULES:
        return
    t = entry(ns + '.rounds', 'NistP.Formulas.Schedules', True)
    need(t[:2] == ['Eq', ['Bool']] and t[3:] == [['Bool.true']] and t[2][0] == 'NistP.Schedule.fits' and len(t[2]) == 5, t)
    s, q, m, sq = t[2][1:]
    need(q == [ns + '.prog'] and s[0] == 'NistP.Schedule.mk' and len(s) == 6, 'the schedule is not one of this program')
    need([number(m, ['Nat']), number(sq, ['Nat'])] == [cost.get('M', 0), cost.get('S', 0)], 'schedule: the cost differs')
    real = [(c.split('=')[0].strip(), r) for c, r in zip(F['prog'], F['pmarks']) if not c.startswith('ghost ')]
    n = number(prog[1], ['Nat'])
    need(values and not extra and values[n:] == [env.get(v) for v, _ in real], 'schedule: the lines are not those of the file')
    periodic = bool(F['rounds']) and F['rounds'][-1] == 'periodic'
    depth = int(F['rounds'][0]) if F['rounds'] else max(r or 0 for _, r in real)
    need([number(x, ['Nat']) for x in s[1:3]] == [int(F['lanes'][0]), depth], 'schedule: width or depth differs')
    need([number(x, ['Int']) for x in items(s[3])] == [r or 0 for _, r in real], 'schedule: the marks differ')
    need(number(s[4], ['Nat']) == n - len(F['pin']), 'schedule: other inputs than 1/2 and 1/3 are taken as constants')
    need(s[5][0] == ('Option.some' if periodic else 'Option.none'), 'schedule: a loop on one side only')
    need(not periodic or [v + "'" for v in F['pin'][: len(outs)]] == F['pout'], 'schedule: the results are not the inputs of the next turn')
    info['schedules'] += 1


if DUMP:
    dump = open(DUMP).read()
else:
    lake = lambda *a: subprocess.run([os.environ.get('LAKE', 'lake'), *a], cwd=os.path.join(os.path.dirname(HERE), 'proofs'),
                                     stdout=subprocess.PIPE, text=True, check=True).stdout
    try:
        lake('build', 'NistP.Formulas.All')  # so that the compiled files are those of the sources
    except subprocess.CalledProcessError as e:
        sys.exit(e.stdout[-4000:])
    dump = lake('env', 'lean', '--run', 'scripts/DumpFormulas.lean')
D = {d['name']: d for d in map(json.loads, dump.splitlines())}
MODULES = D.pop('modules')['module']
for c, m in (('Pt', 'Spec.Short'), ('IsAff', 'Spec.Short'), ('short', 'Spec.Short'), ('Slp.eval', 'Formulas.Slp')):
    if D.pop('NistP.' + c)['module'] != 'NistP.' + m:
        issues.append(c + ' is defined in another module')
SCHEDULES = len(ARGS) < 2 or 'NistP.Schedule.fits' in D
if SCHEDULES and D.pop('NistP.Schedule.fits', {}).get('module') != 'NistP.Formulas.Rounds':
    issues.append('Schedule.fits is missing or defined in another module')
COSTS = len(ARGS) < 2 or 'NistP.Slp.cost' in D
if COSTS and D.pop('NistP.Slp.cost', {}).get('module') != 'NistP.Formulas.Cost':
    issues.append('Slp.cost is missing or defined in another module')
chosen = lambda path: len(ARGS) < 2 or ARGS[1] in path
known = reps(ROOT + '/reps.txt', 'NistP.Formulas.Repr')
for path in sorted(glob.glob(ROOT + '/catalogue/*/reps.txt')):
    module = 'NistP.Formulas.%s.Repr' % camel(path.split('/')[-2])
    if len(ARGS) < 2 or any(d['module'] == module for d in D.values()):
        known |= reps(path, module)
for path in sorted(filter(chosen, glob.glob(ROOT + '/catalogue/*/*.formula'))):
    try:
        one(path)
    except Exception as e:
        issues.append('%s: %s' % (os.path.basename(path)[:-8], e if isinstance(e, Refused) else 'cannot be read: ' + repr(e)))
if not info['programs']:
    issues.append('no formula was compared')
if len(ARGS) < 2 and not issues:
    issues += [n + ' is in Lean and in no file' for n in sorted(set(D) - seen)]
print('\n'.join(issues + [', '.join('%d %s' % (v, k) for k, v in info.items()) + '; %d differences' % len(issues)]))
sys.exit(bool(issues))
