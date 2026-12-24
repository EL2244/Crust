#!/usr/bin/env python3
"""gen_spec.py [-o DIR] FILE.lean[:THEOREM] ..: the rule (Link.Spec) of a theorem about a formula, with its proof.

The theorem (default: correct) has the shape that gen_lean.py writes: field variables, points, hypotheses on
coordinate systems, equations, the run of the program (if any), exceptional cases; then the conclusions.
FILE.lean:THEOREM:A,B/C,D takes the points of each group with the sign of one bit (E.tw): the rule <name>_signed.
A star after a point gives the premise about it another number (E.alias).
Writes DIR/<Name>.lean for the rule and DIR/Rep/<System>.lean for each coordinate system.
Without arguments: all rules that rules.txt lists, into NistP/Models/Specs."""
import os, re, sys, zlib

HERE = os.path.dirname(os.path.abspath(__file__))
TOKEN = re.compile(r"\s*(\(-?\d+ : [ℤ𝔽F]\)|\d+|[^\W\d][\w.]*'*|[-+*^()•])")


def rep_id(name):
    return 1024 + zlib.crc32(name.encode()) % 2**20


class Parser:
    """Expressions: ('n', k) ('v', name) ('+', l, r) ('-', l, r) ('neg', e) ('*', l, r) ('^', e, k)."""
    def __init__(s, text):
        s.t, i, text = [], 0, text.strip()
        while i < len(text):
            m = TOKEN.match(text, i)
            if not m:
                raise ValueError('cannot read %r' % text[i:])
            s.t.append(m.group(1))
            i = m.end()
        s.i = 0

    def peek(s):
        return s.t[s.i] if s.i < len(s.t) else None

    def take(s):
        s.i += 1
        return s.t[s.i - 1]

    def expr(s):
        e = s.term()
        while s.peek() in ('+', '-'):
            e = (s.take(), e, s.term())
        return e

    def term(s):
        e = s.signed()
        while s.peek() in ('*', '•'):
            s.take()
            e = ('*', e, s.signed())
        return e

    def signed(s):
        if s.peek() == '-':
            s.take()
            return ('neg', s.power())
        return s.power()

    def power(s):
        e = s.atom()
        if s.peek() == '^':
            s.take()
            e = ('^', e, int(s.take()))
        return e

    def atom(s):
        t = s.take()
        if t == '(':
            e = s.expr()
            assert s.take() == ')'
            return e
        m = re.match(r'\(?(-?\d+)', t)
        return ('n', int(m.group(1))) if m else ('v', t)


def expr(text):
    p = Parser(text)
    e = p.expr()
    assert p.peek() is None, text
    return e


def atoms(text):
    p, out = Parser(text), []
    while p.peek() is not None:
        a = p.i
        out.append((p.atom(), ' '.join(p.t[a:p.i])))
    return out


def lin(e):
    """A combination of points as {name: integer}."""
    t = e[0]
    if t == 'v':
        return {e[1]: 1}
    if t == 'n':
        assert e[1] == 0
        return {}
    if t == 'neg':
        return {p: -c for p, c in lin(e[1]).items()}
    if t == '*':
        return {p: e[1][1] * c for p, c in lin(e[2]).items()}
    u, v = lin(e[1]), lin(e[2])
    r = {p: u.get(p, 0) + (1 if t == '+' else -1) * v.get(p, 0) for p in list(u) + list(v)}
    return {p: c for p, c in r.items() if c}


def number(e):
    if e[0] == 'n':
        return e[1]
    if e[0] == 'neg' and number(e[1]) is not None:
        return -number(e[1])


def data(e, idx, raw=False):
    """The Expr value, or (raw) the term that Expr.eval unfolds to."""
    t, s = e[0], lambda x: data(x, idx, raw)
    two = lambda n, o, x, y: '(%s %s %s)' % (x, o, y) if raw else '(.%s %s %s)' % (n, x, y)
    num = lambda c: '((%d : ℤ) : 𝒞.F)' % c
    if number(e) is not None:
        return num(number(e)) if raw else '(.const (%d))' % number(e)
    if t == 'v':
        if e[1] == 'a' and 'a' not in idx:
            return s(('n', -3))
        return e[1] if raw else '(.var %d)' % idx[e[1]]
    if t in '+-':
        return two('add' if t == '+' else 'sub', t, s(e[1]), s(e[2]))
    if t == 'neg':
        return '(-%s)' % s(e[1]) if raw else '(.neg %s)' % s(e[1])
    if t == '*':
        c = number(e[1])
        if c is not None:
            return '(%s * %s)' % (num(c), s(e[2])) if raw else '(.smul (%d) %s)' % (c, s(e[2]))
        return two('mul', '*', s(e[1]), s(e[2]))
    if e[2] == 1:
        return s(e[1])
    h = s(('^', e[1], e[2] // 2))
    r = '(%s * %s)' % (h, h) if raw else '(.sq %s)' % h
    return two('mul', '*', s(e[1]), r) if e[2] % 2 else r


def groups(text):
    """The binders of a theorem and what follows them."""
    out, i = [], 0
    while True:
        while text[i].isspace():
            i += 1
        if text[i] not in '({[':
            return out, text[i:]
        d, j = 0, i
        while True:
            d += text[j] in '({['
            d -= text[j] in ')}]'
            j += 1
            if d == 0:
                break
        out.append(text[i:j])
        i = j


class Statement:
    """A fact: its system, point, arguments, and the Lean text of the proposition."""
    def __init__(s, text):
        s.text = text = ' '.join(text.split())
        m = re.match(r"((?:Rep\.)?[A-Z]?\w*|Over) (\((.*?) : Pt .*? b\)|\(.*?\)(?= )|[^\s(]+) ?(.*)", text)
        if text.startswith(('Rep.', 'Over ')):
            s.rep, pt = m.group(1), m.group(3) or m.group(2)
            s.pt, s.pt_text, s.args = lin(expr(pt)), pt, atoms(m.group(4))
        elif ' ≠ ' in text:
            l, r = text.split(' ≠ ')
            l = l if r == '0' else '%s - (%s)' % (l, r)
            s.rep, s.pt, s.pt_text, s.args, s.sub = 'nz', {}, '0', [(expr(l), l)], r != '0'
        else:
            s.rep, s.pt, s.pt_text, s.args = 'eq', {}, '0', [(expr(x), x) for x in text.split(' = ')]

    def short(s):
        return s.rep.replace('Rep.', '').replace('Over', 'over')

    def id(s):
        return {'eq': 0, 'nz': 1}.get(s.rep) if s.rep in ('eq', 'nz') else rep_id(s.short())

    def pat(s, idx, pts):
        head = '%d' % s.id() if s.bit is None else 'twId %d%s, bits := [.bit %d]' % (s.id(), ' + 4194304' * s.other, s.bit)
        return '{ rep := %s, pt := %s, args := [%s] }' % (head, plin(s.pt, pts), ', '.join(data(a, idx) for a, _ in s.args))

    def sign(s, group, other):
        s.other = bool(s.pt) and set(s.pt) <= other
        s.bit, s.text, s.pt_text = bit_of(s.pt, group), signed(s.text, group), signed(s.pt_text, group)

    def rule(s, name):
        return 'h_%s.%s' % (s.short(), name) if s.bit is None else "a_%s.%s_tw'" % (s.short(), name) if s.other else 'w_%s.%s_tw' % (s.short(), name)

    def bridges(s, idx):
        pt = '(show (0 : 𝒞.Point) = 0 from rfl)' if not s.pt and s.pt_text == '0' else \
            '(show (%s : 𝒞.Point) = %s by module)' % (raw_lin(s.pt, s.bit), s.pt_text)
        pf = 'rfl'
        for a, t in reversed(s.args):
            pf = '(cc %s %s)' % ('rfl' if a[0] == 'v' and a[1] in idx else '(by push_cast; ring)', pf)
        lists = ['[%s]' % ', '.join(x) for x in ([data(a, idx, True) for a, _ in s.args], [field(t, idx) for _, t in s.args])]
        return pt, '(show (%s : List 𝒞.F) = %s from %s)' % (lists[0], lists[1], pf)


def field(text, idx):
    text = text.replace('𝔽', '𝒞.F').replace(': F)', ': 𝒞.F)')
    return text if 'a' in idx else re.sub(r"(?<![\w.'])a(?![\w'])", '(-3 : 𝒞.F)', text)


def plin(v, pts):
    return '[%s]' % ', '.join('(%d, %d)' % (c, pts.index(p)) for p, c in v.items())


def bit_of(v, group):
    g = {group.get(p) for p in v}
    assert len(g) <= 1, 'points of different signs meet'
    return g.pop() if g else None


def signed(text, group):
    return re.sub(r"(?<![\w.'])[^\W\d]\w*'*", lambda m: '(sg [y₀.testBit %d] • %s)' % (group[m.group()], m.group())
                  if m.group() in group else m.group(), text)


def raw_lin(v, bit=None):
    if bit is not None:
        return 'sg [y₀.testBit %d] • (%s)' % (bit, raw_lin(v))
    r = '0'
    for p, c in reversed(list(v.items())):
        r = '(%d : ℤ) • %s + %s' % (c, p, r if r == '0' else '(%s)' % r)
    return r


def destruct(name, h, n, vs):
    s = '  change %s.length = %d at %s\n' % (name, n, h)
    for v in vs:
        s += '  obtain ⟨%s, %s, rfl, ℓ⟩ := cons_of_len %s; clear %s; rename_i %s\n'.replace('ℓ', '_') % (v, name, h, h, h)
    return s + '  obtain rfl := List.length_eq_zero_iff.1 %s\n' % h


def anon(xs):
    return 'trivial' if not xs else xs[0] if len(xs) == 1 else '⟨%s⟩' % ', '.join(xs)


def rep_file(st, root):
    name, n = st.short(), len(st.args)
    where, finite = 'NistP.Formulas.Over', True
    if st.rep != 'Over':
        for d, _, fs in sorted(os.walk(os.path.join(root, 'NistP'))):
            if 'Repr.lean' in fs:
                m = re.search(r'def %s \(.*?:=\n(.*)' % name, open(os.path.join(d, 'Repr.lean')).read())
                if m:
                    where, finite = os.path.relpath(d, root).replace('/', '.') + '.Repr', m.group(1).strip().startswith('∃')
    s = '-- Generated by gen_spec.py. Do not edit.\nimport NistP.Models.Link.Interp\nimport %s\n\nnamespace NistP.Link\n\n' % where
    s += 'def E.%s (C : Curve) : Entry C where\n  id := %d\n  pred := fun _ Q a => uncurry %d (%s Q) a\n' % (name, st.id(), n, st.rep)
    if finite:
        s += '  fin := true\n  hfin := fun _ _ Q a h => by\n'
        s += '    match a, h with\n    | [%s], ⟨_, _, h, _⟩ => exact h.ne_zero\n' % ', '.join('_' * n)
    return s + '\ndef Id.%s : Nat := %d\n\nend NistP.Link\n' % (name, st.id())


def generate(arg, out):
    path, thm, twist = (arg.split(':') + ['', ''])[:3]
    thm = '' if thm == 'correct' else thm
    group = {p.rstrip('*'): g for g, ps in enumerate(twist.split('/')) for p in ps.split(',') if p}
    other = {p[:-1] for p in re.split('[,/]', twist) if p.endswith('*')}
    src = open(path).read()
    root = os.path.abspath(path)
    root = root[:root.rindex('/NistP/')]
    module = os.path.relpath(os.path.abspath(path), root)[:-5].replace('/', '.')
    at = re.search(r'^theorem %s\s' % re.escape(thm or 'correct'), src, re.M)
    space = re.findall(r'^namespace (\S+)', src[:at.start()], re.M)
    full = '.'.join(space + [thm or 'correct'])
    binders, rest = groups(src[at.end():])
    concl = ' '.join(rest[1:rest.index(':=')].split())
    vs, pts, pre, forbid, ins, outs, call, defined, prog = [], [], [], [], None, [], [], [], 'noProg'
    for b in binders:
        name, _, t = b[1:-1].partition(' : ')
        t = ' '.join(t.split())
        if b[0] == '{':
            if t.startswith('Pt'):
                assert t in ('Pt a b', 'Pt (-3 : 𝔽) b', 'Pt (-3 : F) b'), 'the curve is not y^2 = x^3 - 3 x + b'
                pts += name.split()
            else:
                vs += [v for v in name.split() if v not in ('a', 'b')]
        elif name in ('h₂', 'h2'):
            call.append('(two_ne 𝒞)')
        elif name in ('h₃', 'h3'):
            call.append('(three_ne 𝒞)')
        elif name == 'ε':
            m = re.match(r'(\S+)\.eval \[(.*)\] = \[(.*)\]', t)
            prog, ins, outs = '.'.join(space + [m.group(1)]), m.group(2).split(', '), m.group(3).split(', ')
            call.append('hR')
        elif name.startswith('ξ'):
            l, r = t.split(' ≠ ') if ' ≠ ' in t and not t.startswith('¬') else re.match(r'¬ \((.*?) = (.*?)( ∧ .*)?\)$', t).group(1, 2)
            v = lin(('-', expr(l), expr(r)))
            bit, f = bit_of(v, group), 'f%d' % len(forbid)
            pf = '(ne_of_lin %s (by show (%s : 𝒞.Point) = %s - (%s); module))' % (
                f if bit is None else '(sg_smul_ne [y₀.testBit %d] %s)' % (bit, f), raw_lin(v, bit), signed(l, group), signed(r, group))
            call.append('(fun h => %s h.1)' % pf if t.startswith('¬') else pf)
            forbid.append(v)
        elif name.startswith('ε_') and ins is not None:
            defined.append(Statement(t))
            call.append('rfl')
        elif name.startswith('γ'):
            raise ValueError('inverses, roots and tests are not supported')
        else:
            call.append('π%d' % len(pre))
            pre.append(Statement(t))
    hidden = []
    if concl.startswith('∃'):
        h, _, concl = concl[1:].partition(',')
        hidden = h.split()
    post = [Statement(x) for x in concl.split(' ∧ ')]
    named = [d.args[0][1] for d in defined]
    fixed, args = [], []
    for i, v in enumerate(ins if ins is not None else [v for v in vs if v not in named]):
        if v in vs and v not in args:
            args.append(v)
        else:       # a constant, or a variable that is given twice
            args.append('κ%d' % i)
            fixed.append(Statement('κ%d = %s' % (i, v)))
    ghosts = [v for v in vs if v not in args + outs + named]
    idx = {v: i for i, v in enumerate(args + ghosts + outs + named + hidden)}
    reps = {st.short(): st for st in pre + post + fixed + defined}
    for st in pre + post + fixed + defined:
        st.sign(group, other if st in pre else set())
    plain = {st.short() for st in pre + post + fixed + defined if st.bit is None}
    turned = {st.short() for st in pre + post if st.bit is not None}
    name = ''.join(w[:1].upper() + w[1:] for w in re.split('[._]', thm)) if thm else module.split('.')[-1]
    ns = thm.replace('.', '_') if thm else space[-1].split('.')[-1]
    if group:
        name, ns = name + 'Signed', ns + '_signed'
    s = '-- Generated by gen_spec.py from %s. Do not edit.\nimport %s\nimport NistP.Models.Link.%s\n' % (full, module, 'Picks' if group else 'Interp')
    s += ''.join('import NistP.Models.Specs.Rep.%s\n' % (r[0].upper() + r[1:]) for r in reps if r not in ('eq', 'nz'))
    s += '\nset_option linter.unusedVariables false\nset_option linter.unusedTactic false\nset_option maxRecDepth 100000\n\n'
    s += 'namespace NistP.Link.Specs.%s\n\n' % ns
    s += '/-- Arguments: %s. Ghosts: %s. Results: %s. New ghosts: %s. Points: %s. -/\n' % tuple(
        ' '.join(x) or 'none' for x in (args, ghosts, outs, named + hidden, pts))
    lst = lambda xs: '[%s]' % ',\n    '.join(xs)
    s += 'def spec : Spec where\n  nArg := %d\n  nOut := %d\n  nG := %d\n  nH := %d\n  nPt := %d\n  nBit := %d\n' % (
        len(args), len(outs), len(ghosts), len(named + hidden), len(pts), len(set(group.values())))
    s += '  pre := %s\n  forbid := [%s]\n  post := %s\n\n' % (
        lst([x.pat(idx, pts) for x in pre + fixed]), ', '.join(plin(v, pts) for v in forbid), lst([x.pat(idx, pts) for x in defined + post]))
    s += 'def rule : Rule := .virt %s spec\n\n' % prog
    s += 'theorem sound (𝒞 : Curve) (𝓘 : Interp 𝒞.Point 𝒞.F) (x₀ : Nat)\n'
    s += ''.join('    (h_%s : Has 𝓘 (E.%s 𝒞) := by rfl)\n' % (r, r) for r in reps if r in plain)
    s += ''.join('    (w_%s : Has 𝓘 (E.tw (E.%s 𝒞)) := by rfl)\n' % (r, r) for r in reps if r in turned)
    s += ''.join('    (a_%s : Has 𝓘 (E.alias (E.tw (E.%s 𝒞))) := by rfl)\n' % (r, r) for r in sorted({st.short() for st in pre if st.other}))
    s += '    : spec.Sound 𝓘 x₀ fun a b => %s.eval a = b := by\n  intro la lg lb lP y₀ ha hg hb hP _ hR hpre hfb\n' % prog
    for n, h, v in (('la', 'ha', args), ('lg', 'hg', ghosts), ('lb', 'hb', outs), ('lP', 'hP', pts)):
        s += destruct(n, h, len(v), v)
    for h, l, k in (('hpre', 'p', len(pre + fixed)), ('hfb', 'f', len(forbid))):
        if k:
            s += '  obtain %s := List.forall_iff_forall_mem.2 %s\n' % (anon(['%s%d' % (l, i) for i in range(k)]), h)
    for i, x in enumerate(pre + fixed):
        t = '%s p%d %s %s' % ((x.rule('elim'), i) + x.bridges(idx))
        s += '  have π%d : %s := %s\n' % (i, field(x.text, idx).replace('Pt (-3 : 𝒞.F) b', '𝒞.Point').replace('Pt a b', '𝒞.Point'),
                                         'sub_ne_zero.1 (%s)' % t if getattr(x, 'sub', False) else t)
    for i in range(len(fixed)):
        s += '  rw [π%d] at hR\n' % (len(pre) + i)
    s += '  obtain %s := %s %s\n' % (anon(hidden + ['q%d' % i for i in range(len(post))]), full, ' '.join(call))
    for d in defined:
        s += '  obtain ⟨%s, ε_%s⟩ : ∃ t, t = %s := ⟨_, rfl⟩\n' % (d.args[0][1], d.args[0][1], field(d.args[1][1], idx))
    s += '  refine ⟨[%s], rfl, List.forall_iff_forall_mem.1 %s⟩\n' % (', '.join(named + hidden), anon(['?_'] * len(defined + post)))
    sub = ''.join('subst ε_%s; ' % v for v in reversed(named))
    for d in defined:
        s += '  · exact h_eq.intro %s %s ε_%s\n' % (d.bridges(idx) + (d.args[0][1],))
    for i, x in enumerate(post):
        q = '(sub_ne_zero.2 q%d)' % i if getattr(x, 'sub', False) else 'q%d' % i
        q = '(show %s by %sexact %s)' % (field(x.text, idx).replace('Pt (-3 : 𝒞.F) b', '𝒞.Point').replace('Pt (-3 : 𝒞.F) b', '𝒞.Point'), sub, q) if named and not getattr(x, 'sub', False) else q
        s += '  · exact %s %s %s %s\n' % ((x.rule('intro'),) + x.bridges(idx) + (q,))
    s += '\nend NistP.Link.Specs.%s\n' % ns
    out = out or os.path.join(root, 'NistP/Models/Specs')
    os.makedirs(os.path.join(out, 'Rep'), exist_ok=True)
    files = {os.path.join(out, name + '.lean'): s}
    files.update({os.path.join(out, 'Rep', r[0].upper() + r[1:] + '.lean'): rep_file(st, root) for r, st in reps.items() if r not in ('eq', 'nz')})
    for p, t in files.items():
        if not os.path.exists(p) or open(p).read() != t:
            open(p, 'w').write(t)
    print('NistP.Models.Specs.' + name)


if __name__ == '__main__':
    a = sys.argv[1:]
    out = None
    if a[:1] == ['-o']:
        out, a = a[1], a[2:]
    if not a:
        os.chdir(os.path.dirname(HERE))
        out, a = out or 'NistP/Models/Specs', open(os.path.join(HERE, 'rules.txt')).read().split()
    for x in a:
        generate(x, out)
