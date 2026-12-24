#!/usr/bin/env python3
"""test_tools.py [-k N] [FILE | FAMILY | ID ..]: the checker must refuse wrong formulas.
Up to N (default 12) copies of each formula with one sign, number, exponent or letter of the program changed,
copies with an exceptional case left out, a wrong point or a wrong cost, and a list of misleading statements."""
import sys, random, re
from formula import *
from check import check


def mutants(text, rng):
    rows = text.split('\n')
    a = next(i for i, r in enumerate(rows) if r.startswith('program'))
    b = next(i for i in range(a, len(rows)) if rows[i].rstrip() == 'end')
    out, unused = [], [v for r in rows if r.startswith('unused') for v in r.split()[1:]]
    for i in range(a + 1, b):
        code, sep, com = rows[i].partition('#')
        if '=' not in code or code.strip().startswith(('ghost', 'given')) or 'iszero(' in code:
            continue
        lhs, _, rhs = code.partition('=')
        if lhs.strip() in unused:
            continue
        names = re.findall(r"[A-Za-z][\w]*'*", rhs)
        for m in re.finditer(r"[-+]|(?<![\w^])\d+|[A-Za-z][\w]*'*", rhs):
            t = m.group()
            if t in FUNCS or t == 'call' or rhs[m.end():m.end() + 1] == '(' or 'call ' in rhs and t in '-+':
                continue
            new = {'+': '-', '-': '+ ' if rhs[:m.start()].strip() and not rhs[:m.start()].rstrip().endswith('(') else ''}.get(t)
            if new is None:
                new = str(int(t) * 2 or 1) if t.isdigit() else '(2 %s)' % t
            out.append(('%s%s: %s -> %s' % ('sel ' * ('sel(' in rhs), lhs.strip(), t, new), '\n'.join(rows[:i] + [lhs + '=' + rhs[:m.start()] + new + rhs[m.end():] + sep + com] + rows[i + 1:])))
    rng.shuffle(out)
    extra = []
    for i, r in enumerate(rows):
        if r.startswith('unless') and not r.rstrip().endswith('|'):
            extra.append(('exception left out', '\n'.join(rows[:i] + rows[i + 1:])))
        if r.startswith('out') and 'X' != r.split(':')[1].split()[0][-1] and not r.split(':')[1].split()[0].startswith('xz'):
            extra.append(('wrong point', '\n'.join(rows[:i] + ['out 3 (%s) :%s' % tuple(r[4:].split(':', 1))] + rows[i + 1:])))
        if r.startswith('cost'):
            extra.append(('wrong cost', '\n'.join(rows[:i] + [r.split('#')[0] + ' + 1D7'] + rows[i + 1:])))
    return out, extra


# statements that look harmless and are not: (what, old text, new text) on madd-jac-7m4s
MISLEADING = [
    ('a line that nothing reads', 'j = h i', 'j = h i\n  spare = h + i'),
    ('a hypothesis on a result', 'in T : aff x y', "in T : aff x y\nwhere Z' = 0"),
    ('a hypothesis on an inner value', 'in T : aff x y', 'in T : aff x y\nwhere h = 0'),
    ('a superfluous exception', 'unless R = +-T', 'unless R = +-T | 2 R = T'),
    ('the same beside a needless case', 'unless R = +-T', 'unless R = +-T | 2 R = T\nneedless 3 R = T'),
    ('a case that fails called needless', 'unless R = +-T', 'unless R = T\nneedless R = -T'),
    ('an exclusion without witnesses', 'unless R = +-T', 'exactly b = 0\n  lean\nexcluding R = +-T'),
    ('an exclusion that always fails', 'unless R = +-T', 'exactly b = 3\n  lean\nunless R = -T\nexcluding R = T\n  right a = -3, b = 3, R = T = (1, 1), Z = 1\n  wrong a = 0, b = 17, R = T = (2, 5), Z = 1'),
    ('a product as a selection', '7M + 4S', '6M + 4S', 'j = h i', 'j = sel(h, i, 0)'),
    ('coordinates as constants', '7M + 4S', '4M + 3S + 3C', 'in T : aff x y', 'in T : aff x y\nconst Z x y'),
    ('dependent products in a bracket', '7M + 4S', '5M + 4S + 1D', 'y Z zz - Y', '[y Z zz] - Y'),
    ('a case that cannot occur', 'identity Z = 0', "case R = T and R != T -> X' = 1\nidentity Z = 0"),
    ('an identity with contradictory conditions', 'identity Z = 0', 'identity Z = 1, Z = 0'),
    ('the same by two variables', 'identity Z = 0', 'identity X = Y + 1, Y = X'),
    ('a wrong case', "-> X' = 0", "-> X' = 1"),
    ('a product left in the arguments of a result', '7M + 4S', '7M + 3S', '(Z + h)^2 - zz - hh', '2 h', "jac X' Y' Z'\nunless", "jac X' Y' (Z Z')\nunless", 'identity Z = 0', 'identity Z = 0, X = 0, x = 0'),
    ('a result of which nothing is said', "-> X' Y' Z'", "-> X' Y' Z' h"),
    ('a value handed to the program', '7M + 4S', '1R + 7M + 3S', 'zz = Z^2', 'given zz : zz = Z^2'),
    ('a number in the title', 'title   ', 'title   In ten multiplications: '),
    ('two products in one round', 'zz = Z^2', 'zz = Z^2 # 1', 'h = x zz - X', 'h = x zz - X # 1'),
]
# the same on add-affine, whose case P = Q is excluded
WITNESSES = [
    ('an excluded case called exact', 'excluding P = Q\n  right a = -3, b = 3, P = Q = (1, 1)\n  wrong a = 0, b = 17, P = Q = (2, 5)', 'unless P = Q', 'exactly 3', 'identity h = x2 - x1 #'),
    ('an excluded case called needless', 'excluding P = Q\n  right a = -3, b = 3, P = Q = (1, 1)\n  wrong a = 0, b = 17, P = Q = (2, 5)', 'needless P = Q', 'exactly 3', 'identity h = x2 - x1 #'),
    ('no condition for an excluded case', 'exactly 3', 'identity h = x2 - x1 #'),
    ('a condition that fails at a witness', 'exactly 3 x1^2 + a = 0', 'exactly 3 x1^2 - a = 0'),
    ('a condition that is too weak', 'exactly 3 x1^2 + a = 0', 'exactly (3 x1^2 + a) (x1 - 3) = 0'),
    ('a condition that is too strong', 'exactly 3 x1^2 + a = 0', 'exactly 3 x1^2 + a = 0, x1 != 3'),
    ('a condition on a result', 'exactly 3 x1^2 + a = 0', 'exactly 3 x1^2 + a = 0, x3 = -2 x1'),
    ('witnesses exchanged', '  right', '  WRONG', '  wrong', '  right', '  WRONG', '  wrong'),
    ('no right witness', '  right a = -3, b = 3, P = Q = (1, 1)\n', ''),
    ('no wrong witness', '  wrong a = 0, b = 17, P = Q = (2, 5)\n', ''),
    ('a witness off the curve', 'b = 3,', 'b = 4,'),
    ('a witness on a singular curve', 'a = 0, b = 17, P = Q = (2, 5)', 'a = 0, b = 0, P = Q = (4, 8)'),
    ('wrong for another reason', 'a = 0, b = 17, P = Q = (2, 5)', 'a = 0, b = -1, P = Q = (1, 0)'),
    ('a witness that serves no case', '  wrong', '  right a = -3, b = 6, P = Q = (1, 2)\n  wrong'),
    ('a witness with a result', '(1, 1)', '(1, 1), x3 = 99'),
    ('an indented statement', 'x3 y3\nexcluding', 'x3 y3\n claim x3 = x3\nexcluding'),
    ('a line behind a tab', 'status', '\tnonzero x1\nstatus'),
    ('a command in a proof', '    zeros i', '    zeros i\n    def odd := 1'),
    ('a command in a note', 'status', 'note x -/ def odd := 1 /- y\nstatus'),
    ('another generator', 'curve', 'generator gen_exact.py\ncurve'),
    ('an empty case beside rare', 'unless P = -Q', 'rare yes\nunless P = -Q | P = -Q and P != -Q'),
    ('a case inside an excluded one', 'unless P = -Q', 'unless P = -Q | P = Q and 2 P = O'),
    ('an exact case excluded', 'unless P = -Q', 'excluding P = -Q'),
]


def verdict(path, reps, text, budget=6000):
    """None if the text is accepted, else the kind of refusal."""
    try:
        ok, why = check(parse_formula(path, reps, text), budget)
    except FormatError:
        return 'format'
    kinds = ['the title', 'the name', 'the cost', 'wrong result', 'right in a case', 'exactly ', 'case ', 'identity ', 'no sample']
    return None if ok else next((k.strip() for k in kinds if why.startswith(k)), 'never met')


def at_zero(path, reps, text):
    """The results as polynomials, with the inputs that a hypothesis v = 0 names set to zero; None without such a hypothesis."""
    f = parse_formula(path, reps, text)
    env = {l[1]: {} for l, r, _ in f.where if l[0] == 'v' and r == ('n', 0)}
    if not env:
        return None
    for l in f.real_lines():
        env[l['var']] = poly(l['expr'], env)
    return [env[v] for v in f.outs]


def main(args):
    k = 12
    if args[:1] == ['-k']:
        k, args = int(args[1]), args[2:]
    reps, rng, why, bad = load_reps(), random.Random(2), {}, 0
    base = find_formula('madd-jac-7m4s')
    work = [(b, p[0], open(b).read(), p[1:]) for b, ps in ((base, MISLEADING), (find_formula('add-affine'), WITNESSES)) for p in ps]
    for path in catalogue(args):
        if verdict(path, reps, open(path).read()):
            bad += 1
            print('REFUSED the original', path, flush=True)
            continue
        a, b = mutants(open(path).read(), rng)
        work += [(path, what, text, ()) for what, text in a[:k] + b]
    for path, what, text, edits in work:
        for old, new in zip(edits[::2], edits[1::2]):
            assert old in text, old
            text = text.replace(old, new, 1)
        v = verdict(path, reps, text)
        if v is None and what == 'exception left out':      # one case among many is seldom met alone: try check.py's default budget
            v = verdict(path, reps, text, 60000)
        why[v] = why.get(v, 0) + 1
        if v is None and what.startswith('sel '):
            print('accepted, in a selection (the value of a branch may not matter) %s: %s' % (os.path.basename(path), what))
        elif v is None and not edits and at_zero(path, reps, text) == at_zero(path, reps, open(path).read()) != None:
            print('accepted, in a term that a hypothesis v = 0 cancels %s: %s' % (os.path.basename(path), what))
        elif v is None:
            bad += 1
            print('ACCEPTED %s: %s' % (os.path.basename(path), what), flush=True)
    print('%d wrong copies, %d accepted; refused for: %s' % (len(work), why.pop(None, 0), ', '.join('%s %d' % x for x in sorted(why.items()))))
    return bad > 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
