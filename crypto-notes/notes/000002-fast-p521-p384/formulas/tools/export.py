#!/usr/bin/env python3
"""export.py [-o DIR]: writes catalogue.json (all formulas, for code generators and texts), a README.md table for each
family, and the Lean files that import everything (NistP/Formulas/All.lean, NistP/Formulas/FAMILY.lean).
With -o they go to DIR/formulas and DIR/proofs."""
import sys, json
from formula import *
from gen_lean import OUT, module, prefix, ident, camel, write


LEGEND = '''The format, the words of the column "status" (which code uses the formula) and what is proved are explained in [FORMAT.md](../../FORMAT.md).
Under "computes", a name after a point is its coordinate system: aff is affine, proj projective, affN and jacN affine and Jacobian with N = 2Y, jacL [tangent coordinates](../../../writeup/02-doubling.md#tangent-coordinates), and planeEta the [slope plane](../../../writeup/02-doubling.md#the-slope-plane); [reps.txt](../../reps.txt) and the file of that name in a family's folder define them all.
Under "cost", "3 rounds of 4" means three batches of at most four independent multiplications; "a turn" is one pass of a loop that repeats the formula.
"Given" lists the hypotheses besides the input points. "Except if" lists the cases in which the statement under "computes" is false, given the hypotheses of the columns before it. "(result O)" marks a case in which a result is the point at infinity, which its coordinates do not hold, "(excluded)" one in which the result is right for some inputs and wrong for others, and "(accepts)" one in which a test accepts; in an unmarked case the formula fails, or a result has order 2, 3 or 4 and its coordinates hold no such point. The file says what the program returns.
"Not made" names coordinates of the results that the program leaves as an expression, unless an input comes in the same form.
An empty cell under "prior work" means that the formula is textbook material, a variant of another one, or one with no cited source.

'''


def clause(cl):
    return ' and '.join('%s %s %s' % (show_vec(l), op, show_vec(r)) for op, l, r in cl)


def given(f):
    """The hypotheses besides the input points."""
    g = ['%s != 0' % show(z, 2) for z in f.nonzero] + ['%s = %s' % (show(l), show(r)) for l, r, _ in f.where]
    for l in f.lines:
        if l['kind'] == 'given':
            g.append('%s = %s' % tuple(map(show, l['expr'])))
        elif l['kind'] == 'sqrt':
            g.append('%s^2 = %s' % (l['var'], show(l['expr'])))
    return g


def conditions(c):
    return c and dict(nonzero=[show(z) for z in c.nonzero], equations=['%s = %s' % (show(l), show(x)) for l, x, _ in c.eqs])


def record(f):
    rep = lambda r, args: dict(rep=r.name, args=[show(a) for a in args])
    fill = schedule(f)
    lines = []
    for l in f.lines:
        d = dict(var=l['var'], kind=l['kind'], round=l['round'])
        if l['kind'] == 'given':
            d['text'] = '%s = %s' % tuple(map(show, l['expr']))
        else:
            d['text'] = show(l['expr'])
        lines.append(d)
    return dict(id=f.id, family=f.family, title=f.title, note=f.note, cite=f.cite, status=f.status,
                curve='any' if f.curve_a is None else 'a = ' + show(f.curve_a), cost=cost(f), cost_text=f.cost_text,
                lanes=f.lanes, periodic=f.periodic, rounds=fill and [fill.get(r, 0) for r in range(1, max(fill) + 1)],
                points=[dict(name=p, **rep(r, a)) for p, r, a in f.points], const=f.const,
                nonzero=[show(z) for z in f.nonzero], where=['%s = %s' % (show(l), show(r)) for l, r, _ in f.where],
                inputs=f.ins, outputs=f.outs, ghosts=f.ghosts(), lines=lines,
                results=[dict(point=show_vec(v), coefficients=v, **rep(r, a)) for v, t, r, a in f.results],
                claims=['%s %s %s' % (show(l), op, show(r)) for op, l, r in f.claims],
                unless=[clause(c) for c, k in zip(f.unless, f.kinds) if k != 'needless'], exact=[k == 'unless' for k in f.kinds if k != 'needless'],
                kind=['excluded' if k != 'unless' else 'accepts' if f.test else 'O' if at_infinity(f, c) else 'fails' for c, k in zip(f.unless, f.kinds) if k != 'needless'], unused=f.unused,
                needless=[clause(c) for c, k in zip(f.unless, f.kinds) if k == 'needless'], exactly=['%s %s %s' % (show(l), op, show(r)) for op, l, r in (f.exactly or [[]])[0]], masks=f.masks,
                given=given(f), leaves=unpaid(f), left_open=['%s = %s' % (k, show(e)) if show(e) != k else k for k, e, _ in left_open(f)], generator=f.generator or 'gen_lean.py',
                cases=[dict(kind=c['kind'], text=c['text']) for c in f.cases],
                lean=dict(module=module(f), namespace='NistP.Formulas.' + ident(f.id), inputs=f.ins + f.extra_inputs(), outputs=f.outs + f.probes()))


def main(args):
    root, out = (args[1] + '/formulas', args[1] + '/proofs') if args[:1] == ['-o'] else (ROOT, OUT)
    reps = load_reps()
    rs = [record(parse_formula(p, reps)) for p in catalogue([])]
    rj = {r.name: dict(title=r.title, coordinates=r.coords, family=r.family, finite=conditions(r.fin), infinity=conditions(r.inf))
          for r in reps.values()}
    write(os.path.join(root, 'catalogue.json'), '{"representations": %s,\n "formulas": [\n%s\n]}\n' % (json.dumps(rj), ',\n'.join(json.dumps(r) for r in rs)))
    fams, cell = sorted({r['family'] for r in rs}), lambda s: s.replace('|', '\\|')
    head = '-- Generated by formulas/tools/export.py. Do not edit.\n'
    for fam in fams:
        mine = [r for r in rs if r['family'] == fam]
        intro = os.path.join(ROOT, 'catalogue', fam, 'INTRO.in')
        s = '<!-- Generated by tools/export.py. Do not edit. -->\n# %s\n\n' % fam.capitalize()
        s += open(intro).read().strip() + '\n\n' if os.path.exists(intro) else ''
        s += LEGEND
        s += '| formula | what | computes | curve | given | cost | except if | status | prior work |\n|---|---|---|---|---|---|---|---|---|\n'
        for r in mine:
            ins = ', '.join('%s %s' % (p['name'], p['rep']) for p in r['points'])
            outs = [('%s %s' % (p['point'], p['rep'])) for p in r['results']] + r['claims']
            only = not outs and [c['text'].split(' -> ') for c in r['cases']]       # a file whose statements are all case lines
            outs = outs or ['%s if %s' % (t.split(' : ')[0], h) for h, t in only]
            outs = ', '.join(outs) if len(outs) <= 4 else ', '.join(outs[:2]) + ', .., ' + outs[-1]
            giv = r['given'] if len(r['given']) <= 8 else r['given'][:7] + ['.. (%d in all)' % len(r['given'])]
            short = lambda xs, w: [x + w for x in (xs if len(xs) <= 6 else xs[:3])] + ['.. (%d cases%s)' % (len(xs), w and ', ' + w[2:-1])] * (len(xs) > 6)
            exc = [x for k in ('fails', 'O', 'accepts', 'excluded') for x in short([u for u, e in zip(r['unless'], r['kind']) if e == k], ' (%s)' % k.replace('O', 'result O') * (k != 'fails'))]
            c = r['cost_text'] + (', %d rounds of %s%s' % (len(r['rounds']), r['lanes'] or max(r['rounds']), ' a turn, turns overlapping' * r['periodic']) if r['rounds'] else '')
            c += ' (not made: %s%s)' % (', '.join(r['left_open'][:3]) + ', ..' * (len(r['left_open']) > 3), '; %s more' % show_cost(r['leaves']) * bool(r['leaves'])) if r['left_open'] else ''
            s += '| [%s](%s.formula) | %s |\n' % (r['id'], r['id'], ' | '.join(map(cell, [
                r['title'], '%s → %s' % (ins, outs) if ins else outs, r['curve'], '; '.join(giv), c,
                '; '.join(exc) or ('nothing is stated outside the case' if only else 'never, under the given conditions' if giv else 'never'), r['status'] or '', '; '.join(r['cite'])])))
        write(os.path.join(root, 'catalogue', fam, 'README.md'), s)
        write(os.path.join(out, *prefix(fam).split('.')) + '.lean', head + ''.join('import %s\n' % r['lean']['module'] for r in mine))
        exact = [r['lean']['module'].replace('.Formulas.', '.Formulas.Exact.', 1) for r in mine if r['unless'] or r['needless']]
        write(os.path.join(out, 'NistP', 'Formulas', 'Exact', camel(fam) + '.lean'), head + ''.join('import %s\n' % m for m in exact))
    base = os.path.join(OUT, 'NistP', 'Formulas')
    own = {os.path.join(OUT, *prefix(f).split('.')) + '.lean' for f in fams} | {os.path.join(base, 'All.lean')}
    rest = [p for p in set(glob.glob(base + '/*.lean')) | {base + '/Repr.lean', base + '/Schedules.lean', base + '/Costs.lean'} if p not in own]
    rest += [p for p in set(glob.glob(base + '/*/*.lean')) | {'%s/Exact/%s.lean' % (base, camel(f)) for f in fams} if os.path.dirname(p) + '.lean' not in own]
    mods = sorted(os.path.relpath(p, OUT)[:-5].replace('/', '.') for p in rest) + [prefix(f) for f in fams]
    write(os.path.join(out, 'NistP', 'Formulas', 'All.lean'), head + ''.join('import %s\n' % m for m in mods))
    wrong = [r['id'] for r in rs if not STATUS.match(r['status'] or '')]
    print('%d formulas in %d families' % (len(rs), len(fams)) + ('; status outside the vocabulary: ' + ' '.join(wrong) if wrong else ''))
    return bool(wrong)


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
