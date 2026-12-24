#!/usr/bin/env python3
"""fit_counted.py DIR [one]: weighted counts that separate the mixtures of line-mix?.csv by what they do to the clock.

Rates are per core cycle, as read late in the stream, when nothing holds it back any more.  For each question the weights and the
line are those of least total violation (a linear program), with the weight of one kind fixed at 1; mixtures with an
unclear answer are left out.  Needs numpy and scipy."""
import collections, csv, glob, lzma, os, sys
import numpy as np
from scipy.optimize import linprog


def parts(mix):
    """Counts by kind.  An operation with a memory operand counts as the operation and the operand; masks do not count."""
    kinds = collections.Counter()
    for k, v in mix.items():
        w, op = k[0], k[1:]
        for part in {'maddm': ('madd', 'operand'), 'maddb': ('madd', 'operand_bcast'), 'maddk': ('madd',), 'addm': ('add', 'operand'), 'addk': ('add',),
                     'align': ('perm',), 'permt': ('perm',)}.get(op, (op,)):
            kinds[w + part] += v
    return kinds


def lines(path):
    return (lzma.open(path, 'rt') if path.endswith('.xz') else open(path)).read().splitlines()


def read(folder):
    out = []
    for path in sorted(glob.glob(folder + '/line-mix?.csv*') + glob.glob(folder + '/line-near?.csv*') + glob.glob(folder + '/line-kind?.csv*')):
        text = lines(path)
        rows = list(csv.DictReader(l for l in text if not l.startswith('#')))
        sums = {s['action']: s for s in csv.DictReader(l[1:] for l in text if l.startswith('#sum'))}
        by = collections.defaultdict(list)
        for r in rows:
            by[r['action']].append(r)
        for a, rs in by.items():
            if a == 'nothing':
                continue
            on = [r for r in rs if r['phase'] == 'on']
            mean = lambda q, k: sum(float(r[k]) * float(r['us']) * float(r['n']) for r in q) / sum(float(r['us']) * float(r['n']) for r in q)
            late, early = [r for r in on if float(r['t_us']) >= 0.7 * float(on[-1]['t_us'])], [r for r in on if 5 <= float(r['t_us']) < 25]
            mix = {k: round(32 * float(v)) for v, k in (x.split() for x in a.split('+'))}
            scale = lambda q: mean(q, 'per_cycle') / sum(mix.values())
            kinds = parts(mix)
            out.append(dict(name=a, width=os.path.basename(path).split('.csv')[0].split('-')[1][-1], late={k: v * scale(late) for k, v in kinds.items()}, early={k: v * scale(early) for k, v in kinds.items()},
                            held=scale(early) / scale(late), ghz=float(sums[a].get('late') or mean(late, 'ghz')), lost=(float(sums['nothing']['behind']) - float(sums[a]['behind'])) * 2e6 if 'behind' in sums[a] else float(sums[a]['lost_median']) - float(sums['nothing']['lost_median']),
                            share={e: mean(late, e) for e in list(rows[0])[10:]}))
    for path in sorted(glob.glob(folder + '/mix?-*.csv*') + glob.glob(folder + '/kind?-*.csv*')):  # GROUP=mix?6 clock levels: no counters, the clock by probes
        text = lines(path)
        full = float(next(l for l in text if 'full_clock' in l).split()[-1])
        by = collections.defaultdict(dict)
        for r in csv.DictReader(l for l in text if not l.startswith('#')):
            by[r['stream']][int(r['t_us'])] = r
        for a, r in by.items():
            kinds, loop = parts({k: round(32 * float(v)) for v, k in (x.split() for x in a.split('+'))}), lambda t: 96 / float(r[t]['rate']) * float(r[t]['clock'])
            out.append(dict(name=a, width=os.path.basename(path).split('-')[0][-1], late={k: v / loop(2500) for k, v in kinds.items()}, early={k: v / loop(0) for k, v in kinds.items()},
                            held=loop(2500) / loop(0), ghz=full * float(r[2500]['clock']), lost=(1 - float(r[3500]['clock'])) * 1e7, share={}))
    return out


def separate(title, data, answer, unit, kinds, show=6):
    """answer(m): True, False or None; kinds: {name of weight: [kinds that share it]}."""
    use = [(m, answer(m)) for m in data if answer(m) is not None]
    names = [k for k in kinds if k != unit]
    x = np.array([[sum(m['late'].get(j, 0) for j in kinds[k]) for k in names] for m, _ in use])
    u = np.array([sum(m['late'].get(j, 0) for j in kinds[unit]) for m, _ in use])
    s = np.array([1 if a else -1 for _, a in use])
    n, p = x.shape
    # s (u + x w - line) >= margin - slack
    A = np.c_[-s[:, None] * x, s, np.ones(n), -np.eye(n)]
    r = linprog([0] * (p + 1) + [-1] + [0.5] * n, A_ub=A, b_ub=s * u, bounds=[(0, 5)] * p + [(0, 20), (0, 1)] + [(0, None)] * n)
    w, line = r.x[:p], r.x[p]
    score = u + x @ w
    wrong = [(use[i][0]['name'], round(score[i] - line, 2)) for i in range(n) if s[i] * (score[i] - line) < -1e-6]
    print(f'{title}: {sum(s > 0)} yes, {sum(s < 0)} no; {unit} 1,', ', '.join(f'{k} {v:.2f}' for k, v in zip(names, w)), f'; line {line:.2f}, margin {r.x[p + 1]:.3f}; wrong {len(wrong)}', wrong[:show])
    return dict(zip(names, w), **{unit: 1}), line


def joint(data, questions, unit, kinds):
    """One set of weights for several questions, each with its own line: best values and the ranges that separate as well."""
    names = [k for k in kinds if k != unit]
    A, b = [], []
    for q, (title, answer) in enumerate(questions):
        for m in data:
            if answer(m) is not None:
                s = 1 if answer(m) else -1
                A.append([-s * sum(m['late'].get(j, 0) for j in kinds[k]) for k in names] + [s * (i == q) for i in range(len(questions))])
                b.append(s * sum(m['late'].get(j, 0) for j in kinds[unit]))
    A, b = np.array(A), np.array(b)
    n, p = A.shape
    bounds = [(0, 5)] * len(names) + [(0, 20)] * len(questions)
    r = linprog([0] * p + [1] * n, A_ub=np.c_[A, -np.eye(n)], b_ub=b - 0.03, bounds=bounds + [(0, None)] * n)
    keep = A @ r.x[:p] <= b  # the mixtures on the right side of their lines
    r = linprog([0] * p + [-1], A_ub=np.c_[A[keep], np.ones(sum(keep))], b_ub=b[keep], bounds=bounds + [(0, 1)])  # the widest margin
    span = lambda i: [round(s * linprog(s * np.eye(p)[i], A_ub=A[keep], b_ub=b[keep], bounds=bounds).fun, 2) for s in (1, -1)]
    print(f'  together: {n} answers, {sum(~keep)} wrong;', ', '.join(f'{k} {r.x[i]:.2f} {span(i)}' for i, k in enumerate(names + [t for t, _ in questions])))


if __name__ == '__main__':
    d = read(sys.argv[1])
    clear = lambda v, lo, hi: True if v > hi else False if v < lo else None
    for w in 'xyz':
        group = [m for m in d if m['width'] == w]
        if not group:
            continue
        kinds = {k: [k] for k in sorted({k for m in group for k in m['late']}, reverse=True)}
        if 'one' in sys.argv:  # one weight for all multiplications
            kinds = dict({k: v for k, v in kinds.items() if k[1:] not in ('mul', 'fma', 'madd') or k[0] == 's'}, **{w + 'mul': [w + 'mul', w + 'fma', w + 'madd']})
        levels = collections.Counter(round(m['ghz'], 1) for m in group)
        print(w, len(group), 'mixtures; clocks', sorted(levels.items()))
        unit, asked = w + 'load', []
        plain = separate
        def separate_(title, group, answer, unit, kinds):
            asked.append((title, answer))
            plain(title, group, answer, unit, kinds)
        if w == 'y' and group[0]['share']:
            separate_('licence 08, not 04', group, lambda m: clear(m['share']['0828'], .15, .8), unit, kinds)
        separate('held back at first', group, lambda m: clear(-m['held'], -0.985, -0.97) if w != 'z' else None, unit, kinds) if w != 'z' else None
        steps = sorted((k for k, n in levels.items() if n > 4), reverse=True)
        for upper, lower in zip(steps, steps[1:]):
            separate_(f'clock at {lower} GHz or below', group, lambda m, upper=upper, lower=lower: clear(-m['ghz'], -upper + .3 * (upper - lower), -lower - .2 * (upper - lower)), unit, kinds)
        if sum(m['lost'] > 1.5e5 for m in group) > 2:
            separate('the step outlasts the stream', group, lambda m: clear(m['lost'], 2e4, 1.5e5), unit, kinds)
        if len(asked) > 1:
            joint(group, asked, unit, kinds)
