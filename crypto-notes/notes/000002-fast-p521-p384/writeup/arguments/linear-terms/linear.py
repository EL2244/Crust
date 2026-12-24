"""The linear work of formulas in the catalogue, counted in their programs as written.

For each formula: multiplications (squarings included), depth (the longest chain of multiplications that wait for each other, from the inputs),
rounds of the marked schedule (where successive windows overlap, the rounds of one period, which can be fewer than the depth), rounds that hold squarings only,
additions and subtractions of two field elements, and small multiples (a numeric factor or divisor; a sign alone is not counted).
Usage: python3 linear.py > out/linear.txt
"""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../formulas/tools'))
from formula import children, count, find_formula, parse_formula, walk

GROUPS = {
    'four-bit windows, 16 R + T': 'win16-add-15r4 win16-add-14r4 win16-add-13r4 win16-add-13r4-open win16-add-12r4 win16-sub-12r4 win16-full-13r4',
    'four-bit windows with rounds of squarings': 'win16-add-13r4-sq5 win16-add-13r4-sq6 win16-add-squares-13r4 win16-sub-13r4-sq7',
    'five-bit windows': 'win32-add-15r4-open win32-add-15r4-twice win32-sub-15r4-sq8 win32-add-14r4',
    'steps that combine lanes': 'dadd-parabola-xyzz-18m3s join-squares-6r4 join4-14r4 join4-own-18r4',
    'two lanes': 'dbladd-9r2 seam-9r2 seam-scaled-9r2 seam-10r2',
    'doublings and additions': 'dbl-jac-3m5s dbl-modified-4m4s madd-jac-7m4s add-jac-11m5s dbl-squares-3r4 madd-4r4',
    'two sums': 'level-2-pairs twin-sums-11m3s',
    'three and eight points': 'tree-3 three-points-10m2s tree-8 tree-8-47',
}


def products(e, const):
    c = {}
    count(e, const, c)
    return c.get('M', 0) + sum(v * int(k[1:] or 2) for k, v in c.items() if k[0] == 'D'), c.get('S', 0)


def scaled(e):
    return e[0] == '/' or e[0] == '*' and any(x[0] == 'n' and abs(x[1]) > 1 for x in e[1])


def depth(e, const, ready):
    if e[0] == 'v':
        return ready.get(e[1], 0)
    ds = sorted(depth(x, const, ready) for x in children(e) if not count(x, const, {}))
    if e[0] == '*':
        while len(ds) > 1:
            ds = sorted(ds[2:] + [ds[1] + 1])
    return max(ds, default=0) + (e[0] == '^' and bool(ds))


def row(name):
    f = parse_formula(find_formula(name))
    const, rounds, total, adds, small, ready = set(f.const) | {'a', 'b'}, {}, 0, 0, 0, {}
    for l in f.real_lines():
        m, s = products(l['expr'], const)
        total += m + s
        ready[l['var']] = depth(l['expr'], const, ready)
        if l['round'] is not None:
            k = (l['round'] - 1) % f.rounds_text
            rounds[k] = rounds.get(k, 0) + m
        for e in walk(l['expr']):
            adds += e[0] in '+-'
            small += scaled(e)
    return name, total, max(ready.values()), len(rounds) or '-', sum(m == 0 for m in rounds.values()) if rounds else '-', adds, small


for title, names in GROUPS.items():
    print('# ' + title)
    print('%-26s %15s %5s %6s %17s %9s %15s' % ('formula', 'multiplications', 'depth', 'rounds', 'of squarings only', 'additions', 'small multiples'))
    for n in names.split():
        print('%-26s %15s %5s %6s %17s %9s %15s' % row(n))
    print()
