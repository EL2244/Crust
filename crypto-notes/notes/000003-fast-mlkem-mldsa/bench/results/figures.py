"""Prints the figures and the derived tables that the text takes from the files of this folder: python3 figures.py"""
import csv
import os
import re
from math import exp, log
from statistics import mean, median

read = lambda name: list(csv.DictReader(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), name)), delimiter='\t'))
span = lambda v, d=2: f'{min(v):.{d}f} to {max(v):.{d}f}' if v else ''
ENCODED = 'keygen', 'encaps', 'decaps', 'sign', 'verify'
PRECOMPUTED = tuple(o + ', precomputed key' for o in ENCODED[1:])
GROUPS = {'x86-64': 'Rapids|Lake|Zen', 'V1, V2': 'V1|V2', 'N1': 'N1'}


def pick(rows, column, **where):
    """The numbers of a column in the rows whose fields match: a tuple lists values, a string is a pattern."""
    fits = lambda x, w: x in w if isinstance(w, tuple) else re.search(w, x)
    return [float(r[column]) for r in rows if r[column] and all(fits(r[k], w) for k, w in where.items())]


speed = read('speed.tsv')
cores = list(dict.fromkeys(r['cpu'] for r in speed))
print(f'Speedup over the fastest of {len(speed[0]) - 10} libraries on {len(cores)} cores: median (range)')
for state in dict.fromkeys(r['state'] for r in speed):
    cells = [pick(speed, 'its ratio', state=(state,), algorithm=a, operation=o) for a in ('KEM', 'DSA') for o in (ENCODED, PRECOMPUTED)]
    runs = pick(speed, 'runs', state=(state,), operation=ENCODED + PRECOMPUTED)
    print(f'| {state} | ' + ' | '.join(f'{median(v):.2f} ({min(v):.2f}–{max(v):.2f})' for v in cells) + ' |',
          f'runs {span(runs, 0)}; below 1 in {sum(x < 1 for v in cells for x in v)} of {sum(map(len, cells))} cells')
print('\nBack-to-back calls, encoded keys, by core: ML-KEM, ML-DSA, ML-DSA-87; key generation and decapsulation as one cell')
for c in cores:
    print(c, *(span(pick(speed, 'its ratio', cpu=(c,), state=('warm',), algorithm=a, operation=o))
               for a, o in (('KEM', ENCODED), ('DSA', ENCODED), ('87', ENCODED), ('KEM', ('keygen and decaps',)))), sep=' | ')
for a in 'KEM', 'DSA':
    v = pick(speed, 'verified-garbage', state=('warm',), algorithm=a, operation=ENCODED)
    print(f'ML-{a} over Verified Garbage: geometric mean {exp(mean(map(log, v))):.2f} of {len(v)} cells')

warm = {(r['cpu'], r['algorithm'], r['operation']): float(r['us']) for r in read('warm.tsv')}
print('\nOur time in the comparison over that of warm.tsv')
for c in cores:
    print(c, span([float(r['this library, us']) / warm[k] for r in speed if r['state'] == 'warm'
                   and (k := (r['cpu'], r['algorithm'], r['operation'])) in warm and k[0] == c]))
print('\nEncoded key over precomputed key, server cores')
for a, o in ('ML-KEM-768', 'encaps'), ('ML-KEM-768', 'decaps'), ('ML-DSA-65', 'sign'), ('ML-DSA-65', 'verify'):
    print(a, o, *(f'{warm[c, a, o] / warm[c, a, o + ", precomputed key"]:.1f}' for c in dict.fromkeys(k[0] for k in warm) if 'Apple' not in c))

ideas = read('ideas.tsv')
print('\nSlowdown without a technique, percent:', *GROUPS)
for idea, a, o in [('hashes share', 'KEM', 'keygen'), ('hashes share', 'KEM', 'encaps$'), ('hashes share', 'KEM', 'decaps$'),
                   ('hashes share', 'DSA', 'keygen'), ('hashes share', 'DSA', 'verify$'), ('hashes share', 'DSA', 'sign,'),
                   ('interleaved', 'KEM', 'decaps,'), ('interleaved', 'DSA', 'sign,'), ('lines', 'KEM', 'decaps,'), ('Zen', '', ''),
                   ('searched Keccak', '', '^[a-z]*$'), ('early', '', 'sign,'), ('two coefficients', '', 'sign,'), ('pipelining', '', ''),
                   ('searched orders', '', ''), ('low bits', '', ''), ('shifted', '', ''), ('control', '', ''),
                   ('fence', '', ''), ('fence', 'KEM', ''), ('fence', 'DSA', 'sign')]:
    print(idea, a, o, *(span([100 * x - 100 for x in pick(ideas, 'without over with', idea=idea, algorithm=a, operation=o, core=g)], 1)
                        for g in GROUPS.values()), sep=' | ')
print('fence on Zen 3 and 4: all, ML-KEM, signing',
      *(span([100 * x - 100 for x in pick(ideas, 'without over with', idea='fence', algorithm=a, operation=o, core='Zen [34]')], 1)
        for a, o in (('', ''), ('KEM', ''), ('DSA', 'sign'))), sep=' | ')
print('\nSearched orders by core')
for c in dict.fromkeys(r['core'] for r in ideas):
    print(c, span(pick(ideas, 'without over with', idea='searched orders', core=(c,))))

shares = read('shares.tsv')
print('\nKeccak in ML-KEM-768 key generation', span(pick(shares, 'Keccak', algorithm='KEM', operation='keygen')))
print('Keccak in ML-DSA-65 verification', span(pick(shares, 'Keccak', operation='verify$')))
print('challenge in signing with a precomputed key', span(pick(shares, 'challenge', operation='sign,')))
print('bytes of code', span(pick(shares, 'bytes of code'), 0))

keccak = {(r['core'], r['build'], r['routine']): (int(r['one block']), int(r['further block'])) for r in read('keccak.tsv')}
print('\nCycles per further block: 1, 3, 4 and 8 states')
for c, t in {'Granite Rapids': 'avx512', 'Sapphire Rapids': 'avx512', 'Ice Lake': 'avx512y', 'Cascade Lake': 'avx512y', 'Zen 5': 'zen',
             'Zen 4': 'zen', 'Zen 3': 'avx2', 'Neoverse V2': 'v2', 'Neoverse V1': 'sha3', 'Neoverse N1': 'neon'}.items():
    print(c, *(keccak.get((c, 'all', f'{r}_{t}'), ('', ''))[1] for r in ('one', 'run3', 'run4', 'run8')), sep=' | ')
for c, own, other in ('Neoverse V2', 'v2', 'sha3'), ('Neoverse V1', 'sha3', 'v2'):
    a, b, plain, none = (keccak[c, x, 'run3_' + y][1] for x, y in (('all', own), ('all', other), ('rounds', own), ('all', 'neon')))
    print(f'{c}, three states: {a} ({a / 24:.1f} a round), SHA-3 instructions throughout {plain} ({plain / 24:.1f}), none {none}, '
          f'order of the other core {100 * b / a - 100:.1f}% slower')
n1 = lambda r: keccak['Neoverse N1', 'all', r][0]
print('Neoverse N1: one permutation', n1('one_neon'), 'cycles, added to a row', n1('row_woven') - n1('row'))

print('\n512-bit over 256-bit time; microseconds lost by the work after, 256 and 512 bits')
wide = read('wide.tsv')
for c, s in dict.fromkeys((r['core'], r['state']) for r in wide):
    for o in '^(?!verify,)', 'verify,':
        print(c, s, o, *(span(pick(wide, k, core=(c,), state=(s,), operation=o), d)
                         for k, d in (('512 over 256', 2), ('next work lost, 256', 0), ('next work lost, 512', 0))), sep=' | ')
forced = read('forced512.tsv')
for c, s in dict.fromkeys((r['cpu'], r['state']) for r in forced):
    v = pick(forced, '512 over 256', cpu=(c,), state=(s,), operation=ENCODED + PRECOMPUTED)
    print(f'forced512.tsv, {c}, {s}: median {median(v):.2f}, {span(v)}, {len(v)} cells')
load = read('load.tsv')
for c in dict.fromkeys(r['cpu'] for r in load):
    print(f'load.tsv, {c}: median speedup', *(f'{median(pick(load, "its ratio", cpu=(c,), core=k, algorithm=a, operation=ENCODED)):.2f} {k} ML-{a}'
                                              for a in ('KEM', 'DSA') for k in ('idle', 'busy')),
          'range ' + span(pick(load, 'its ratio', cpu=(c,))), 'runs ' + span(pick(load, 'runs', cpu=(c,)), 0), sep=' | ')

for name in 'forms.tsv', 'forms-mxcsr.tsv':
    print(f'\n{name}: forms, median and largest limit, forms that differ, whether the control differs')
    rows = read(name)
    form, *columns = rows[0]
    for c in columns:
        cells = [(r[form].startswith('CONTROL'), *map(float, r[c].split(' ± '))) for r in rows if r[c]]
        errors = [6 * e for control, _, e in cells if not control]
        differ = [(control, abs(d)) for control, d, e in cells if abs(d) > max(0.3, 6 * e)]
        found = [d for control, d in differ if not control]
        print(c, len(errors), f'{median(errors):.1f}, {max(errors):.1f}', len(found), span(found), any(x for x, _ in differ), sep=' | ')

print('\nPrefetcher probe: hits in class 1 and class 0, percent')
for r in csv.reader(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'dmp.tsv')), delimiter='\t'):
    if r[2].isdigit():
        print(r[0], r[1], f'{100 * int(r[2]) / int(r[3]):.2f}', f'{100 * int(r[4]) / int(r[5]):.2f}', sep=' | ')
