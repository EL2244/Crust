#!/usr/bin/env python3
"""appendix_tables.py [--write]: computes the tables of times in ../writeup/E-results.md, ../README.md, ../code/small/README.md, C.md, ../go/README.md and results/SUMMARY.md
from results/ and compares them with the pages, or writes them.  A table is found by its head and the first cell below it."""
import collections, csv, os, re, statistics, sys
HERE = os.path.dirname(os.path.abspath(__file__))
load = lambda *p: list(csv.DictReader(open(os.path.join(HERE, 'results', *p))))
CURVES = ('P-384', 'P-521')
show = lambda v: '' if v is None else f'{v:.1f}' if round(v, 1) < 100 else f'{v:,.0f}'
span = lambda xs, d=1: ' to '.join(dict.fromkeys(f'{x:.{d}f}' for x in (min(xs), max(xs))))
title = lambda m: m.replace('-', ' ').title()
tables = []


def table(head, rows, page='writeup/E-results.md'):
    tables.append([page, '| ' + ' | '.join(head).lstrip(' ') + ' |', '|' + '---|' * len(head)] + ['| ' + ' | '.join(r) + ' |' for r in rows])


# small.csv, back to back, by run, processor, library and curve; C unless the compiler is named.
rows = load('small.csv')
name = lambda r: r['library'] + {'rustc': '-rust', 'clang': '-clang' * (r['run'] != 'mac')}.get(r['compiler'], '')
every = {(r['run'], r['processor'], name(r), r['curve'], r['scenario']): r for r in rows}
small = {k[:4]: r for k, r in every.items() if k[4] == 'warm'}
us = lambda run, p, l, c, o, s='warm': float(every[run, p, l, c, s][o])
has = lambda run, p, l, c='P-384': (run, p, l, c) in small
pair = lambda f, d=2: ' / '.join(f'{f(c):.{d}f}' for c in CURVES)
INTEL, AMD, ARM = (list(map(title, g.split())) for g in ('cascade-lake ice-lake sapphire-rapids emerald-rapids granite-rapids', 'zen-2 zen-3 zen-4 zen-5',
                                                          'neoverse-n1 neoverse-v1 neoverse-v2 neoverse-n3'))
SERVERS, MACS = INTEL + AMD + ARM, ['Apple M2', 'Apple M4']
run = lambda p: 'mac' if 'Apple' in p else 'beside'
builds = lambda p: 'mac' if 'Apple' in p else 'builds'
fields = lambda run, p, l='small': ', '.join(dict.fromkeys(small[run, p, l, c]['field'] for c in CURVES))

# Twelve cores with Verified Garbage.
cores = {(title(r['machine']), r['library'], r['curve'], r['op'], r['scenario']): float(r['us']) for r in load('verified-garbage-cores.csv')}
IFMA, OTHER = INTEL[2:] + AMD[2:], [INTEL[0], AMD[1]] + ARM
GROUPS = (('five cores with IFMA', IFMA), ('Ice Lake', ['Ice Lake']), ('six cores without IFMA', OTHER))
TWELVE = IFMA + ['Ice Lake'] + OTHER
FOUR, NAMES = ('keygen', 'ecdh', 'sign', 'verify'), ['key generation', 'ECDH', 'signing', 'verification']
VG = 'verified-garbage-f1d1d33'
SPEEDUP = {  # the time of the second over the time of the first
    ('Verified Garbage', 'AWS-LC'): lambda p, c, o: cores[p, 'aws-lc+c', c, o, 'warm'] / cores[p, VG + '+c', c, o, 'warm'],
    ('Go implementation', 'AWS-LC'): lambda p, c, o: cores[p, 'aws-lc', c, o, 'warm'] / cores[p, 'small-go', c, o, 'warm'],
    ('C implementation', 'AWS-LC'): lambda p, c, o: us('beside', p, 'aws-lc', c, o) / us('beside', p, 'small', c, o),
    ('C implementation', 'Verified Garbage'): lambda p, c, o, s='warm': cores[p, VG + '+c', c, o, s] / cores[p, 'small', c, o, s],
    ('Go implementation', 'Verified Garbage'): lambda p, c, o: cores[p, VG, c, o, 'warm'] / cores[p, 'small-go', c, o, 'warm'],
    ('Go implementation', 'C implementation'): lambda p, c, o: us('three', p, 'small', c, o) / us('three', p, 'small-go', c, o)}
speedup = lambda a, b, machines, ops, *s: [SPEEDUP[a, b](p, c, o, *s) for p in machines for c in CURVES for o in ops]
THREE = ('Verified Garbage', 'Go implementation', 'C implementation')
table(['speedup over AWS-LC'] + NAMES, [row for name, ms in GROUPS for row in [[f'**{name}**'] + [''] * 4] + [
    [a] + [span(speedup(a, 'AWS-LC', ms, [o])) for o in FOUR] for a in THREE]])
table(['implementation'] + NAMES, [[a] + [span(speedup(a, 'AWS-LC', IFMA, [o])).replace(' to ', '–') for o in FOUR] for a in THREE], 'README.md')
table(['C implementation over Verified Garbage, calls'] + NAMES, [[name] + [span(speedup('C implementation', 'Verified Garbage', TWELVE, [o], s), 2) for o in FOUR] for name, s in
      (('back to back', 'warm'), ('from main memory', 'cold-mem'), ('1 ms of work between calls', 'scalar-1000'))])
for a in ('C implementation', 'Go implementation'):
    table([a + ' over Verified Garbage'] + [h for c in CURVES for h in (c + ' keygen', 'ECDH', 'sign', 'verify')],
          [[p] + [f'{x:.2f}' for x in speedup(a, 'Verified Garbage', [p], FOUR)] for p in TWELVE])
table(['Go implementation relative to', 'C implementation', 'Verified Garbage'],
      [[name] + [span(speedup('Go implementation', b, ms, FOUR), 2) for b in ('C implementation', 'Verified Garbage')] for name, ms in GROUPS])
table(['Go implementation, µs', 'store bypass', 'generate a key', 'sign', 'ECDH', 'ECDH, stored peer tables'],
      [[p * (s == 'warm'), name] + [' / '.join(show(us('ssbd', p, 'small-go', c, o, s)) for c in CURVES) for o in ('keygen', 'sign', 'ecdh', 'ecdh_one')]
       for p in ('Ice Lake', 'Emerald Rapids', 'Granite Rapids') for s, name in (('warm', 'enabled'), ('ssbd-around', 'disabled by AroundSecrets'), ('ssbd-thread', 'disabled throughout'))])

# Ice Lake at 1 ms between calls; a busy sibling thread.
loaded = {tuple(r[k] for k in 'run processor library curve op scenario work_us what'.split()): float(r['us']) for r in load('loaded.csv')}
table(['Ice Lake, µs', ''] + NAMES,
      [[name * (l == 'aws-lc'), shown] + [' / '.join(show(loaded[('narrow', 'Ice Lake', l, c, o) + s]) for c in CURVES) for o in FOUR]
       for name, s in (('back to back', ('warm', '0', 'call')), ('after 1 ms of sleep', ('sleep', '1000', 'call')), ('1 ms of scalar work', ('scalar', '1000', 'total')),
                       ('the same with a copy', ('copy', '1000', 'total'))) for l, shown in (('aws-lc', 'AWS-LC'), ('small', 'ifma'), ('small-narrow', 'ifma128'))])
table(['ECDH beside a busy thread, µs', 'work between calls', 'AWS-LC', 'default', 'programs', 'programs, no fences'],
      [[f'{p}, {shell}' * (w == '1000'), w[0] + ' ms'] + [' / '.join(show(loaded[r, p, l, c, 'ecdh', 'scalar', w, 'total']) for c in CURVES)
                                            for l in ('aws-lc', 'small', 'small-no-routines', 'small-no-fences')]
       for r, shell in (('sibling', 'bash'), ('sibling-dash', 'dash')) for p in INTEL[2:] for w in ('1000', '3000') if (r, p, 'small', 'P-384', 'ecdh', 'scalar', w, 'total') in loaded])

# By backend.
STEPS = (('aws-lc', 'small-portable'), ('small-portable', 'small-no-avx2'), ('small-no-avx2', 'small-no-routines'), ('small-no-routines', 'small'), ('aws-lc', 'small'))
for name, o in (('ECDH', 'ecdh'), ('[k]G', 'mul_base')):
    table([name, 'AWS-LC to portable C', 'to mulx', 'to ifma', 'to routines', 'all four'],
          [[p] + [pair(lambda c: us('builds', p, a, c, o) / us('builds', p, b, c, o)) for a, b in STEPS] for p in INTEL[1:] + AMD[2:]])

# The C and Rust implementations.
FIVE = ['keygen', 'ecdh', 'sign', 'verify', 'verify_one']
cells = lambda *k: [show(float(small[k + (c,)][o])) if small[k + (c,)][o] else '' for c in CURVES for o in FIVE]
head = ['µs'] + [h for c in CURVES for h in (c + ' keygen', 'ECDH', 'sign', 'verify', 'per-key tables')]
beside = lambda p: [[p + ', AWS-LC'] + cells(run(p), p, 'aws-lc'), [f'C implementation ({fields(run(p), p)})'] + cells(run(p), p, 'small')]
for group in (INTEL, AMD, ARM + MACS):
    table(head, sum(map(beside, group), []))
programs = lambda p: 'small-no-routines' if has(builds(p), p, 'small-no-routines') else 'small'
over = lambda p, l, o: ' / '.join(f"{us(builds(p), p, l, c, o) / us(builds(p), p, programs(p), c, o):.2f}" if has(builds(p), p, l, c) else '–' for c in CURVES).replace('– / –', '')
X86 = {'portable': 'portable', 'no-avx2': 'mulx', 'mulx-routines': 'mulx, routines', 'avx2': 'avx2', 'narrow': 'ifma128', 'no-wide': 'no 512 bits', 'no-fences': 'no fences'}
A64 = {'portable': 'portable', 'no-pairs': 'neon', 'no-sve2': 'no SVE2'}
for name, o in (('ECDH', 'ecdh'), ('key generation', 'keygen')):
    table([name + ', x86-64'] + list(X86.values()), [[f'{p} ({fields("builds", p)})'] + [over(p, 'small-' + b, o) for b in X86] for p in INTEL + AMD])
table(['AArch64'] + [f'{h}: {v}' if i == 0 else v for h in ('ECDH', 'key generation') for i, v in enumerate(A64.values())],
      [[f'{p} ({fields(builds(p), p)})'] + [over(p, 'small-' + b, o) for o in ('ecdh', 'keygen') for b in A64] for p in ARM + MACS])
table(['portable code over gcc 13', 'ECDH: clang 18', 'Rust', 'key generation: clang 18', 'Rust'],
      [[p] + [pair(lambda c: us('builds', p, l, c, o) / us('builds', p, 'small-portable', c, o)) for o in ('ecdh', 'keygen') for l in ('small-portable-clang', 'small-portable-rust')] for p in SERVERS])
table(['programs over routines'] + NAMES,
      [[p] + [pair(lambda c: us(builds(p), p, 'small-no-routines', c, o) / us(builds(p), p, 'small', c, o)) for o in FOUR] for p in SERVERS + MACS if programs(p) != 'small'])
table(['ECDH, µs'] + [h for c in CURVES for h in (c + ' warm', 'from memory', 'after 1 ms of sleep')],
      [[p] + [show(us('beside', p, 'small', c, 'ecdh', s)) for c in CURVES for s in ('warm', 'cold-all', 'sleep-1000')] for p in SERVERS])
table(['ECDH, 3 ms of work between calls, µs', 'AWS-LC', 'default', 'programs', 'programs, no fences', 'ifma128', 'mulx'],
      [[p] + [' / '.join(show(us('builds', p, l, c, 'ecdh', 'scalar-3000')) for c in CURVES) if ('builds', p, l, 'P-384', 'scalar-3000') in every else ''
              for l in ('aws-lc', 'small', 'small-no-routines', 'small-no-fences', 'small-narrow', 'small-no-ifma')] for p in INTEL])
line = collections.defaultdict(lambda: collections.defaultdict(str)) | {(title(r['machine']), r['library'], r['curve'], r['op']): r for r in load('headline.csv') if not r['variant']}
gain = lambda p, c, o, k: f"{float(line[p, 'aws-lc', c, o][k]) / float(line[p, 'small', c, o][k]):.1f}" if line[p, 'aws-lc', c, o][k] and line[p, 'small', c, o][k] else '–'
WORK = {'warm_at_scalar_clock': 'back to back', 'cold_l2_at_scalar_clock': 'from L3', 'scalar_300us': 'scalar work, 0.3 ms', 'scalar_3000us': '3 ms', 'copy_3000us': 'with copies, 3 ms',
        'walk_300us': 'loads, 0.3 ms', 'walk_3000us': '3 ms', 'sleep_3000us': 'sleep, 3 ms'}
for name, o in (('ECDHE', 'ecdhe'), ('signing', 'sign')):
    table([name + ', speedup over AWS-LC'] + list(WORK.values()), [[p] + [' / '.join(gain(p, c, o, k) for c in CURVES) for k in WORK] for p in SERVERS])
# SUMMARY.md: thousand cycles at the scalar clock.
SUMMARY, kilo = 'bench/results/SUMMARY.md', lambda p, l, c, o, k='warm_at_scalar_clock': float(line[p, l, c, o][k] or 'nan') / 1e3
SHOWN = {'small-portable': 'portable', 'small-no-ifma': 'mulx', 'small-avx2': 'avx2', 'small-narrow': 'ifma128', 'small-no-routines': 'programs', 'small': 'default'}
present = lambda p: [l for l in SHOWN if line[p, l, 'P-384', 'ecdh'] and (l, p[:3]) != ('small-no-ifma', 'Zen') and (l, p) not in (('small-avx2', 'Zen 2'), ('small-avx2', 'Zen 3'))]
EIGHT = [(c, o) for c in CURVES for o in ('mul_base', 'ecdh', 'sign', 'verify')]
table([''] + [h for c in CURVES for h in (c + ' [k]G', 'ECDH', 'sign', 'verify')],
      [r for p in SERVERS for r in [[f'**{p}**, AWS-LC'] + [f"{kilo(p, 'aws-lc', *k):,.0f}" for k in EIGHT]]
       + [[SHOWN[l]] + [f"{kilo(p, l, *k):,.0f} ({kilo(p, 'aws-lc', *k) / kilo(p, l, *k):.1f}×)" for k in EIGHT] for l in present(p)]], SUMMARY)
table(['core', 'code', 'P-384: 30 µs', '300 µs', '3,000 µs', 'P-521: 30 µs', '300 µs', '3,000 µs'],
      [[p * (l == 'aws-lc'), SHOWN.get(l, 'AWS-LC')] + [f"{kilo(p, l, c, 'ecdh', f'scalar_{t}us'):,.0f}".replace('nan', '–') for c in CURVES for t in (30, 300, 3000)]
       for p in INTEL for l in ['aws-lc'] + present(p)], SUMMARY)
table(['extra thousand cycles', 'L1 and L2 displaced: default', 'programs', 'AWS-LC', 'from memory: default', 'programs', 'AWS-LC'],
      [[p] + [' / '.join(f"{kilo(p, l, c, 'mul_base', k) - kilo(p, l, c, 'mul_base'):.0f}".replace('nan', '–') for c in CURVES) if line[p, l, 'P-384', 'ecdh'] else ''
              for k in ('cold_l2_at_scalar_clock', 'cold_mem_at_scalar_clock') for l in ('small', 'small-no-routines', 'aws-lc')] for p in SERVERS], SUMMARY)

table(['µs'] + [h for c in CURVES for h in (c + ' init', 'per-key tables', 'peer tables')],
      [[p] + [f"{us('alone', p, 'small', c, o):,.0f}" for c in CURVES for o in ('init', 'prepare_key', 'prepare_peer')] for p in SERVERS])
table(['verification, µs'] + [h for c in CURVES for h in (c + ' no tables', 'one key', '256 keys')],
      [[p] + [show(us('keys', p, 'small', c, o)) for c in CURVES for o in ('verify', 'verify_one', 'verify_table')] for p in SERVERS])
LAYOUTS = 'start eight top sums fours'.split()
table(['[k]G, speed over the default layout'] + [l.upper() for l in LAYOUTS],
      [[f'{p} ({fields("combs", p)})'] + [pair(lambda c: us('combs', p, 'small-no-routines' if has('combs', p, 'small-no-routines') else 'small', c, 'mul_base') / us('combs', p, 'comb-' + l, c, 'mul_base'))
                                         for l in LAYOUTS] for p in SERVERS])
# The further calls: speed over the ordinary call, in time on Intel's cores, whose clock follows the code, and in cycles on the others.
folder = lambda p: os.path.join('..', 'ablations', 'results', p.lower().replace(' ', '-'), 'further.csv')
further = {(p, r['curve'], r['form']): float(r['ns' if p in INTEL else 'cycles']) for p in SERVERS if os.path.exists(os.path.join(HERE, 'results', folder(p)))
           for r in load(folder(p)) if (r['backend'], r['scenario']) == ('detected', 'warm') and r['comparison'] != 'stage'}
quicker = lambda head, forms: table([head] + [f[0] for f in forms], [[p] + [pair(lambda c: further[p, c, b] / further[p, c, a]) for _, a, b in forms] for p in dict.fromkeys(k[0] for k in further)])
quicker('speed over single calls', [('eight keys', 'public key among 8', 'public key'), ('eight signatures', 'signature among 8', 'signature'),
                                    ('both coordinates, over ECDH', 'both coordinates', 'ECDH')] + [(f'{n} roots', f'root among {n}', 'root among 1') for n in (4, 16, 64)])
quicker('speed over verification', [(f'{n} multiples', f'with {n} multiples', 'verification') for n in (2, 3, 6)] + [(f, f, 'verification') for f in ('even parity', 'claim')]
        + [(f'batch of {n}', f'batch of {n}', 'verification') for n in (4, 16, 64)])

# The ten methods: medians of the lines of code/small/tools/methods.c; the first three columns are the page's.
methods = collections.defaultdict(list)
for c, cpu, rest in re.findall(r'(P-\d+), cpu (\d+): (.*)', open(os.path.join(HERE, 'results', 'methods.txt')).read()):
    methods[c, cpu].append(list(map(float, rest.split())))
WORDS = {'portable': '0', 'mulx': '2', 'avx2': '34', 'ifma': '74243', 'neon': '28', 'sve': '330012', 'words': '284'}
page = {l.split(' | ')[0][2:]: l.split(' | ')[1:3] for l in open(os.path.join(HERE, '../code/small/C.md'))}
table(['`FASTP_MUL_`', 'layout', 'main formulas'] + list(WORDS),
      [[m] + page[m] + [' / '.join(f'{statistics.median(v[i] for v in methods[c, cpu]):.2f}' for c in CURVES[:1 + (b != 'words')]) for b, cpu in WORDS.items()]
       for i, m in enumerate('SEVEN SEVEN_FIRST EIGHT SLOPE SIX PAIRED TRIPLED NINE SPLIT ROUNDS'.split(), 1)], 'code/small/C.md')


def short(run, p, l, c, o):
    """The run go has three digits; from 10 to 100, verified-garbage-cores.csv has four of the same processes, and these are rounded."""
    v = us(run, p, l, c, o)
    if 10 <= v < 100 and (run, l) == ('go', 'small-go'):
        v = cores[p, l, c, o, 'warm']
    return f'{v:.1f}' if v < 9.95 else f'{v:,.0f}'


slashes = lambda k: ' / '.join(short(*k, o) for o in ('ecdh', 'sign', 'verify')) if k in small else ''
table(['', 'P-384: C', 'Go', 'AWS-LC', 'P-521: C', 'Go', 'AWS-LC'],
      [[p] + [slashes(('mac' if 'Apple' in p else 'three', p, l, c)) for c in CURVES for l in ('small', 'small-go', 'aws-lc')] for p in SERVERS + MACS], 'code/small/README.md')
both = lambda run, p, l, o: ' / '.join(short(run, p, l, c, o) for c in CURVES)
table(['', 'backend', 'generate a key', 'sign', 'ECDH', 'ECDH, stored peer tables', 'verify', 'verify, per-key tables'],
      [[p, fields('go', p, 'small-go')] + [both('go', p, 'small-go', o) for o in ('keygen', 'sign', 'ecdh', 'ecdh_one', 'verify', 'verify_one')] for p in SERVERS], 'go/README.md')
table(['', 'standard library: sign', 'ECDH', 'verify', 'AWS-LC: sign', 'ECDH', 'verify'],
      [[p] + [both(r, p, l, o) for r, l in (('go-std', 'go'), ('go', 'aws-lc')) for o in ('sign', 'ecdh', 'verify')] for p in SERVERS], 'go/README.md')

pages, bad = {}, 0
first = lambda l: l.split('|')[1].strip() if l.startswith('|') else None
for name, *t in tables:
    page = pages.setdefault(name, open(os.path.join(HERE, '..', name)).read().split('\n'))
    at = next((i for i in range(len(page) - 2) if page[i].replace(' ', '') == t[0].replace(' ', '') and first(page[i + 2]) == first(t[2])), None)
    if at is None:
        print('not in ' + name, *t, sep='\n')
        bad += 1
        continue
    end = next((i for i in range(at, len(page)) if not page[i].startswith('|')), len(page))
    if page[at:end] != t:
        print('differs:', t[0], *(f'  page {a}\n  data {b}' for a, b in zip(page[at:end], t) if a != b), sep='\n')
        bad += 1
        page[at:end] = t
if '--write' in sys.argv:
    for name, page in pages.items():
        open(os.path.join(HERE, '..', name), 'w').write('\n'.join(page))
print(f'{len(tables)} tables, {bad} differ')
sys.exit(bad > 0 and '--write' not in sys.argv)
