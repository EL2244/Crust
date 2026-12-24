#!/usr/bin/env python3
"""small_rows.py PROCESSOR COMPILER FILE..: rows of results/small.csv, in microseconds, one process a file.

Files of beside.sh are assigned to a run by their names.  From bench (all runs but alone and mac): the median over processes of the lower
quartile, for warm calls of small-go less the way into Go (operation nothing); in the scenario scalar, the median of the server cost.
From ../code/small/tests/bench.c (run alone): the least of the medians.  Other files are from mac/speed.c (run mac): the median of the medians.
COMPILER built the C.  spread is the greatest ratio of the slowest to the fastest process among the cells of a row.  The field arithmetic follows from the bits passed to fastp_init, as in choose of ../code/small/c/curve.c; for small-go it is
the field for P-521, which is also that for P-384 on all cores but Apple's.
small_rows.py --host PROCESSOR FILE..: the row of results/small-hosts.csv, from the heads of the files of bench: model name, least and greatest scalar clock."""
import collections, csv, os, re, statistics, sys
if sys.argv[1] == '--host':
    head = lambda key: [l.split(': ')[1].strip() for f in sys.argv[3:] for l in open(f) if l.startswith('# %s: ' % key)]
    ghz = list(map(float, head('scalar_ghz')))
    sys.exit(print(sys.argv[2], ' '.join(sorted(set(head('model name')))), len(ghz), '%.2f' % min(ghz), '%.2f' % max(ghz), sep=','))
cpu, compiler, *files = sys.argv[1:]
OPS = 'keygen mul_base ecdh sign verify verify_one ecdh_one prepare_key prepare_peer init verify_table'.split()
RUNS = {'warm': 'beside', 'slow': 'beside', 'builds': 'builds', 'gaps': 'builds', 'go': 'go', 'std': 'go-std', 'alone': 'alone',
        'three': 'three', 'keys': 'keys', 'combs': 'combs', 'bypass': 'ssbd', 'around': 'ssbd', 'thread': 'ssbd'}
MAC = {'small-auto': 'small', 'small-nopairs': 'small-no-pairs', 'small-noroutines': 'small-no-routines'}
BY = {'small-go': 'go', 'small-rust': 'rustc', 'small-portable-rust': 'rustc', 'small-portable-clang': 'clang'}
ALONE = dict(keygen='mul_base', prepare='prepare_key', prepared='verify_one', ecdh_prepared='ecdh_one')
IFMA, MULX, A64, AVX2, PAIRS, SVE2, NARROW = 1, 2, 4, 32, 256, 2048, 16384


def field(bits, curve):
    if bits & IFMA:
        return 'ifma128' if bits & NARROW else 'ifma'
    if bits & MULX:
        return 'avx2' if bits & AVX2 else 'mulx'
    if bits & A64:
        return 'sve' if bits & SVE2 else 'words' if bits & PAIRS and curve == 'P-384' else 'neon'
    return 'portable'


t, fields, words = collections.defaultdict(lambda: collections.defaultdict(list)), {}, set()
for f in files:
    text = open(f).read().split('\n')
    name = re.match(r'beside-\d+-([a-z]+)', os.path.basename(f))
    if 'beside-' in f and (not name or name[1] not in RUNS):  # for loaded_rows.py and beside_rows.py
        continue
    run = RUNS[name[1]] if name else 'mac'
    for lib, bits in (m.groups() for m in (re.match(r'(?:# library|lib) ((?:small|comb)[\w-]*):? (?:\w+; )?cpu (\d+)', l) for l in text) if m):
        fields.update({(MAC.get(lib, lib), c): field(int(bits), c) for c in ('P-384', 'P-521')})
        words.update([bits] * (lib in ('small', 'small-rust')))
    for w in (l.split() for l in text if l.startswith('speed ')):
        t[run, w[2], MAC.get(w[1], w[1]), w[4]][w[3].replace('prepared', 'one')].append(float(w[5]))
    for size, bits, rest in (m.groups() for m in (re.match(r'p(\d+) cpu (\d+): (.*)', l) for l in text) if m):
        w, lib = rest.split(), 'small' if int(bits) & (IFMA | MULX | A64) else 'small-portable'
        fields[lib, 'P-' + size] = field(int(bits), 'P-' + size)
        words.update([bits] * (lib == 'small'))
        for op, ns in zip(w[::2], w[1::2]):
            t[run, 'P-' + size, lib, 'warm'][ALONE.get(op, op)].append(float(ns) / 1e3)
    if not text[0].startswith('#'):
        continue
    for l in text:
        if l.startswith('# library small-go'):
            fields.update({('small-go', c): l.split('; ')[1].replace('go', 'portable') for c in ('P-384', 'P-521')})
    rows = [r for r in csv.DictReader(l for l in text if l[:1] != '#') if int(r['n']) >= 8 and r['library'] != 'control'
            and r['what'] == ('total' if r['scenario'] == 'scalar' else 'call') and not r['library'].startswith('verified-garbage')]
    ns = lambda r: float(r['ns' if r['what'] == 'total' else 'ns_q1'])
    way = {r['curve']: ns(r) for r in rows if (r['op'], r['scenario']) == ('nothing', 'warm')}
    for r in rows:
        if r['op'] in OPS and (r['library'] != 'small-go' or r['curve'] in way or r['scenario'] != 'warm'):
            less = way[r['curve']] if (r['library'], r['scenario']) == ('small-go', 'warm') else 0
            t[run, r['curve'], r['library'], name[1] if name[1] in ('around', 'thread') else r['scenario']][r['op']].append((ns(r) - less) / 1e3)
if len(words) > 1:
    sys.exit('small_rows.py: the files differ in the bits passed to fastp_init: ' + ' '.join(sorted(words)))
SCENARIOS = {'warm': 'warm', 'cold': 'cold', 'cold-mem': 'cold-all', 'sleep': 'sleep-1000', 'scalar': 'scalar-3000', 'around': 'ssbd-around', 'thread': 'ssbd-thread'}
for (run, curve, lib, s), ops in sorted(t.items(), key=lambda x: x[0][:3] + (list(SCENARIOS).index(x[0][3]),)):
    brief = run in ('go', 'go-std', 'ssbd')  # three digits, no spread
    by = BY.get(lib, compiler if lib.startswith(('small', 'comb')) else '')
    pick = min if run == 'alone' else statistics.median
    print(run, cpu, curve, re.sub('-(rust|clang)$', '', lib), by, fields.get((lib, curve), ''), SCENARIOS[s], min(map(len, ops.values())),
          *('%g' % float('%.*g' % (4 - brief, pick(ops[o]))) if o in ops else '' for o in OPS), '%.2f' % max(max(v) / min(v) for v in ops.values()) * (not brief), sep=',')
