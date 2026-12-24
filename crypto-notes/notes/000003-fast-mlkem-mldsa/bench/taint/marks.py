#!/usr/bin/env python3
"""marks.py OUT, after run.sh OUT on x86-64: writes results/marks.tsv (what steptaint reports when one kind of mark is withheld) and
results/loads.tsv (plain loads of secret words, and loaded words that reach an address or a jump with no fence between), for the assembly targets that this processor runs."""
import collections, os, re, subprocess as sp, sys

HERE = os.path.dirname(os.path.abspath(__file__))
TARGETS = {1: 'avx2', 2: 'avx512vl', 3: 'avx512_vbmi2', 7: 'avx512_vbmi2'}
MARKS = {  # the adapter's name: the calls, the value
    'rho': (r'keygen\b', 'rho'),
    'row': (r'keygen\b', 'row of the public key'),
    'count': (r'mldsa.* keygen\b', 'count of a sampler'),
    'refusals': (r'mldsa.* keygen\b', 'refusals of the samplers'),
    'range': ('prepare_sk|sign_mu', 'range of s1, s2'),
    'tilde': ('sign_prepared_mu', 'commitment hash'),
    'ball': ('sign_prepared_mu', 'bytes expanded from it'),
    'z': ('sign_prepared_mu', 'check of z'),
    'r0': ('sign_prepared_mu', 'check of r0'),
    'omega': ('sign_prepared_mu', 'check of the hints'),
    'hints': ('sign_prepared_mu', 'hints'),
}
flags = open('/proc/cpuinfo').read().split()
targets = [t for t, flag in TARGETS.items() if flag in flags]


def step(adapters, only, *more, **env):
    """(target, set, operation, [reports that are not accepted])"""
    text = sp.run([sys.executable, HERE + '/../../../../tools/ct/steptaint/steptaint.py', *adapters, '--only', only, '--inputs', HERE + '/../ct/classes.py',
                   '--accept', HERE + '/accept.txt', '--workers', os.environ.get('JOBS', '4'), *more], env=os.environ | env, stdout=sp.PIPE, text=True).stdout
    for call in re.split(r'^(?=ok|FAIL)', text, flags=re.M)[1:]:
        lib, set, op = re.match(r'\w+ +\w+-(\w+)\S* (\w+) (\w+):', call).groups()
        yield lib, set, op, [l.strip() for l in call.split('\n')[1:] if l.startswith(' ') and not l.strip().startswith('accepted')]


loads, marks = [], collections.Counter()
for cc in 'gcc', 'clang':
    build, b = f"{cc} {sp.check_output([cc, '-dumpversion'], text=True).split('.')[0].strip()} -O2", f'{sys.argv[1]}/{cc}/0'
    for mark, (only, value) in MARKS.items():
        for lib, set, op, found in step([f'{b}/withheld.so:{t}+{mark}' for t in targets], only, '--one-path'):
            marks[build, lib, set[:5], value, ', '.join(sorted({x.split(':')[0] for x in found}))] += 1
    for message in 'public', 'secret':
        adapters = [f'{b}/{x}.so:{t}+{message}-message' for x in ('plain', 'withheld') for t in targets]
        for lib, set, op, found in step(adapters, 'marked| sha3 |mlkem' if message == 'public' else 'marked.* sign', STEPTAINT_LOADS='1'):
            row = [build, lib, f'{set} {op}', message * op.startswith('sign')]
            for kind in 'plain load', 'loaded word':
                some = [x for x in found if x.startswith(kind) and 'adapter.c' not in x.split(' [')[0].split(' in ')[-1]]
                where = {re.findall(r'(\w+) at ', x)[-1] if ' at ' in x and 'called from' not in x else 'C library' if 'called from' in x else 'linkage table' for x in some}
                row += [sum(int(re.search(r'(\d+) times', x)[1]) for x in some), ', '.join(sorted(where))]
            loads.append(row)

with open(HERE + '/../results/loads.tsv', 'w') as f:
    print('build', 'target', 'call', 'message', 'plain loads of secrets in all runs', 'functions', 'loaded words that reach an address or a jump', 'functions', sep='\t', file=f)
    for row in sorted(loads):
        print(*row, sep='\t', file=f)
with open(HERE + '/../results/marks.tsv', 'w') as f:
    print('build', 'target', 'scheme', 'mark withheld', 'reports', 'calls', sep='\t', file=f)
    for key, n in sorted(marks.items()):
        print(*key, n, sep='\t', file=f)
