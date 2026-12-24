#!/usr/bin/env python3
"""Prints from results.csv and attempts.csv the tables of README.md, ../README.md and the paper, and the ratios that they quote. tables.txt is its output."""
import csv, os, re
H = os.path.dirname(os.path.abspath(__file__))
R = {(r['core'], r['set'], r['library'], r['operation']): r for r in csv.DictReader(open(H + '/results.csv'))}
cores, S = sorted({k[0] for k in R}), ('44', '65', '87')
v = lambda c, s, l, op, k='mean_us': float(R[c, s, l, op][k])
row = lambda c, l, op, k='mean_us', sep=' / ', f=',.0f': sep.join(format(v(c, s, l, op, k), f) for s in S)
clock = lambda c: f"{v(c, '44', 'binary', 'sign', 'mhz') / 1000:.2f}"
print('# bench/README.md')
for c in cores:
    print(f'\n**{c}, {clock(c)} GHz**\n\n| library | keygen | sign, median | sign, mean | verify |\n|-|-|-|-|-|')
    for l in dict.fromkeys(k[2] for k in R if k[0] == c):
        print(f"| {l} | {row(c, l, 'keygen', 'median_us')} | {row(c, l, 'sign', 'median_us')} | {row(c, l, 'sign')} | {row(c, l, 'verify', 'median_us')} |")
        if (c, '44', l, 'quick') in R: print(f"| {l}, quick | | {row(c, l, 'quick', 'median_us')} | {row(c, l, 'quick')} | |")
names = (('binary', 'binary, quiet', 'our binary'), ('generated-c', 'generated C, gcc -O2', 'generated C, gcc -O2'), ('openssl', 'OpenSSL 3.5.9', 'OpenSSL 3.5.9'),
         ('aws-lc', 'AWS-LC 5.12', 'AWS-LC 5.12.0'), ('note-000003', 'note 000003', 'note 000003'))
print('\n# README.md\n\n| | core | keygen | sign | verify |\n|---|---|--:|--:|--:|')
for c in cores:
    for l, n, _ in names:
        print(f"| {n} | {c + ' ' if l == 'binary' else ''}| {row(c, l, 'keygen')} | {row(c, l, 'sign')} | {row(c, l, 'verify')} |")
        if l == 'binary': print(f"| binary, quick | | | {row(c, l, 'quick')} | |")
print('\n# writeup/4-basis.tex')
for c in cores:
    print(f'\n{c}, {clock(c)} GHz')
    for l, _, n in names:
        t = lambda op: row(c, l, op, 'mean_us', ', ', '.0f')
        print(f"{n} & {t('keygen')} & " + (f"{t('sign')} & {t('quick')}" if (c, '44', l, 'quick') in R else r'\multicolumn{2}{c}{%s}' % t('sign')) + f" & {t('verify')}" + r'\\')
print('\n# ratios of means')
span = lambda x: f'{min(x):.1f} to {max(x):.1f}'
for c in cores:
    q = lambda a, b, op='sign': ' / '.join(f'{v(c, s, a, op) / v(c, s, b, op):.2f}' for s in S)
    print(f"{c}: quiet signing, OpenSSL over binary {q('openssl', 'binary')}, binary over AWS-LC {q('binary', 'aws-lc')}, over note 000003 {q('binary', 'note-000003')}, over generated C {q('binary', 'generated-c')}")
    for l in 'binary', 'generated-c': print(f"{c}: {l}, quick signing saves, in %:", ' / '.join(f"{100 - 100 * v(c, s, l, 'quick') / v(c, s, l, 'sign'):.1f}" for s in S))
    print(f'{c}: the shell adds, in %:', span([100 * v(c, s, 'binary+shell', op) / v(c, s, 'binary', op) - 100 for s in S for op in ('keygen', 'sign', 'quick', 'verify')]))
    print(f"{c}: binary, thousands of cycles: keygen {row(c, 'binary', 'keygen', 'mean_kcycles')}, quiet signing {row(c, 'binary', 'sign', 'mean_kcycles')}, verify {row(c, 'binary', 'verify', 'mean_kcycles')}")
    print(f'{c}: largest difference between the halves of the runs, in %:', max(float(r['spread_pct']) for k, r in R.items() if k[0] == c))
print('\n# attempts')
A = {r['set']: r for r in csv.DictReader(open(H + '/attempts.csv'))}
E = dict(re.findall(r'^(\d+): .*mean attempts ([\d.]+)', open(H + '/../code/tools/empty-keys.txt').read(), re.M))
print('mean over the cases', ' / '.join(f"{float(A[s]['mean']):.2f}" for s in S) + ', expected', ' / '.join(E[s] for s in S))
for c in cores:      # the time of an attempt is taken from the gap between mean and median
    shift = {s: (float(E[s]) - float(A[s]['mean'])) * (1 - v(c, s, 'binary', 'sign', 'median_us') / v(c, s, 'binary', 'sign')) / (float(A[s]['mean']) - float(A[s]['median'])) for s in S}
    print(f'{c}: binary, quiet signing at the expected number, change in %:', ' / '.join(f'{100 * shift[s]:+.1f}' for s in S) + '; thousands of cycles',
          ' / '.join(f"{v(c, s, 'binary', 'sign', 'mean_kcycles') * (1 + shift[s]):,.0f}" for s in S))
print('\n# signing with ML-DSA-65 on Ice Lake, beside the comparison in note 000003')
T = next(r for r in csv.DictReader(open(H + '/../../000003-fast-mlkem-mldsa/bench/results/speed.tsv'), delimiter='\t')
         if (r['cpu'], r['state'], r['algorithm'], r['operation']) == ('Ice Lake', 'warm', 'ML-DSA-65', 'sign'))
t = lambda l: v('Ice Lake', '65', l, 'sign') / v('Ice Lake', '65', 'note-000003', 'sign')
for l in 'verified-garbage', 'liboqs', 'wolfSSL', 'mldsa-native', 'formosa-libjade', 'AWS-LC': print(f"{l}: over note 000003 {float(T[l]):.2f}, binary over it {t('binary') / float(T[l]):.1f}")
print(f"AWS-LC over note 000003 in results.csv {t('aws-lc'):.2f}")
