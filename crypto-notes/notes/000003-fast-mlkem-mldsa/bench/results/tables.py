"""Prints the speed tables: microseconds from warm.tsv, speedups from speed.tsv. python3 tables.py [ALGORITHM ...]"""
import csv
import os
import sys

read = lambda name: list(csv.DictReader(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), name)), delimiter='\t'))
time = {(r['cpu'], r['algorithm'], r['operation']): float(r['us']) for r in read('warm.tsv')}
ratio = {(r['cpu'], r['algorithm'], r['operation']): float(r['its ratio']) for r in read('speed.tsv') if r['state'] == 'warm'}
for a in sys.argv[1:] or dict.fromkeys(k[1] for k in time):
    x, y = ('encaps', 'decaps') if 'KEM' in a else ('sign', 'verify')
    ops = ['keygen', x, y, x + ', precomputed key', y + ', precomputed key']
    print(f'| {a} | ' + ' | '.join(o.replace(' key', '') for o in ops) + ' |\n|---' + '|--:' * 5 + '|')
    for c in dict.fromkeys(k[0] for k in time):
        print(f'| {c} | ' + ' | '.join(f'{time[c, a, o]:.{1 if time[c, a, o] >= 10 else 2}f}' + (f' ({ratio[c, a, o]:.2f})' if (c, a, o) in ratio else '') for o in ops) + ' |')
    print()
