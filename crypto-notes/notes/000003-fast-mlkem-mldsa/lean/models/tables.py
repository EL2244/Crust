#!/usr/bin/env python3
"""tables.py x86|a64 SHOWN: x86.tsv or a64.tsv against the assembly files and the model.
SHOWN is the output of the program shown for all lines.
The rows are exactly the instructions of the files, and the columns on leakage and unspecified results are true of them."""
import collections, os, re, subprocess, sys
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
from a64_classes import kind
arch = sys.argv[1]
head, *rows = [l.rstrip('\n').split('\t') for l in open(f'{here}/{arch}.tsv') if l[0] != '#']
rows = {r[0]: dict(zip(head, r)) for r in rows}
row = kind if arch == 'a64' else lambda l: (lambda m: m if m in rows else re.sub(r'(mov[zs])..$', r'\1x', m) if re.match('mov[zs]', m) else m[:-1])(l.split()[0])
bad = []
# the rules of TCB/Observer.lean: fmov and the standard ones
text = open(here + '/../TCB/Observer.lean').read() + open(here + '/../../../000015-processor-model/lean/Isa/Instr.lean').read()
seen = set(re.findall(r'\.(\w+)', ''.join(re.findall(r'def (?:observer|Observer.standard) : Observer := (.*)', text))))
leaks, quiet, open_, rules = collections.Counter(), collections.Counter(), set(), collections.defaultdict(set)
for l in open(sys.argv[2]):
    text, shown, undef = l.rstrip('\n').split('\t')
    shown = seen & set(shown.split())
    (leaks if shown else quiet)[row(text)] += 1
    rules[row(text)] |= shown
    if undef != '[]': open_.add(row(text))
bad += [f'{k}: no row' for k in (leaks + quiet).keys() - rows.keys()] + [f'{k}: not in the files' for k in rows.keys() - (leaks + quiet).keys()]
for k, r in rows.items():
    if arch == 'x86' and r['shown'] != (' '.join(sorted(rules[k])) or '-'): bad.append(f'{k}: shown {rules[k]}')
    if arch == 'a64' and (k in quiet if 'not listed' in r['timing'] else k in leaks): bad.append(f'{k}: timing')
    if ('left open' in r['remarks']) != (k in open_): bad.append(f'{k}: left open')
if arch == 'x86':
    shapes = collections.defaultdict(set)
    for l in subprocess.run([sys.executable, here + '/used.py'], capture_output=True, text=True, check=True).stdout.splitlines():
        shapes[row(l)] |= set(l.split()[1:])
    bad += [f'{k}: shapes {" ".join(sorted(s))}' for k, s in shapes.items() if k in rows and s != set(rows[k]['shapes'].split())]
timing = collections.Counter(r['timing'] for r in rows.values())
print(f'{arch}.tsv: {len(rows)} rows (' + ', '.join(f'{n} {k}' for k, n in timing.most_common()) + f'), {len(bad)} wrong', *sorted(bad), sep='\n  ')
sys.exit(bool(bad))
