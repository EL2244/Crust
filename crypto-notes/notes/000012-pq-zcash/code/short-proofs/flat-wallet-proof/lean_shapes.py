#!/usr/bin/env python3
# lean_shapes.py : finds, for each line of one-tree/shapes.txt, the theorem of FlatWalletRowShapes.lean at that shape, and checks that its hypotheses admit the line.
# The values come from the theorems' statements. The last lines change one number of each line; every changed line must be refused.
import os, re, sys
H = os.path.dirname(os.path.abspath(__file__))
text = open(H + '/../../../lean/short-proofs/flat-wallet-proof/FlatWalletRowShapes.lean').read()
STATEMENT = re.compile(
    r'theorem (?P<name>\w+) \(S : Shape [^\n]*? hc (?P<mb>\d+) (?P<J>\d+)\)[^\n]*?\(A : Fin (?P<q>\d+) → Finset F\)\s+'
    r'\(r4 : Rows4 r lh\) \(hr : r ≤ (?P<rows>\d+)\) \(hι : Fintype.card ι = (?P<n>\d+)\)[^;]*?'
    r'if s.1 < (?P<tx>\d+) then 2 \^ (?P<deep>\d+) else 2 \^ (?P<d>\d+)\)[^;]*?widen True \(Fin (?P<p>\d+) →[^;]*?'
    r'\.2\) (?P<a>\d+) \(1 / 2 \^ 132\) \(1 / 2 \^ (?P<test>\d+)\) \(1 / 2 \^ (?P<last>\d+)\)\)')
theorems = [{k: v if k == 'name' else int(v) for k, v in m.groupdict().items()} for m in STATEMENT.finditer(text)]
assert len(theorems) == len(re.findall(r'^theorem ', text, re.M)), 'a statement was not read'
FIELDS = 'J q tx d p a gq id mb gg pm'.split()

def admit(s):
    """The theorem whose hypotheses the shape s meets, or None."""
    for t in theorems:
        if (all(t[k] == s[k] for k in ('J', 'q', 'tx', 'd', 'p', 'a', 'mb')) and t['deep'] == s['d'] + 1
                and t['n'] == (s['q'] + s['tx']) << s['d'] and s['pm'] == 1 and s['rows'] <= t['rows']
                and s['gq'] >= 132 - t['last'] and s['gg'] >= 132 - t['test']):
            return t

lines = []
for line in open(H + '/one-tree/shapes.txt'):
    name, shape, rows = line.split()
    lines.append((name, dict(zip(FIELDS, map(int, shape.split(','))), rows=int(rows))))
bad = 0
for name, s in lines:
    t = admit(s)
    bad += t is None
    print(name, 'rows', s['rows'], f"{t['name']} rows <= {t['rows']}" if t else 'NO THEOREM')
print('lines', len(lines), 'theorems used', len({t['name'] for t in (admit(s) for _, s in lines) if t}), 'of', len(theorems))
for key, change in (('rows', None), ('p', -1), ('a', -1), ('gq', -1), ('gg', -1), ('d', 1), ('mb', 1), ('pm', -1)):
    passed = sum(admit({**s, key: s[key] + change if change else admit(s)['rows'] + 1}) is not None for _, s in lines if admit(s))
    bad += passed
    print('changed', key + ':', passed, 'admitted')
sys.exit(bad > 0)
