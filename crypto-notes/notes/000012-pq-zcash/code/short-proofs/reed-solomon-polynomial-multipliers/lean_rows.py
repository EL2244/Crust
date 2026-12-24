#!/usr/bin/env python3
"""lean_rows.py: compares parameter_sets.jsonl with the rows that Lean checks, in RowCerts/ of the Lean folder.
Each set must have a row of its own with the same sizes, strata, cleared degree, target and factors."""
import collections, glob, json, os, re
from fractions import Fraction as Fr
from round_errors import frac
here = os.path.dirname(os.path.abspath(__file__))
lean = os.path.join(here, '..', '..', '..', 'lean', 'short-proofs', 'reed-solomon-polynomial-multipliers', 'RowCerts')

def split(s):
    """the top-level fields of a Lean tuple or anonymous constructor"""
    out, depth, cur = [], 0, ''
    for ch in s[1:-1]:
        depth += (ch in '(⟨[') - (ch in ')⟩]')
        if ch == ',' and depth == 0: out.append(cur); cur = ''
        else: cur += ch
    return out + [cur]
def nat(s):
    m = re.fullmatch(r'\(?p2 (\d+) (\d+)\)?', s.strip())
    return int(m[1]) << int(m[2]) if m else int(s.strip('() '))
def ratio(s): a, b = split(s); return Fr(nat(a), nat(b))

def from_lean(row):
    f = split(row); n, dom, _, _, k, e, r, A, s, _, w = map(nat, f[:11])
    kind, *arg = re.findall(r'\.\w+|\([^()]*(?:\([^()]*\))?[^()]*\)|\d+', f[15])
    wt = {'.direct': lambda: k + r - 1, '.modulo': lambda: 2 * k + r - 2, '.given': lambda: nat(arg[0]), '.poly': lambda: k + nat(arg[5]) + r - 1}[kind]()
    x = list(map(int, re.findall(r'\d+', f[16]))); t = sum(x[1::2])
    rounds = [split(y) for y in f[17:20]]
    return (n, dom, k, e, r, A, s, w, t, wt, ratio(rounds[0][2]), *(ratio(y[1]) for y in rounds[:2]), ratio(rounds[2][1]), ratio(rounds[2][2]), ratio(rounds[2][0]))

def from_json(x):
    g = lambda key, d: frac(x.get(key, d)); lam = Fr(str(x['lam'])); t = sum(c for _, c in x['points'][1:])
    return (x['n'], x['dom'], x['k'], x['e'], x['r'], x['A'], x['s'], x['w'], t, x['wt'], lam,
            g('m1', 1) / g('slack', 1), g('mz', 1) / g('slack', 1), g('mq', 1) / g('slack', 1), lam - g('fq', 0), g('merge', 0))

rows = [from_lean(l.strip().rstrip(',]')) for p in sorted(glob.glob(lean + '/*.lean')) for l in open(p) if l.lstrip().startswith('⟨')]
sets = [from_json(json.loads(l)) for l in open(os.path.join(here, 'parameter_sets.jsonl'))]
a, b = collections.Counter(sets), collections.Counter(rows)
print(len(sets), 'sets,', len(rows), 'rows in Lean;', sum((a - b).values()), 'sets without a row,', sum((b - a).values()), 'rows without a set')
for x in a - b: print('set', sets.index(x) + 1, *x)
for x in b - a: print('row', *x)
