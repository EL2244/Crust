#!/usr/bin/env python3
"""Checks that the tables of ../Parameters.lean are those of the prototype's sets.py."""
import os
import re
import sys

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, *['..'] * 4, 'code', 'commitments', 'field-challenge-stateless-balance'))
from sets import LISTED, SETS, TIES

text = open(os.path.join(here, '..', 'Parameters.lean'), encoding='utf8').read()
numbers = lambda pattern: re.findall(r'-?[\d.]+', re.search(pattern, text, re.S).group(1))
ok = True
for key, s in SETS.items():
    kinds = ['key', 'word'] + ['word'] * s['assets'] + ['plain'] * ('plain' in s['types']) + ['pad']
    want = [s[x] for x in ('K', 'n', 'M', 'nstar', 'sz', 'tau2', 'B2')]
    want += [s['types'][k][i] for k in kinds for i in (0, 1, 3)]
    name = 'set' + key.replace(' assets', 'a')
    same = numbers('def %s : Table := ⟨(.*?)⟩' % name) == list(map(str, want))
    if 'list' in s['types']:
        D, m, _, bound = s['types']['list']
        same &= numbers('listType : RowType := ⟨true, true,(.*?)⟩') == [str(D), str(m), '0.' + bound]
        same &= numbers(name + r'\.scheme [^\n]*listType, (\d+),') == [str(TIES - 1)]
    if s['assets']:
        same &= numbers('BoundAssets ⟨' + name + r'[^\n]*, (\d+)⟩') == [str(LISTED)]
    print('set', key, 'agrees' if same else 'DIFFERS')
    ok &= same
sys.exit(not ok)
