"""Writes bases.h from the constants of the Lean validator (Const.lean)."""
import os, re
here = os.path.dirname(os.path.abspath(__file__))
lean = open(here + '/../../../../../../lean/systems/lean-validator-trust/Validator/ValidatorParts/Const.lean').read()
o = ['// bases.h: written by make_bases.py. Each element is its low word and then its high word.', '#pragma once', 'namespace pv {']
for n in 'CB TF DB THS IO ZE ZI WC DUa DUt'.split():
    v = [int(x, 0) for x in re.findall(r'0x[0-9a-fA-F]+|\d+', re.search(r'def %sN : List Nat := \[(.*?)\]' % n, lean, re.S).group(1))]
    o.append('static const unsigned long long %s_[] = {' % n)
    o += ['  ' + ' '.join('0x%x, 0x%x,' % (x % 2**64, x >> 64) for x in v[i:i + 2]) for i in range(0, len(v), 2)]
    o.append('};')
o.append('static const int TI_[] = {%s};' % ', '.join(re.findall(r'\d+', re.search(r'def TI : List Nat := \[(.*?)\]', lean, re.S).group(1))))
o.append('}')
open(here + '/bases.h', 'w').write('\n'.join(o) + '\n')
