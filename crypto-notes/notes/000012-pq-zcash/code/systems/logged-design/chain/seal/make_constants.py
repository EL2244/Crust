"""Writes constants.h: the bases and the shapes of the block proof, read from the Lean validator's Const.lean and from seal_shapes.txt."""
import os, re, sys
here = os.path.dirname(os.path.abspath(__file__))
note = os.path.join(here, '../../../../..')
lean = open(note + '/lean/systems/lean-validator-trust/Validator/ValidatorParts/Const.lean').read()
out = ['// constants.h: written by make_constants.py.', '#pragma once', '#include <cstdint>', 'namespace seal {']
for name in 'CB TF DB THS IO OI ZE ZI WC DUa DUt'.split():
    body = re.search(r'def %sN : List Nat := \[(.*?)\]' % name, lean, re.S).group(1)
    v = [int(x, 0) for x in re.findall(r'0x[0-9a-fA-F]+|\d+', body)]
    out.append('static const uint64_t %s_WORDS[%d][2] = {' % (name, len(v)))
    out += ['  {0x%016x, 0x%016x},' % (x % 2**64, x >> 64) for x in v]
    out.append('};')
taps = re.findall(r'\d+', re.search(r'def TI : List Nat := \[(.*?)\]', lean, re.S).group(1))
out.append('static const int THETA_INVERSE_TAPS[%d] = {%s};' % (len(taps), ', '.join(taps)))
out.append('// An entry: sites, P, g, the number of levels, then 16 words for each of three levels.')
out.append('static const uint32_t SHAPE_WORDS[105][52] = {')
for l in open(note + '/code/shared/logged-design/seal_shapes.txt'):
    w = l.strip().split(',')
    out.append('  {%s},' % ', '.join(w + ['0'] * (52 - len(w))))
out += ['};', '}']
open(sys.argv[1] if len(sys.argv) > 1 else here + '/constants.h', 'w').write('\n'.join(out) + '\n')
