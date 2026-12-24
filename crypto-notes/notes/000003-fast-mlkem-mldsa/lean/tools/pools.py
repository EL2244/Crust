#!/usr/bin/env python3
"""Writes Proof/Top/Pools.lean and Proof/Top/Pools/T.lean: the Keccak routines of each target."""
import os, re
from keccak import claims
here = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../Proof')
lines = [(n, *re.fullmatch(r'(\w+) keccak_(\w+) ("\w+") (.*)', c).groups(), m) for m, n, c in claims]
os.makedirs(f'{here}/Top/Pools', exist_ok=True)
out = 'import Proof.Top.Families\n/-! # The Keccak routines of each target (written by tools/pools.py) -/\nnamespace PQ.Top\nopen PQ.Keccak\n'
for t in 'avx2 avx512y avx512 zen neon sha3 v2 apple'.split():
    own = [x for x in lines if x[2] == t or t == 'zen' and x[1] == 'Seeds' and x[2] == 'avx512']
    out += f'\ndef {t}Pool : List (String × Family) := [\n' + ',\n'.join(f'  ({x[3]}, .{x[1].lower()} {x[4]})' for x in own) + ']\n'
    files = sorted({x[2] for x in own})
    text = ''.join(f'import Proof.Keccak.Routines.{x[5]}\n' for x in own) + 'import Proof.Top.Pools\nimport Proof.Top.Backs\nnamespace PQ.Top\nopen PQ.Keccak PQ.Code\n'
    text += ''.join(f'theorem {t}Pool.real{i} : Family.real (.{x[1].lower()} {x[4]}) keccak_{x[2]} = true := by decide +kernel\n' for i, x in enumerate(own))
    text += f'theorem {t}Pool_acts {{asm : List Isa.Core.Program}} ' + ' '.join(f'(h{f} : keccak_{f} ∈ asm)' for f in files)
    text += f' : ∀ e ∈ callsOf {t}Pool, ∃ p ∈ asm, Callable p e.1 (e.2.1.meaning e.2.2).sig ∧ PQ.Acts p e.1 (e.2.1.meaning e.2.2) :=\n  callsOf_acts <|\n'
    text += ''.join(f'  List.forall_mem_cons.2 ⟨⟨_, h{x[2]}, {t}Pool.real{i}, {x[5]}.holds⟩,\n' for i, x in enumerate(own)) + '  List.forall_mem_nil _' + '⟩' * len(own) + '\nend PQ.Top\n'
    open(f'{here}/Top/Pools/{t}.lean', 'w').write(text)
open(f'{here}/Top/Pools.lean', 'w').write(out + '\nend PQ.Top\n')
