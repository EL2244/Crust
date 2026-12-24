#!/usr/bin/env python3
"""Writes Proof/Kem/Backed/*.lean: the assembly of each target satisfies the contracts of the routines that ML-KEM calls."""
import os
here = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../Proof/Kem/Backed')
os.makedirs(here, exist_ok=True)
for kem in 'avx2 avx512y avx512 neon'.split():
    lists = f'(Acting.map fun _ k => Sample.kem_sample_{kem}.samples.kem_acts (by revert k; simp; omega)).append (.arithmetic {kem}_jobs {kem}_selects)'
    if kem == 'neon':
        lists = f'({lists}).append (.map fun x k => (neon_riding x k).acts)'
    open(f'{here}/{kem}File.lean', 'w').write(f'''import Proof.Kem.Backs
import Proof.Kem.Run.{kem}
import Proof.Sample.Acts
import Proof.Sample.Code.Kem{kem.capitalize()}Sample
namespace PQ.Kem
open PQ.Code
theorem {kem}_listed {{asm : List Isa.Core.Program}} (h : kem_{kem} ∈ asm) : Listed asm Kem.{kem} {kem}Kem :=
  Acting.listed ({lists}) (by decide +kernel) h
end PQ.Kem
''')
for t, kem, keccak, edge, wipe in [('avx2', 'avx2', ['avx2'], 'edge_x86', 'avx2'), ('avx512y', 'avx512y', ['avx512y'], 'edge_x86', 'avx2'),
                                   ('avx512', 'avx512', ['avx512'], 'edge_avx512', 'avx512'), ('zen', 'avx512', ['avx512', 'zen'], 'edge_avx512', 'avx512')] + \
        [(t, 'neon', [t], 'edge_a64', 'neon') for t in ('neon', 'sha3', 'v2', 'apple')]:
    files = [f'kem_{kem}'] + [f'keccak_{k}' for k in keccak] + [edge]
    open(f'{here}/{t}.lean', 'w').write(f'''import Proof.Kem.Backed.{kem}File
import Proof.Top.Pools.{t}
import Proof.Top.Wipes
namespace PQ.Kem
open PQ.Code
theorem {t}_backed {{asm : List Isa.Core.Program}} {' '.join(f'(h{i} : {f} ∈ asm)' for i, f in enumerate(files))} : {t}Build.Backed asm where
  calls := ({kem}_listed h0).append (.pool (by decide +kernel) (Top.{t}Pool_acts {' '.join(f'h{i + 1}' for i in range(len(keccak)))}))
  wipe := ⟨_, h{len(files) - 1}, Top.wipe_{wipe}_has⟩
  sane := by decide +kernel
end PQ.Kem
''')
