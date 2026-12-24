#!/usr/bin/env python3
"""Writes Gen/Asm/T.lean (the assembly of each target), Proof/Top/Stands/T.lean (the routines modelled in TCB/Standins.lean) and Proof/Kem/Proved/T.lean."""
import os
here = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../Proof')
os.makedirs(f'{here}/Top/Stands', exist_ok=True), os.makedirs(f'{here}/Kem/Proved', exist_ok=True)
x86 = lambda k: f'kem_{k} dsa_{k} dsa_avx2 dsa_avx512y edge_x86 edge_avx512'
arm = 'kem_neon dsa_neon dsa_sample_neon dsa_wide dsa_windows edge_a64'
for t, files, kem, keccak, edge, aim, ring, shape in [
        ('avx2', x86('avx2'), 'avx2', ['avx2'], 'edge_x86', 'avx2', 'avx2', 'x86 8'),
        ('avx512y', x86('avx512y'), 'avx512y', ['avx512y'], 'edge_x86', 'avx512y', 'avx512y', 'x86 8'),
        ('avx512', x86('avx512'), 'avx512', ['avx512'], 'edge_avx512', 'avx512', 'avx512', 'x86 16'),
        ('zen', x86('avx512'), 'avx512', ['avx512', 'zen'], 'edge_avx512', 'avx512', 'avx512', 'x86 16'),
        ('neon', arm, 'neon', ['neon'], 'edge_a64', 'neon', 'neon', 'neon')] + \
        [(t, arm, 'neon', [t], 'edge_a64', 'neon', 'wide', 'neon') for t in ('sha3', 'v2', 'apple')]:
    files = list(dict.fromkeys(files.split() + [f'keccak_{k}' for k in keccak]))
    module = lambda f: {'edge': 'Edge' + ('A64' if 'a64' in f else 'X86'), 'kecc': 'Keccak' + f[7:].capitalize()}.get(f[:4], f)
    a64 = 'true' if kem == 'neon' else 'false'
    os.makedirs(f'{here}/../Gen/Asm', exist_ok=True)
    open(f'{here}/../Gen/Asm/{t}.lean', 'w').write(''.join(f'import Gen.Code.{m}\n' for m in dict.fromkeys(map(module, files))) +
        f'namespace PQ.Top\nopen PQ.Code\ndef {t}Asm : List Isa.Core.Program := [{", ".join(files)}]\nend PQ.Top\n')
    copy = 'neon' if kem == 'neon' else 'avx2'
    rows = [(f'fastpq_edge_copy_{copy}', f'.copy {"true" if kem == "neon" else "false"}', f'Edge.copy_{copy}', None, 'edge_a64' if kem == 'neon' else 'edge_x86')]
    for n, tau in (44, 39), (65, 49), (87, 60):
        rows += [(f'fastpq_dsa_{f}{n}_{d}', kind, f'Dsa.{d}.{f}{n}.means', f'{d}.{f}{n}', 'dsa_windows' if d == 'neon' and f != 'verify_c' else f'dsa_{d}')
                 for f, d, kind in (('aim', aim, f'.aim {tau}'), ('hint_c', aim, f'.hintC {tau}'), ('verify_c', ring, '.verifyC'))]
    order = ['copy', 'avx2', 'avx512y', 'avx512', 'neon', 'wide']
    rows.sort(key=lambda r: order.index(r[3].split('.')[0]) if r[3] else 0)
    open(f'{here}/Top/Stands/{t}.lean', 'w').write(
        ''.join(f'import Proof.Code.{m}\n' for m in dict.fromkeys(map(module, files))) + ''.join(f'import Proof.Dsa.{r[3]}\n' for r in rows[1:]) +
        f'''import Proof.Edge.Copy
import Proof.Top.Called
import Gen.Asm.{t}
import Proof.Text.{t}
namespace PQ.Top
open PQ.Code
c_called {t}Calls Text.{t}
theorem {t}Calls.eq : among ("" :: {t}Calls.known) = [{', '.join(f'("{r[0]}", {r[1]})' for r in rows)}] := by decide +kernel
theorem {t}_stands : ∀ e ∈ called Text.{t}, Build.Stands ⟨{a64}, {t}Asm, Text.{t}⟩ (fun _ => True)
    (fun i o => Math.Dsa.Below 2 (Dsa.small i) → (Dsa.{shape}).target.C o (Dsa.small i)) e.1 e.2 := fun e he => by
  have := {t}Calls.eq ▸ {t}Calls.sub e he
  clear he
  revert e
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, true_and, Build.Stands]
  exact ⟨⟨{rows[0][4]}, by simp [{t}Asm], {rows[0][2]}⟩, {', '.join(f'⟨_, Means.has {r[2]} (by simp [{t}Asm]) (by decide +kernel)⟩' for r in rows[1:])}⟩
end PQ.Top
''')
    has = ' '.join(f'(by simp [Top.{t}Asm])' for _ in range(len(keccak) + 2))
    open(f'{here}/Kem/Proved/{t}.lean', 'w').write(f'''import Proof.Kem.Backed.{t}
import Proof.Kem.Ran.{t}
import Proof.Top.Stands.{t}
namespace PQ
theorem kem_{t} : ∃ K, Build.Proved ⟨{a64}, Top.{t}Asm, Text.{t}⟩ fun _ : Perm => Kem.api K "{t}" :=
  have b : Kem.{t}Build.Backed Top.{t}Asm := Kem.{t}_backed {has}
  ⟨_, b.proved Top.{t}_stands Kem.{t}Ran.all⟩
end PQ
''')
