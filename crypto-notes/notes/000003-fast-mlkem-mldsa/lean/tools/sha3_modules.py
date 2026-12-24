#!/usr/bin/env python3
"""Writes Proof/Sha3/Text and Proof/Sha3/Proved: for each target the checks of its translation unit, and the claim."""
import os, re
top = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../Proof')
for t, a64, stack in re.findall(r'one136_(\w+)", .absorbs (\w+) (\d+) 17', open(f'{top}/Top/Pools.lean').read()):
    a, b = (f'"fastpq_keccak_one{r}_{t}"' for r in (136, 168))
    files = {'Text': f'''import Proof.Sha3.Final
import Proof.Text.{t}
namespace PQ.Sha3.{t}
open NistP.Edge
def pair : Pair := ⟨{a}, {b}, {a64}, {stack}⟩
def zeros : Nat × List Init := Text.{t}.data.headD default
def part : Program := pair.part zeros
quiet_plan plan for part, [("absorb_at", []), ("squeeze_at", [])], [{a}, {b}, "keccak_one"], []
theorem checked : pair.checks zeros "{t}" (Top.linked Text.{t}) = true := by decide +kernel
end PQ.Sha3.{t}
''', 'Proved': f'''import Proof.Sha3.Text.{t}
import Proof.Top.Pools.{t}
import Proof.Top.Stands.{t}
namespace PQ
theorem sha3_{t} : ∃ Is, Sha3.Proper Is ∧ Build.Proved ⟨{a64}, Top.{t}Asm, Text.{t}⟩ fun _ : Perm => Sha3.api Is "{t}" :=
  Sha3.proved Sha3.{t}.checked (fun _ => Sha3.{t}.plan.quiet) rfl (by decide) (by simp [Top.{t}Pool, Sha3.{t}.pair]) (by simp [Top.{t}Pool, Sha3.{t}.pair])
    (Top.{t}Pool_acts {'(by simp [Top.%sAsm]) ' % t * open(f'{top}/Top/Pools/{t}.lean').read().count('∈ asm)')}) Top.{t}_stands
end PQ
'''}
    for d, s in files.items():
        os.makedirs(f'{top}/Sha3/{d}', exist_ok=True)
        open(f'{top}/Sha3/{d}/{t}.lean', 'w').write(s)
