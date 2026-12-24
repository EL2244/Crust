#!/usr/bin/env python3
"""Writes Proof/Kem/Ran/T/*.lean: two modules for each target and parameter set of ML-KEM, and Proof/Kem/Ran/T.lean, which collects them."""
import os
here = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../Proof')
NAMES = 'keygen encaps decaps prepare_ek prepare_dk keygen_prepared encaps_prepared decaps_prepared'.split()


def write(path, text):
    os.makedirs(os.path.dirname(f'{here}/{path}'), exist_ok=True)
    open(f'{here}/{path}', 'w').write(text)


for t in 'avx2 avx512y avx512 zen neon sha3 v2 apple'.split():
    for n in 512, 768, 1024:
        for half in 0, 1:
            runs = ''.join(f'kem_top {f}{n} Text.{t} {t}Build p{n} {i} "fastpq_mlkem{n}_{f}_{t}"\n' for i, f in enumerate(NAMES) if i % 2 == half)
            write(f'Kem/Ran/{t}/P{n}{"ab"[half]}.lean',
                  f'import Proof.Kem.Final\nimport Proof.Text.{t}\nnamespace PQ.Kem.{t}Ran\nopen Spec.Kem\n{runs}end PQ.Kem.{t}Ran\n')
    imports = ''.join(f'import Proof.Kem.Ran.{t}.P{n}{h}\n' for n in (512, 768, 1024) for h in 'ab')
    cases = ', '.join('⟨' + ', '.join(f'{f}{n}.ran' for f in NAMES) + '⟩' for n in (512, 768, 1024))
    write(f'Kem/Ran/{t}.lean', f'{imports}namespace PQ.Kem.{t}Ran\n'
          f'theorem all : Blind (Top.linked Text.{t}) (fun π => @Build.Routines π {t}Build) fun _ : Perm => api (keys {t}Build.L) "{t}" := Build.all (by\n'
          f'  simp only [sets, List.range, List.range.loop, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]\n'
          f'  exact ⟨{cases}⟩)\nend PQ.Kem.{t}Ran\n')
