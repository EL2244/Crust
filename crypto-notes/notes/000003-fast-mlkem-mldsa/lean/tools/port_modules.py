#!/usr/bin/env python3
"""Writes Proof/Port/Run: the modules that execute the straight-line Keccak and ML-KEM routines of the portable C and prove their contracts, and the top-level functions."""
import os
here = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../Proof/Port/Run')
os.makedirs(here, exist_ok=True)
def write(name, text): open(f'{here}/{name}.lean', 'w').write(text)

ones = [(r, c) for r in (17, 21) for c in range(1, 13)]
for r, c in ones:
    write(f'One{8 * r}_{c}', f'import Proof.Port.Keccak\nnamespace PQ.Port\nkeccak_flat one{8 * r}_{c} {r} {c}\nend PQ.Port\n')
KD = {2: (10, 4), 3: (10, 4), 4: (11, 5)}
jobs = {'pack12': 'pack12 T', 'unpack12': 'unpack12', 'prepare': 'prepare T'}
for n in 2, 3: jobs |= {f'noise_ntt{n}': f'noiseNtt {n}', f'noise_prepare{n}': f'noisePrepare {n}'}
for n in 10, 11: jobs |= {f'expand_prepare{n}': f'expandPrepare {n}'}
for k, (u, v) in KD.items():
    jobs |= {f'key_row{k}': f'keyRow T {k}', f'encrypt_u{k}': f'encryptU {k} {u}', f'encrypt_v{k}': f'encryptV {k} {v}', f'decrypt{k}': f'decrypt {k} {v}'}
head, foot = 'namespace PQ.Kem.Portable\n', 'end PQ.Kem.Portable\n'
rest = lambda f: f'{f}Lanes.met {f}.found {f}.own {f}.flat (by kernel_rfl) {f}.wf\n'
for f, j in jobs.items():
    own = 'crypt' in f
    write(f, f'import Proof.Port.Text\nimport Proof.Port.KemJobs\n{head}c_function {f} Port.kemText "fastpq_kem_{f}_portable" (jobs T 0 [{j}]).sig\n{foot}')
    write(f + 'Lanes', f'import Proof.Port.Run.{f}\nimport Proof.Port.KemGives\n{head}lanes {f}Lanes {f}.fn ' + (f'(claim ({j}))' if own else f'(({j}).claim T)') +
          f'\ntheorem {f}_does : Does "fastpq_kem_{f}_portable" (jobs T 0 [{j}]) :=\n  does (' + ('squeezes' if own else 'Job.gives') + f' (by decide +kernel)) {rest(f)}{foot}')
sizes = {k: 32 * (k * u + v) for k, (u, v) in KD.items()}
for k, n in sizes.items():
    f = f'select{k}'
    write(f, f'import Proof.Port.Text\nimport Proof.Port.KemJobs\n{head}c_function {f} Port.kemText "fastpq_kem_{f}_portable" (select T {n} 0).sig\n{foot}')
    write(f + 'Lanes', f'import Proof.Port.Run.{f}\nimport Proof.Port.KemGives\n{head}lanes {f}Lanes {f}.fn (selectClaim {n})\n'
          f'theorem {f}_does : Does "fastpq_kem_{f}_portable" (select T {n} 0) :=\n  selects (select_gives (by decide) (by decide +kernel)) {rest(f)}{foot}')
cons = lambda l: ''.join(f'List.forall_mem_cons.2 ⟨{x}, ' for x in l) + 'List.forall_mem_nil _' + '⟩' * len(l)
write('Lists', 'import Proof.Port.KemJobs\n' + head +
      'def jobList : List (String × List Job × Nat) := [' + ', '.join(f'("fastpq_kem_{f}_portable", [{j}], 0)' for f, j in jobs.items()) + ']\n'
      'def selectList : List (String × Nat × Nat) := [' + ', '.join(f'("fastpq_kem_select{k}_portable", {n}, 0)' for k, n in sizes.items()) + ']\n' + foot)
write('Kem', 'import Proof.Port.Run.Lists\n' + ''.join(f'import Proof.Port.Run.{f}Lanes\n' for f in list(jobs) + [f'select{k}' for k in sizes]) + head +
      'theorem jobs_done : ∀ e ∈ jobList, Does e.1 (jobs T e.2.2 e.2.1) := ' + cons([f + '_does' for f in jobs]) + '\n'
      'theorem selects_done : ∀ e ∈ selectList, Does e.1 (select T e.2.1 e.2.2) := ' + cons([f'select{k}_does' for k in sizes]) + '\n' + foot)
write('Keccak', ''.join(f'import Proof.Port.Run.One{8 * r}_{c}\n' for r, c in ones) + 'namespace PQ.Port\n' + ''.join(
      f'theorem one{8 * r} : ∀ c ∈ Keccak.counts, Absorbing "fastpq_keccak_one{8 * r}_portable" {r} c := ' +
      cons([f'one{8 * r}_{c}.steady' for c in range(1, 13)]) + '\n' for r in (17, 21)) + 'end PQ.Port\n')
NAMES = 'keygen encaps decaps prepare_ek prepare_dk keygen_prepared encaps_prepared decaps_prepared'.split()
for n in 512, 768, 1024:
    for half in 0, 1:
        write(f'Top{n}{"ab"[half]}', f'import Proof.Port.KemTop\n{head}open Spec.Kem\n' + ''.join(
            f'port_top {f}{n} p{n} {i} "fastpq_mlkem{n}_{f}_portable"\n' for i, f in enumerate(NAMES) if i % 2 == half) + foot)
write('Top', ''.join(f'import Proof.Port.Run.Top{n}{h}\n' for n in (512, 768, 1024) for h in 'ab') + head +
      'theorem top : All := (by\n'
      '  simp only [All, sets, List.range, List.range.loop, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]\n'
      '  exact ⟨' + ', '.join('⟨' + ', '.join(f'{f}{n}.ran' for f in NAMES) + '⟩' for n in (512, 768, 1024)) + '⟩)\n' + foot)
