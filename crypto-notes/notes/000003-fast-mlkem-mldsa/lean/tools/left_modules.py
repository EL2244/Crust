#!/usr/bin/env python3
"""Writes Proof/Left/Ran/T/*.lean, the runs of the checker for what calls leave, and Proof/Left/Tidy/T.lean, the claim."""
import os
here = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../Proof')
KEM = 'keygen encaps decaps prepare_ek prepare_dk keygen_prepared encaps_prepared decaps_prepared'.split()
DSA = ('keygen sign sign_mu verify verify_mu prepare_sk keygen_prepared sign_prepared sign_prepared_mu prepare_pk verify_prepared '
       'verify_prepared_mu').split()
camel = lambda f: f.split('_')[0] + ''.join(x.capitalize() for x in f.split('_')[1:])


def write(path, text):
    os.makedirs(os.path.dirname(f'{here}/Left/{path}'), exist_ok=True)
    open(f'{here}/Left/{path}', 'w').write(text)


for t in 'avx2 avx512y avx512 zen neon sha3 v2 apple'.split():
    kem, dsa = f'Kem.{t}Build', 'Dsa.' + {'neon': 'neonB'}.get(t, t)
    tables = {'kem': f'(kemTable {kem})', 'dsa': f'(dsaTable {dsa})', 'sha3': f'(sha3Table Sha3.{t}.pair)'}
    space = lambda body: f'namespace PQ.Left.{t}\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option Elab.async false\n{body}end PQ.Left.{t}\n'
    run = lambda name, s, f, a: f'left_run {name} Text.{t} {tables[s]} {s}Keys "{f}_{t}" ({a})\n'
    write(f'Ran/{t}/Keys.lean', f'import Proof.Left.Targets\nimport Proof.Sha3.Text.{t}\n' + space(
        ''.join(f'left_keys {s}Keys Text.{t} {tables[s]}\n' for s in tables) +
        run('absorb', 'sha3', 'fastpq_sha3_absorb', 'sha3Job false') + run('squeeze', 'sha3', 'fastpq_sha3_squeeze', 'sha3Job true') +
        run('mu', 'dsa', 'fastpq_mldsa_mu', f'dsaJob {dsa} 44 none')))
    modules = []
    groups = [(f'Kem{n}', 'kem', n, KEM) for n in (512, 768, 1024)]
    for n in 44, 65, 87:
        groups += [(f'{camel(f).capitalize()}{n}', 'dsa', n, [f]) for f in DSA if f.startswith('sign')]
        groups += [(f'Keygen{n}', 'dsa', n, [f for f in DSA if f[:3] in ('key', 'pre')]), (f'Verify{n}', 'dsa', n, [f for f in DSA if f[:3] == 'ver'])]
    for m, s, n, fs in groups:
        job = lambda f: f'kemJob {kem} Spec.Kem.p{n} {KEM.index(f)}' if s == 'kem' else f'dsaJob {dsa} {n} (some .{camel(f)})'
        write(f'Ran/{t}/{m}.lean', f'import Proof.Left.Ran.{t}.Keys\n' + space(''.join(run(f'{f}{n}', s, f'fastpq_ml{s}{n}_{f}', job(f)) for f in fs)))
        modules.append(m)
    has = f'(by simp [Top.{t}Asm])'
    pools = open(f'{here}/Top/Pools/{t}.lean').read().count('∈ asm)')
    write(f'Tidy/{t}.lean', ''.join(f'import Proof.Left.Ran.{t}.{m}\n' for m in modules) + f'''import Proof.Kem.Proved.{t}
import Proof.Dsa.Proved.{t}
import Proof.Sha3.Proved.{t}
namespace PQ.Left.{t}
theorem tidy : Build.Tidy ⟨{'true' if t in ('neon', 'sha3', 'v2', 'apple') else 'false'}, Top.{t}Asm, Text.{t}⟩ "{t}" := by
  refine ⟨kem_cleared (Kem.{t}_backed {' '.join([has] * (4 if t == 'zen' else 3))}) (kem_tables _ (by simp)) (kem_shapes _ (by simp)) Top.{t}_stands Kem.{t}Ran.all ?_,
    dsa_cleared Dsa.{t}_backed (dsa_tables _ (by simp)) (dsa_shapes _ (by simp)) Top.{t}_stands Dsa.{t}Ran.all ?_,
    sha3_cleared (Sha3.formed _ _ Sha3.{t}.checked (fun _ => Sha3.{t}.plan.quiet) rfl (by decide) (by simp [Top.{t}Pool, Sha3.{t}.pair])
      (by simp [Top.{t}Pool, Sha3.{t}.pair]) (Top.{t}Pool_acts {' '.join([has] * pools)})) Top.{t}_stands (by decide +kernel)
      ⟨absorb, squeeze⟩⟩
  · simp only [Kem.sets, List.range, List.range.loop, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨{', '.join('⟨' + ', '.join(f'{f}{n}' for f in KEM) + '⟩' for n in (512, 768, 1024))}⟩
  · simp only [Dsa.offered, Dsa.sets, Dsa.Fn.all, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨mu, {', '.join(f'{f}{n}' for n in (44, 65, 87) for f in DSA)}⟩
end PQ.Left.{t}
''')
