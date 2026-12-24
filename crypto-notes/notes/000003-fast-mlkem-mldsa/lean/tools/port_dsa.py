#!/usr/bin/env python3
"""Writes Proof/Port/Run/Dsa: modules for the straight-line routines of c/dsa_portable.c, for the top-level functions and for the claim."""
import os
top = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
here = f'{top}/Proof/Port/Run/Dsa'
os.makedirs(here, exist_ok=True)
R = [('ntt_small', 'nttSmall T 64', ['nttSmallClaim S'], 'nttSmall_done', 1), ('prepare_t1', 'prepareT1 T 64', ['prepareT1Claim S'], 'prepareT1_done', 0),
     ('prepare_t0', 'prepareT0 T 64', ['prepareT0Claim S'], 'prepareT0_done', 0),
     ('transform_c', 'readyHat', ['bytesClaim id S.cScale S.cBound 0 1 []'], 'transform_done', 0)]
for log in 17, 19: R += [(f'mask_ntt{log}', f'maskNtt T 64 (2 ^ {log})', [f'maskNttClaim S {log}'], f'maskNtt_done (log := {log})', 0)]
for e in 2, 4: R += [(f'pack_eta{e}', f'packEta T 64 {e}', [f'packEtaClaim {e}'], 'packEta_done', 1),
                     (f'windows{e}', f'windows T 64 {e}', [f'windowsClaim {e}', f"windowsClaim' S {e}"], 'windows_done', 0)]
for n in 44, 65, 87:
    P = f'mldsa{n}'
    R += [(f'z_ntt{n}', f'zNtt T 64 {P}', [f'zNttClaim S {P}'], 'zNtt_done', 0), (f'key_row{n}', f'keyRow T 64 {P}', [f'keyRowClaim S {P}'], 'keyRow_done', 1),
          (f'commit_row{n}', f'commitRow T 64 {P}', [f'commitRowClaim S {P}'], 'commitRow_done', 1),
          (f'verify_row{n}_terms', f'verifyRow T 64 {P} 0', [f'verifyRowClaim S {P}'], 'verifyRow_done', 1),
          (f'hint{n}_terms', f'hint T 64 {P} 0', [f'hintClaim S {P}'], 'hint_done', 1), (f'r0_{n}_terms', f'r0 T 64 {P} 0', [f'r0Claim S {P}'], 'r0_done', 1),
          (f'z_{n}_terms', f'z T 64 {P} 0', [f'zClaim S {P}', f"zClaim' S {P}"], 'z_done', 1)]
name = lambda f: 'verify_c' if f == 'transform_c' else f'fastpq_dsa_{f}_portable'
head, foot = 'namespace PQ.Dsa.Portable\nopen Spec.Dsa Lanes Isa\n', 'end PQ.Dsa.Portable\n'
for f, m, cs, lemma, total in R:
    g = f'(gathered ({m}).sig)'
    open(f'{here}/{f}.lean', 'w').write(f'import Proof.Port.DsaJobs\n{head}c_function {f} dsaText "{name(f)}" {g}\n{foot}')
    proof = f'{lemma} (by decide +kernel) ' + ' '.join(f'{f}.c{i}.met' for i in range(len(cs)))
    if total: proof = f'Meaning.total_of (pre_of_plain (by kernel_rfl) _) ({proof})'
    mu = f'({m})' + '.total' * total
    open(f'{here}/{f}Lanes.lean', 'w').write(f'import Proof.Port.Run.Dsa.{f}\nimport Proof.Port.DsaTransform\n' + ('import Proof.Port.Flag\n' if f.startswith('hint') else '') + head + ''.join(f'lanes{"_flag" if f.startswith("hint") else ""} {f}.c{i} {f}.fn ({c})\n' for i, c in enumerate(cs)) +
        f'theorem {f}.does : Does "{name(f)}" {{ {mu} with sig := {g} }} :=\n'
        f'  Portable.does ({proof}) {f}.found {f}.own {f}.flat (by kernel_rfl) {f}.wf (by decide +kernel)\n{foot}')
camel = lambda f: f.split('_')[0] + ''.join(w.capitalize() for w in f.split('_')[1:])
groups = [['sign'], ['sign_mu'], ['sign_prepared'], ['sign_prepared_mu'], ['keygen', 'keygen_prepared'], ['prepare_sk', 'prepare_pk'],
          ['verify', 'verify_mu', 'verify_prepared', 'verify_prepared_mu']]
order = 'keygen sign sign_mu verify verify_mu prepare_sk keygen_prepared sign_prepared sign_prepared_mu prepare_pk verify_prepared verify_prepared_mu'.split()
mods = []
for n in 44, 65, 87:
    for g in groups:
        mods.append(f'Top_{g[0]}{n}')
        open(f'{here}/{mods[-1]}.lean', 'w').write('import Proof.Port.DsaBuild\nnamespace PQ.Dsa.Portable\n' + ''.join(
            f'port_dsa_top {f}{n} {n} (some .{camel(f)}) "fastpq_mldsa{n}_{f}_portable"\n' for f in g) + foot)
open(f'{here}/Top.lean', 'w').write(''.join(f'import Proof.Port.Run.Dsa.{m}\n' for m in mods) + 'namespace PQ.Dsa.Portable\n'
    'theorem top : All := all mu44.ran (by\n'
    '  simp only [sets, Fn.all, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]\n'
    '  exact ⟨' + ', '.join('⟨' + ', '.join(f'{f}{n}.ran' for f in order) + '⟩' for n in (44, 65, 87)) + '⟩)\n' + foot)
yes = '(by decide +kernel)'
rows = [('sample', f'.sample {b}', f'.hand {yes} (Port.Hand.dsa_sample (.refl _) (by decide))') for b in range(1, 6)]
rows += [(f'eta{e}', f'.eta {e}', f'.hand {yes} (Port.Hand.dsa_eta (.refl _) (by decide))') for e in (2, 4)]
flat = lambda f, o: (f, o, f'{f}.does.made')
rows += [flat(f'pack_eta{e}', f'.packEta {e}') for e in (2, 4)]
rows += [('challenge', f'.challenge {n} {t}', f'.hand {yes} (Port.Steady.tighten (Port.Hand.dsa_challenge (.refl _) (by decide) (by decide)).2 (fun _ => id) rfl rfl)') for n in (136, 272) for t in (39, 49, 60)]
rows += [flat('ntt_small', '.nttSmall'), flat('prepare_t1', '.prepareT1'), flat('mask_ntt17', '.maskNtt 17'), flat('mask_ntt19', '.maskNtt 19')]
SETS = {44: (4, 4), 65: (6, 5), 87: (8, 7)}
far = lambda f, lemma, o: (f, o, f'({lemma} (by decide) {f}_terms.does).made')
for n, (k, l) in SETS.items():
    rows += [flat(f'z_ntt{n}', f'.zNtt {n}'), flat(f'key_row{n}', f'.keyRow {n}'), flat(f'commit_row{n}', f'.commitRow {n}')]
    rows += [far(f'verify_row{n}', f'verify_row_{n}', f'.verifyRow {n} {1600 * i}') for i in range(k)]
rows += [flat('prepare_t0', '.prepareT0'), flat('windows2', '.windows 2'), flat('windows4', '.windows 4')]
for n, (k, l) in SETS.items():
    rows += [far(f'hint{n}', f'hint_{n}', f'.hint {n} {1600 * i}') for i in range(k)] + [far(f'r0_{n}', f'r0_{n}', f'.r0 {n} {832 * (l + i)}') for i in range(k)]
    rows += [far(f'z_{n}', f'z_{n}', f'.z {n} {832 * j}') for j in range(l)]
open(f'{here}/Proved.lean', 'w').write('import Proof.Port.DsaBacks\nimport Proof.Port.Run.Keccak\nimport Proof.Port.Run.Dsa.Top\n' +
    ''.join(f'import Proof.Port.Run.Dsa.{r[0]}Lanes\n' for r in R) + 'namespace PQ.Dsa.Portable\n'
    'theorem own_eq : build.own = [' + ', '.join(f'("fastpq_dsa_{r[0]}_portable", {r[1]})' for r in rows) + '] := by decide +kernel\n'
    'theorem own : ∀ e ∈ build.own, Port.Made e.1 (e.2.meaning build.T build.stack) := own_eq ▸\n' +
    ''.join(f'  List.forall_mem_cons.2 ⟨{r[2]},\n' for r in rows) + '  List.forall_mem_nil _' + '⟩' * len(rows) + '\n' + foot +
    'theorem PQ.dsa_portable : ∃ K : PQ.Dsa.Keys, K.Sized ∧ PQ.Port.Proved PQ.Port.library fun _ : PQ.Perm => PQ.Dsa.api K "portable" :=\n'
    f'  open PQ.Dsa.Portable in ⟨_, PQ.Dsa.keys_sized _, proved ⟨own, transform_c.does.transform⟩ (PQ.Port.hashing PQ.Port.one136 PQ.Port.one168) top⟩\n')
