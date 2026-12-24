#!/usr/bin/env python3
"""Writes Proof/Dsa/Backed/*.lean, Proof/Dsa/Ran/T/*.lean with Proof/Dsa/Ran/T.lean, and Proof/Dsa/Proved/T.lean."""
import os
here = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../Proof/Dsa')
SETS = {44: (4, 4), 65: (6, 5), 87: (8, 7)}
SHAPE = {'avx2': 'x86 8', 'avx512y': 'x86 8', 'avx512': 'x86 16', 'neon': 'neon', 'wide': 'neon'}


def write(path, text):
    os.makedirs(os.path.dirname(f'{here}/{path}'), exist_ok=True)
    open(f'{here}/{path}', 'w').write(text)


def groups(t):
    """Name of the list, file, and for each entry: symbol, constructor, module, proof."""
    def ring(m, own, sym=None):
        given = '' if sym is None or m.endswith('_0') else ''.join(f' {t}.{sym}_0.c{i}.met' for i in range(1 + m.startswith('z_')))
        return sym or m, own, f'Dsa.{t}.{m}', f'({t}.{m}.means{given}).acts'
    code = lambda m, own, what, how: (m, own, f'Sample.Code.Dsa{t.capitalize()}{what}', f'Sample.dsa_{m}_{t}.samples.{how}')
    arm = t == 'neon'
    yield 'samplers', 'dsa_sample_neon' if arm else f'dsa_{t}', [code('sample', f'.sample {b}', 'Sample', 'dsa_acts (by decide)') for b in range(1, 6)]
    yield 'etas', 'dsa_sample_neon' if arm else f'dsa_{t}', \
        [code(f'eta{e}', f'.eta {e}', f'Eta{e}', f'eta{e}_acts') for e in (2, 4)] + [ring(f'pack_eta{e}', f'.packEta {e}') for e in (2, 4)]
    yield 'challenges', 'dsa_sample_neon' if arm else f'dsa_{t}', [
        ('challenge', f'.challenge {n} {tau}', f'Sample.Ball.{t.capitalize()}', f'Sample.Ball.challenge_{t}.acts _ rfl (by decide) (by decide)')
        for n in (136, 272) for tau in (39, 49, 60)]
    yield 'rings', f'dsa_{t}', [ring('ntt_small', '.nttSmall'), ring('prepare_t1', '.prepareT1'), ring('mask_ntt17', '.maskNtt 17'), ring('mask_ntt19', '.maskNtt 19')] + [
        r for n, (k, l) in SETS.items() for r in [ring(f'z_ntt{n}', f'.zNtt {n}'), ring(f'key_row{n}', f'.keyRow {n}'), ring(f'commit_row{n}', f'.commitRow {n}')] +
        [ring(f'verify_row{n}_{i}', f'.verifyRow {n} {1600 * i}', f'verify_row{n}') for i in range(k)]]
    yield 'termed', 'dsa_windows' if arm else f'dsa_{t}', [ring('prepare_t0', '.prepareT0'), ring('windows2', '.windows 2'), ring('windows4', '.windows 4')] + [
        r for n, (k, l) in SETS.items() for r in [ring(f'hint{n}_{i}', f'.hint {n} {1600 * i}', f'hint{n}') for i in range(k)] +
        [ring(f'r0_{n}_{i}', f'.r0 {n} {832 * (l + i)}', f'r0_{n}') for i in range(k)] + [ring(f'z_{n}_{j}', f'.z {n} {832 * j}', f'z_{n}') for j in range(l)]]
    yield 'woven', f'dsa_{t}', [ring(f'mask_ntt{g}_with', f'.maskWith {g}') for g in (17, 19)] + [ring(f'commit_row{n}_with', f'.commitWith {n}') for n in SETS]


FUNCTIONS = ['keygen', 'sign', 'sign_mu', 'verify', 'verify_mu', 'prepare_sk', 'keygen_prepared', 'sign_prepared', 'sign_prepared_mu',
             'prepare_pk', 'verify_prepared', 'verify_prepared_mu']
camel = lambda f: f.split('_')[0] + ''.join(w.capitalize() for w in f.split('_')[1:])
for t, build, parts, keccak, edge in [
        ('avx2', 'avx2', 'avx2 avx2 avx2 avx2 avx2', ['avx2'], 'avx2'), ('avx512y', 'avx512y', 'avx512y avx2 avx512y avx512y avx512y', ['avx512y'], 'avx2'),
        ('avx512', 'avx512', 'avx512 avx512 avx512y avx512 avx512', ['avx512'], 'avx512'),
        ('zen', 'zen', 'avx512 avx512 avx512y avx512 avx512', ['avx512', 'zen'], 'avx512'), ('neon', 'neonB', 'neon neon neon neon neon neon', ['neon'], 'neon')] + \
        [(t, t, 'neon neon neon wide neon', [t], 'neon') for t in ('sha3', 'v2', 'apple')]:
    parts, names = parts.split(), []
    shape = SHAPE[parts[3]]
    for n, part in enumerate(parts):
        name, file, rows = list(groups(part))[n]
        # samplers do not depend on the shape, but their lists are stated for it
        full = f'{name}_{part}_{shape.split()[-1]}'
        names.append(full)
        each = lambda l: f'{full}.eq ▸ ' + ''.join(f'List.forall_mem_cons.2 ⟨{x},\n  ' for x in l) + 'List.forall_mem_nil _' + '⟩' * len(l)
        on = f'({shape}).target {160 if shape == "neon" else 64}'
        write(f'Backed/{full}/Real.lean', f'import Proof.Dsa.Backs\nimport Gen.Code.{file}\n'
              f'namespace PQ.Dsa\ntheorem {full}.eq : {name} "{part}" = [' + ', '.join(f'("fastpq_dsa_{r[0]}_{part}", {r[1]})' for r in rows) + '] := by decide +kernel\n'
              + ''.join(f'theorem {full}.real{i} : (Own.meaning {on} ({r[1]})).sig.real Code.{file} = true := by decide +kernel\n' for i, r in enumerate(rows)) +
              f'theorem {full}.real : ∀ e ∈ {name} "{part}", (e.2.meaning {on}).sig.real Code.{file} = true :=\n  ' +
              each([f'{full}.real{i}' for i in range(len(rows))]) + '\nend PQ.Dsa\n')
        write(f'Backed/{full}.lean', f'import Proof.Dsa.Backed.{full}.Real\nimport Proof.Sample.Acts\n' + ''.join(f'import Proof.{m}\n' for m in dict.fromkeys(r[2] for r in rows)) +
              f'namespace PQ.Dsa\ntheorem {full} {{asm}} : Code.{file} ∈ asm → Listed asm {on} ({name} "{part}") :=\n'
              f'  .of ({each([r[3] for r in rows])}) (List.all_eq_true.2 {full}.real)\nend PQ.Dsa\n')
    has = f'(by simp [Top.{t}Asm])'
    own = f'{names[0]} {has}'
    for x in names[1:]:
        own = f'({own}).append ({x} {has})'
    if len(names) == 5:
        own = f'({own}).append nofun'
    write(f'Backed/{t}/Sane.lean', f'import Proof.Dsa.Backs\ntheorem PQ.Dsa.{t}_sane : PQ.Dsa.{build}.sane = true := by decide +kernel\n')
    write(f'Backed/{t}.lean', ''.join(f'import Proof.Dsa.Backed.{x}\n' for x in names + [f'{t}.Sane']) +
          f'''import Proof.Top.Pools.{t}
import Proof.Top.Stands.{t}
import Proof.Top.Wipes
namespace PQ.Dsa
theorem {t}_backed : {build}.Backed Top.{t}Asm where
  own := {own}
  pool := Top.{t}Pool_acts {' '.join([has] * len(keccak))}
  wipe _ a b c := ⟨_, {has}, Top.wipe_{edge}_has a b c⟩
  verify := readied_total ({parts[3]}.verify_c44.means.acts.total (by decide +kernel))
  sane := {t}_sane
end PQ.Dsa
''')
    one = f'fastpq_keccak_one136_{t}'
    head = f'import Proof.Dsa.Ran.{t}.Apart\nnamespace PQ.Dsa.{t}Ran\n'
    write(f'Ran/{t}/Apart.lean', f'import Proof.Dsa.Final\nimport Proof.Dsa.Apart\nimport Proof.Text.{t}\nnamespace PQ.Dsa.{t}Ran\nopen NistP.Edge\n'
          f'def msg := C.msgFor "{one}"\nquiet_plan plan for msg, [("message_state", [])], ["{one}"], []\n'
          f'theorem apart : {build}.Apart (Top.linked Text.{t}) :=\n  Build.apart (f := "{one}") (by decide +kernel) \n    (by unfold {build} Top.{t}Pool; repeat first | exact .head _ | apply List.Mem.tail) plan.quiet\n'
          f'dsa_top mu44 Text.{t} {build} 44 none "fastpq_mldsa_mu_{t}"\nend PQ.Dsa.{t}Ran\n')
    modules = []
    for n in SETS:
        for group in [[f] for f in FUNCTIONS if f.startswith('sign')] + [[f for f in FUNCTIONS if f[:3] in g] for g in ('key', 'pre', 'ver')]:
            m = f'{camel(group[0]).capitalize()}{n}'
            modules.append(m)
            line = lambda c, f: f'dsa_{c} {f}{n} Text.{t} {build} {n} (some .{camel(f)}) "fastpq_mldsa{n}_{f}_{t}"\n'
            end = f'end PQ.Dsa.{t}Ran\n'
            if not m.startswith('Sign'):
                write(f'Ran/{t}/{m}.lean', head + ''.join(line('top', f) for f in group) + end)
                continue
            f, k = group[0], {44: 2, 65: 3, 87: 5}[n] if t in ('avx2', 'avx512y', 'avx512', 'zen') else 1
            part = lambda j: f'kernel_part {j} {k} {f}{n}.tree_eq {f}{n}.judged\n'
            if k == 1:
                write(f'Ran/{t}/{m}.lean', 'import Proof.Dsa.Long\n' + head + line('find', f) + part(0) + line('end', f) + end)
                continue
            space = f'namespace PQ.Dsa.{t}Ran\n'
            write(f'Ran/{t}/{m}/Found.lean', 'import Proof.Dsa.Long\n' + head + line('find', f) + end)
            for j in range(k):
                write(f'Ran/{t}/{m}/Part{j}.lean', f'import Proof.Dsa.Ran.{t}.{m}.Found\n' + space + part(j) + end)
            write(f'Ran/{t}/{m}.lean', ''.join(f'import Proof.Dsa.Ran.{t}.{m}.Part{j}\n' for j in range(k)) + space + line('end', f) + end)
    cases = ', '.join('⟨' + ', '.join(f'{f}{n}.ran' for f in FUNCTIONS) + '⟩' for n in SETS)
    write(f'Ran/{t}.lean', ''.join(f'import Proof.Dsa.Ran.{t}.{m}\n' for m in modules) + f'''namespace PQ.Dsa.{t}Ran
theorem all : Blind (Top.linked Text.{t}) (@Build.Routines · {build}) fun _ : Perm => api (keys {build}.T) "{t}" := Build.all mu44.ran (by
  simp only [sets, Fn.all, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨{cases}⟩)
end PQ.Dsa.{t}Ran
''')
    write(f'Proved/{t}.lean', f'''import Proof.Dsa.Backed.{t}
import Proof.Dsa.Ran.{t}
namespace PQ
theorem dsa_{t} : ∃ K : Dsa.Keys, K.Sized ∧ Build.Proved ⟨{'true' if shape == 'neon' else 'false'}, Top.{t}Asm, Text.{t}⟩ fun _ : Perm => Dsa.api K "{t}" :=
  ⟨_, Dsa.keys_sized _, Dsa.{t}_backed.proved Top.{t}_stands Dsa.{t}Ran.all⟩
end PQ
''')
