#!/usr/bin/env python3
"""Writes Gen/Asm/Objects.lean, the list of the assembly files with their machine code (Gen/Image, from images.sh), and the modules of Proof/Bytes that check the code."""
import glob, os, re
os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))


def write(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    if not os.path.exists(path) or open(path).read() != text: open(path, 'w').write(text)


files = re.findall(r'\w+', ' '.join(re.findall(r':= \[(.*)\]', open('Gen/Asm/Files.lean').read())))
module = {n: os.path.basename(f)[:-5] for f in glob.glob('Gen/Code/*.lean') for n in re.findall(r'_program (\w+)', open(f).read())}
write('Gen/Asm/Objects.lean', 'import Gen.Asm.Files\n' + ''.join(f'import Gen.Image.{f}\n' for f in files) + 'namespace PQ.Top\nopen PQ.Code\n'
      'def objects : List (Isa.Core.Program × Isa.Link.Object) := [\n' + ',\n'.join(f'  ({f}, Image.{f}.object {f})' for f in files) + ']\nend PQ.Top\n')
wrap = lambda f, text: f'namespace PQ.Bytes.{f}\nopen Isa.Link PQ.Code PQ.Image.{f}\nset_option maxRecDepth 100000\n{text}end PQ.Bytes.{f}\n'
for f in files:
    n = len(re.findall(r'^def piece', open(f'Gen/Image/{f}.lean').read(), re.M))
    goal = lambda j: f'passes {f} (object {f}) 512 {n} worst.1 linked {j} = true'
    write(f'Proof/Bytes/{f}/Worst.lean', f'import Proof.Bytes.Sound\nimport Gen.Code.{module[f]}\nimport Gen.Image.{f}\n' +
          wrap(f, f'noncomputable opaque worst : Worst (Passes {f} (object {f}) observer 512 {n})\n'))
    for j in range(n): write(f'Proof/Bytes/{f}/P{j}.lean', f'import Proof.Bytes.{f}.Worst\n' + wrap(f, f'theorem piece{j} : {goal(j)} := by decide +kernel\n'))
    write(f'Proof/Bytes/{f}.lean', ''.join(f'import Proof.Bytes.{f}.P{j}\n' for j in range(n)) + wrap(f,
          f'theorem checked (h : Watched {f}) : Checked ({f}, object {f}) := .of h rfl (by decide +kernel) (by decide +kernel) worst fun\n' +
          ''.join(f'  | {j}, _ => piece{j}\n' for j in range(n)) + f'  | _ + {n}, k => absurd k (by omega)\n'))
write('Proof/Bytes/Files.lean', 'import Gen.Asm.Objects\nimport Proof.Top.Watched\n' + ''.join(f'import Proof.Bytes.{f}\n' for f in files) + 'namespace PQ.Bytes\n'
      'theorem checked : ∀ x ∈ Top.objects, Checked x := by\n  have h := Top.watched\n'
      '  simp only [Top.x86Files, Top.a64Files, Top.objects, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at h ⊢\n'
      f'  obtain ⟨{", ".join("h" + f for f in files)}⟩ := h\n  exact ⟨{", ".join(f"{f}.checked h{f}" for f in files)}⟩\nend PQ.Bytes\n')
x86 = re.findall(r'\w+', re.findall(r':= \[(.*)\]', open('Gen/Asm/Files.lean').read())[0])
for f in x86:
    n = len(re.findall(r'^def piece', open(f'Gen/Image/{f}.lean').read(), re.M))
    write(f'Proof/Bytes/{f}/Moves.lean', f'import Proof.Bytes.Moves\nimport Proof.Bytes.{f}\n' + wrap(f,
          f'theorem moves : Moves ({f}, object {f}) := moves_of (by decide +kernel) (by decide +kernel) worst fun\n' +
          ''.join(f'  | {j}, _ => piece{j}\n' for j in range(n)) + f'  | _ + {n}, k => absurd k (by omega)\n'))
write('Proof/Bytes/Moved.lean', 'import Gen.Asm.Objects\n' + ''.join(f'import Proof.Bytes.{f}.Moves\n' for f in x86) + 'namespace PQ.Bytes\n'
      'theorem moves : ∀ x ∈ Top.objects, Moves x := by\n'
      '  simp only [Top.objects, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]\n'
      f'  exact ⟨{", ".join(f"{f}.moves" if f in x86 else "nofun" for f in files)}⟩\nend PQ.Bytes\n')
