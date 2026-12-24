#!/usr/bin/env python3
"""Writes Gen/Code and Gen/Text, which read the assembly and the C of the targets, Gen/Asm/Files.lean, Gen/Text/Cleared.lean, Proof/Code and Proof/Text, which prepare them for the
kernel, Proof/Read and Proof/Plain. The hash of a file's text lets Lake see a change."""
import collections, glob, hashlib, os, re
os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))


def write(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    if not os.path.exists(path) or open(path).read() != text: open(path, 'w').write(text)


mark = lambda f: f'-- sha256 {hashlib.sha256(open(f, "rb").read()).hexdigest()}\n'
modules = collections.defaultdict(list)
for f in sorted(glob.glob('../code/asm/*/*.S')):
    name = os.path.basename(f)[:-2]
    modules[{'edge': 'Edge' + ('A64' if 'a64' in name else 'X86'), 'kecc': 'Keccak' + name[7:].capitalize()}.get(name[:4], name)].append((name, f))
for m, l in modules.items():
    write(f'Gen/Code/{m}.lean', 'import TCB.Observer\nnamespace PQ.Code\nopen Isa.Core Isa.X86\n' +
          ''.join(mark(f) + f'{"a64" if "aarch64" in f else "x86"}_program {n} "../../{f}" seen_by observer\n' for n, f in l) + 'end PQ.Code\n')
    write(f'Proof/Code/{m}.lean', f'import Gen.Code.{m}\nimport Proof.Routine.Extract\nnamespace PQ.Code\nopen Isa.Core Isa.X86\n' +
          ''.join(f'ready {n}\n' for n, _ in l) + 'end PQ.Code\n')
    write(f'Proof/Plain/{m}.lean', f'import Gen.Code.{m}\nimport Proof.Top.Plain\nnamespace PQ.Code\nset_option maxRecDepth 100000\n' +
          ''.join(f'theorem {n}.plain : ∀ i ∈ {n}.code, Plain i := plain_check {n}\n' for n, _ in l) + 'end PQ.Code\n')
write('Proof/Plain/Files.lean', 'import Gen.Asm.Files\n' + ''.join(f'import Proof.Plain.{m}\n' for m in modules) + 'namespace PQ.Top\nopen PQ.Code\n'
      'theorem plain : ∀ p ∈ x86Files ++ a64Files, ∀ i ∈ p.code, Plain i := by\n'
      '  simp only [x86Files, a64Files, List.cons_append, List.nil_append, List.forall_mem_cons]\n  exact ⟨' +
      ''.join(f'{n}.plain, ' for d in ('x86_64', 'aarch64') for l in modules.values() for n, f in l if d in f) + 'nofun⟩\nend PQ.Top\n')
write('Gen/Asm/Files.lean', ''.join(f'import Gen.Code.{m}\n' for m in modules) + 'namespace PQ.Top\nopen PQ.Code\n' + ''.join(
    f'def {a}Files : List Isa.Core.Program := [{", ".join(n for l in modules.values() for n, f in l if d in f)}]\n'
    for a, d in (('x86', 'x86_64'), ('a64', 'aarch64'))) + 'end PQ.Top\n')
for t in 'avx2 avx512y avx512 zen neon sha3 v2 apple portable'.split():
    write(f'Gen/Text/{t}.lean', 'import NistP.Edge.Include\nnamespace PQ.Text\n' + mark(f'Gen/Text/{t}.c') +
          f'c_program {t} "narrow:domain" "{t}.c"\nend PQ.Text\n')
    if t != 'portable': write(f'Proof/Text/{t}.lean', f'import Gen.Text.{t}\nimport Proof.Top.Command\nnamespace PQ.Text\nc_ready {t}\nend PQ.Text\n')
api = open('../code/c/api.h').read()
sets = {'mlkem': [(n, 0) for n in re.findall(r'MLKEM_FUNCTIONS\(X, (\d+)\)', api)], 'mldsa': re.findall(r'MLDSA_FUNCTIONS\(X, (\d+), (\d+)\)', api)}
rows = [(f.replace('##N##', n), eval(k.replace('/', '//'), {'N': int(n), 'SIGN': int(s)}))
        for k, f in re.findall(r'^  X\(([^,]+), \w+, ([\w#]+),', api, re.M) for n, s in (sets[f[:5]] if '#' in f else [('0', 0)])]
write('Gen/Text/Cleared.lean', 'namespace PQ.Text\n/-- The functions of api.h, with the KiB of stack that are cleared after a call of the portable target. -/\n'
      'def cleared : List (String × Nat) := [\n' + ',\n'.join(f'  ("{f}", {k})' for f, k in rows) + ']\nend PQ.Text\n')
write('Gen/Text/Api.lean', 'import NistP.Edge.Include\nnamespace PQ.Text\n' + ''.join(
    mark(f'Gen/Text/{f}.c') + f'c_program {n} "narrow:domain narrow:cpu{more}" "{f}.c"\n' for n, a, more, f in
    [('apiX86', 'x86', ' narrow:calls', 'api_x86'), ('apiA64', 'aarch64', ' narrow:calls', 'api_a64'), ('init', 'x86', '', 'init')]) + 'end PQ.Text\n')
# the same files as strings, and the proofs that the parser makes these programs of them
read = [(m[:-5].replace('/', '.'), re.findall(r'(?m)^namespace (\S+)', t[:x.start()])[-1] + '.' + x[1], x[2], x[3])
        for m in sorted(glob.glob('Gen/Text/*.lean')) for t in [open(m).read()] for x in re.finditer(r'(?m)^c_program (\S+) "(.*?)" "(.*?)\.c"', t)]
write('Gen/Text/Source.lean', 'import NistP.Read.Text\nnamespace PQ.Source\n' + ''.join(mark(f'Gen/Text/{f}.c') + f'c_text {f} "{f}.c"\n' for *_, f in read) + 'end PQ.Source\n')
for m, p, sw, f in read:
    write(f'Proof/Read/{f}.lean', f'import {m}\nimport Gen.Text.Source\nimport NistP.Read.Stage\nnamespace PQ.Read\nc_read {f} "{sw}" Source.{f} {p}\nend PQ.Read\n')
