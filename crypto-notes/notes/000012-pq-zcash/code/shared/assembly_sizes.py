#!/usr/bin/env python3
"""Runs each generator of assembly listed below and prints its length, the length of its output and a digest of the output.

Saved assembly must come out byte for byte as saved. Assembly that is written only during a build is fixed by the
digest.
Lengths are in lines that are not blank. The comments of a generator do not count; in a C file, lines of the assembly
strings count.
"""

import ast, hashlib, io, os, shlex, shutil, subprocess, sys, tempfile, tokenize

CODE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
KIT = [(f'{n}_asm.py', f'{n}{s}.s') for n, s in (('blake3', ''), ('mac', '_asm'), ('ntt', '_asm'), ('sha256', ''))]
KIT += [('sha512_asm.py', 'sha512.s'), ('sparse_asm.py', 'sparse_asm.s'), ('blake3_fpu.py', 'blake3_fpu.s')]
LIST = '''import kernels, tables
for i in sorted(tables.MORE):
    for h in ('blake3', 'shake'): kernels.write(tables.build(i, h), f'build/set{i}_{h}.s')'''
SIGNER = '(cd ..; cargo build -q --release --target-dir build); cp ../build/release/poseidon-signer build/signer5'
POSEIDON = '''import poseidon_asm as p
open('build/p2.s', 'w').write('\\n'.join(p.gen(16) + p.gen(24)))'''
# folder, generator, command (by default the generator alone), files written
M4 = [('shared/cortex-emulator', 'keccak_asm.py', '', 'keccak_asm.h')]
M4 += [('shared/device-kit', g, '', o) for g, o in KIT]
M4 += [
    ('shared/aes-signer/device', 'kernels.py', 'G 24; G 32', 'kernels24.s kernels32.s'),
    (
        'shared/hash-tree-device',
        'kernels.py',
        'G; P "import kernels; kernels.write(\'build\', True)"',
        'kernels128.s kernels192.s build/kernels128.s build/kernels192.s',
    ),
    ('shared/shifted-key-device', 'kernels.py', '', 'kernels.s'),
    ('keys/hash-key-blinding/device', 'kernels.py', 'G shake > build/a.s; G blake > build/b.s', 'build/a.s build/b.s'),
    (
        'keys/list-rejection-signature/signer',
        'kernels.py',
        f'P "{LIST}"; cat build/set*.s > build/all.s',
        'build/all.s',
    ),
    ('keys/rerandomisable-lattice-signatures/device', 'kernels.py', '', 'kernels.s second.s'),
    ('keys/shift-after-sign-signature/device', 'kernels.py', '', 'kernels.s'),
    (
        'short-proofs/inversion-gates/streaming',
        'gen_asm.py',
        'G core > build/a.s; G fpu > build/b.s',
        'build/a.s build/b.s',
    ),
    ('signing/aes-line-signatures/device', 'kernels.py', '', 'kernels.s'),
    ('signing/aes-signature-residue-tail/device', 'kernels.py', '', 'kernels_k16.s kernels_k8.s'),
    ('signing/aes-signature-residue-tail/guarded', 'kernels.py', '', 'build/kernels.s'),
    ('signing/ladder-hypertree-signatures/device', 'kernels.py', '', 'kernels.s'),
    ('signing/one-call-device-signatures/device', 'kernels.py', '', 'build/kernels.s'),
    ('signing/seed-device-proofs/device', 'kernels.py', '', 'build/kernels.s'),
    ('systems/end-to-end-theorem/key-proof', 'kernels.py', '', 'kernels.s'),
    ('systems/logged-design/chain/device', 'kernels.py', 'G build/kernels.s', 'build/kernels.s'),
    (
        'systems/logged-design/chain/device',
        'keccak_lanes.py',
        'G ../../../../shared/cortex-emulator/keccak_asm.h build/keccak_lanes.h',
        'build/keccak_lanes.h',
    ),
    (
        'systems/recursive-design-exchanged-parts/poseidon-signer/device',
        'poseidon_asm.py',
        f'{SIGNER}; P "{POSEIDON}"',
        'build/p2.s',
    ),
]
A64 = [
    ('shared/neon', 'make_blake3.py', '', 'blake3.s'),
    ('shared/neon', 'make_additive_fft.py', '', 'additive_fft.s'),
    ('shared/neon', 'gen_keccak4.py', '', 'keccak4.h'),
    ('delivery/trial-decapsulation', 'gen_interleave.py', 'mkdir -p bin; G', 'bin/interleave.h'),
]
X64 = [
    ('recursion/low-degree-oracle-pcd/gate', 'emit_kernels.py emit_field_kernels.py', '', 'kernels.S'),
    ('shared/terminal-common', 'make_blake2b_wide.py', '', 'blake2b_wide.h'),
    ('shared/terminal-layers', 'make_keccak_wide.py', '', 'keccak_wide.h'),
]
IN_PLACE = ('blake2b_wide.h', 'keccak_wide.h')  # the generator replaces the assembly and keeps the declarations
BY_HAND = [
    'shared/cortex-emulator/test.s',
    'shared/device-kit/test_it.s',
    'shared/wide-field/field_asm.h',
    'signing/aes-signature-residue-tail/guarded/supervisor.s',
    'signing/aes-signature-residue-tail/guarded/wipe.s',
    'signing/logged-device-reply/device/prover.c',
    'zero-knowledge/proof-warden/m4_clmul.s',
]


def lines(path):
    text = open(path).read()
    if path.endswith(('.h', '.c')):
        text = text.replace('\\n', '\n').replace('"', '')
    return sum(bool(l.strip()) for l in text.split('\n'))


def code_lines(path):
    """Lines of a Python file that hold code, not merely a comment or a docstring."""
    text = open(path).read()
    blank = (tokenize.COMMENT, tokenize.NL, tokenize.NEWLINE, tokenize.INDENT, tokenize.DEDENT, tokenize.ENDMARKER)
    tokens = [t for t in tokenize.generate_tokens(io.StringIO(text).readline) if t.type not in blank]
    used = {n for t in tokens for n in range(t.start[0], t.end[0] + 1)}
    for node in ast.walk(ast.parse(text)):
        if isinstance(node, ast.Expr) and isinstance(node.value, ast.Constant):
            used -= set(range(node.lineno, node.end_lineno + 1))
    return len(used)


def main():
    work = tempfile.mkdtemp()
    copy = work + '/code'
    shutil.copytree(CODE, copy, ignore=shutil.ignore_patterns('outside', 'target', '__pycache__'))
    changed = []
    for title, table in (('Cortex-M4', M4), ('AArch64', A64), ('x86-64', X64)):
        print(f'{title}: generator, its lines of code, lines written, digest')
        total = [0, 0]
        for folder, generator, command, outputs in table:
            here = f'{copy}/{folder}'
            for o in outputs.split():
                if o not in IN_PLACE and os.path.exists(f'{here}/{o}'):
                    os.remove(f'{here}/{o}')
            python = shlex.quote(sys.executable)
            helpers = f'set -e; G() {{ {python} {generator.split()[0]} "$@"; }}; P() {{ {python} -c "$1"; }}'
            subprocess.check_call(
                ['bash', '-c', f'{helpers}; mkdir -p build; {command or "G"}'], cwd=here, stdout=subprocess.DEVNULL
            )
            digest = hashlib.sha256()
            for o in outputs.split():
                new, saved = open(f'{here}/{o}', 'rb').read(), f'{CODE}/{folder}/{o}'
                digest.update(new)
                if '/' not in o and o != 'kernels.S' and new != open(saved, 'rb').read():
                    changed.append(saved)
            a = sum(code_lines(f'{here}/{g}') for g in generator.split())
            b = sum(lines(f'{here}/{o}') for o in outputs.split())
            total = [total[0] + a, total[1] + b]
            print(f'  {folder}/{generator.split()[0]}  {a}  {b}  {digest.hexdigest()[:16]}')
        print(f'  in all  {total[0]}  {total[1]}')
    print('written by hand: file, lines of assembly')
    for f in BY_HAND:
        text = open(f'{CODE}/{f}').read()
        print(f'  {f}  ' + str(text.count('\n' if f.endswith('.s') else '\\n')))
    listed = {f'{folder}/{o}' for folder, _, _, outputs in M4 + A64 + X64 for o in outputs.split()} | set(BY_HAND)
    listed.add('short-proofs/inversion-gates/streaming/kernels.s')  # where that folder's build puts it
    found = {
        os.path.relpath(f'{d}/{f}', copy)
        for d, _, files in os.walk(copy)
        for f in files
        if f.endswith(('.s', '.S')) and not {'build', 'bin'} & set(os.path.relpath(d, copy).split('/'))
    }
    shutil.rmtree(work)
    if changed or found - listed:
        sys.exit(
            'differs from what its generator writes, or is not listed: ' + ' '.join(changed + sorted(found - listed))
        )


if __name__ == '__main__':
    main()
