#!/usr/bin/env python3
"""Tests that the generated assembly for AArch64 and x86-64 works where branch targets are enforced.

Every routine has to begin with a landing pad, and to hold no indirect branch and no return that lacks its call. The
AArch64 routines also run with enforcement on (landing_pads.c), under QEMU or on a processor with BTI. Linux does not
enforce indirect branch tracking for programs on x86-64, so that code is only read. Needs Clang, LLD, llvm-objdump and the AArch64 C library.
"""

import ast, os, platform, re, shutil, subprocess, sys, tempfile
from assembly_sizes import A64, X64

CODE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
run = lambda *a, **k: subprocess.run(a, check=True, stdout=subprocess.PIPE, text=True, **k).stdout


def generate(work, folder, generator):
    """Runs a generator in a copy of its folder, and returns the copy and what the generator prints."""
    copy = shutil.copytree(f'{CODE}/{folder}', f'{work}/{os.path.basename(folder)}')
    os.makedirs(copy + '/bin', exist_ok=True)
    return copy, run(sys.executable, generator, cwd=copy)


def statement(path):
    """The text of the asm statement that ends a header."""
    text = re.split(r'^(?:__)?asm(?:__)?\(', open(path).read(), flags=re.M)[1].rstrip().removesuffix(';')
    return text[3:-3] if text.startswith('R"(') else ast.literal_eval('(' + text)


def read(work, target, name, text, pad, inner=()):
    """Assembles text, and counts its routines, those without a pad, and the branches that enforcement may refuse."""
    open(f'{work}/{name}.s', 'w').write(text + '\n')
    arm = target == 'aarch64'
    run('clang', f'--target={target}-linux-gnu', *['-march=armv8-a+crypto'] * arm, '-c', f'{name}.s', cwd=work)
    code = run('llvm-objdump', '-d', '--no-show-raw-insn', *['--mattr=+bti'] * arm, f'{name}.o', cwd=work)
    first = re.findall(r'^[0-9a-f]+ <([^.$>][^>]*)>:\n *[0-9a-f]+:\s+(.*)', code, flags=re.M)
    first = [(f, i) for f, i in first if f not in inner]
    bare = [f for f, i in first if i.split() != pad.split()]
    indirect = re.findall(r'\t(?:br|blr)\w*\t|\tret\w*\t|\t(?:call|jmp)\w*\t\*|, %rsp$', code, flags=re.M)
    indirect += [0] * abs(code.count('\tpush') - code.count('\tpop'))  # a shadow stack refuses push and ret
    print(
        f'  {name}: {len(first)} routines, {len(bare)} without a pad, {len(indirect)} indirect branches or unpaired returns'
    )
    return bool(bare or indirect or not first)


def main():
    work = tempfile.mkdtemp()
    a64 = {n: open(f'{CODE}/shared/neon/{n}.s').read() for n in ('blake3', 'additive_fft')}
    a64['keccak4'] = statement(CODE + '/shared/neon/keccak4.h')
    a64['interleave'] = statement(
        generate(work, 'delivery/trial-decapsulation', 'gen_interleave.py')[0] + '/bin/interleave.h'
    )
    gate = generate(work, 'recursion/low-degree-oracle-pcd/gate', 'emit_kernels.py')[0]
    x64 = {'kernels': open(gate + '/kernels.S').read()}
    x64['blake2b_wide'] = statement(CODE + '/shared/terminal-common/blake2b_wide.h')
    x64['keccak_wide'] = statement(CODE + '/shared/terminal-layers/keccak_wide.h')
    listed = {os.path.basename(row[3]).split('.')[0] for row in A64 + X64}
    bad = [listed != set(a64) | set(x64)]
    print('AArch64, read')
    bad += [read(work, 'aarch64', n, t, 'bti c', ['b3_constants']) for n, t in a64.items()]
    print('x86-64, read')
    bad += [read(work, 'x86_64', n, t, 'endbr64', ['kx_c']) for n, t in x64.items()]  # kx_c has direct calls only
    bad.append('IBT, SHSTK' not in run('llvm-readelf', '-n', work + '/kernels.o'))
    print('controls, which must be counted')
    bad.append(
        not read(work, 'aarch64', 'no_bti', a64['blake3'].replace('hint #34', 'nop', 1), 'bti c', ['b3_constants'])
    )
    bad.append(not read(work, 'x86_64', 'no_endbr64', x64['kernels'].replace('endbr64', 'nop', 1), 'endbr64'))
    bad.append(not read(work, 'aarch64', 'br', a64['additive_fft'].replace('\nret', '\nbr x30', 1), 'bti c'))
    bad.append(not read(work, 'x86_64', 'jmp', x64['kernels'].replace('\nret', '\njmp *%rax', 1), 'endbr64'))
    bad.append(not read(work, 'x86_64', 'push', x64['kernels'].replace('\nret', '\npush %rax\nret', 1), 'endbr64'))
    bad.append(not read(work, 'aarch64', 'ret', a64['additive_fft'].replace('\nret', '\nret x5', 1), 'bti c'))

    for mark in ('guarded', 'unguarded'):
        open(f'{work}/{mark}.s', 'w').write(f'.text\n.p2align 16\n.global {mark}\n{mark}:\n')
    files = [f'{work}/guarded.s'] + [f'{work}/{n}.o' for n in a64] + [f'{work}/unguarded.s']
    driver, program = CODE + '/shared/landing_pads.c', work + '/calls'
    run('clang', '--target=aarch64-linux-gnu', '-fuse-ld=lld', '-O1', '-static', '-o', program, driver, *files)
    native = platform.machine() == 'aarch64' and ' bti' in open('/proc/cpuinfo').read()
    calls = run(*([] if native else ['qemu-aarch64', '-cpu', 'max']), program)
    print('AArch64, called through pointers with BTI enforced\n' + calls, end='')
    bad.append(set(re.sub(r'(?m)^  \w+ ', '', calls).splitlines()) != {'returns; behind the pad it is refused'})
    bad.append(len(calls.splitlines()) != sum(t.count('hint #34') for t in a64.values()))
    shutil.rmtree(work)
    sys.exit(any(bad))


if __name__ == '__main__':
    main()
