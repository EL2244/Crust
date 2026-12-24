#!/usr/bin/env python3
"""Counts the instructions on 512-bit registers that a compiler emits for the C files of the C implementation, by target.

Each file is compiled to x86-64 assembly at -O2 as it is, and once more with the attribute target("no-avx512f") on every function.
The instructions are sorted into those that zero a register, moves, and all others (the arithmetic of vectorized loops), and summed over the files.
usage: python3 wide.py [clang gcc ..] > out/wide.txt, on an x86-64 host
"""
import glob, os, re, subprocess, sys

C = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../code/small/c')
ATTRIBUTE = {'clang': '#pragma clang attribute push(__attribute__((target("no-avx512f"))), apply_to = function)\n%s\n#pragma clang attribute pop\n',
             'gcc': '#pragma GCC target("no-avx512f")\n%s'}
print('compiler, target, form: zeroing, moves, others')
for cc in sys.argv[1:] or ['clang', 'gcc']:
    version = re.search(r'\d+\.\d+\.\d+', subprocess.run([cc, '--version'], capture_output=True, text=True).stdout)[0]
    for target in ('-mavx2', '-mavx512f', '-march=x86-64-v4', '-march=skylake-avx512', '-march=icelake-server', '-march=sapphirerapids', '-march=znver4'):
        for form, text in (('as it is', '%s'), ('with the attribute', ATTRIBUTE[cc.split('-')[0]])):
            wide = []
            for name in sorted(glob.glob(C + '/*.c')):
                asm = subprocess.run([cc, '-O2', '-std=c99', '-fno-jump-tables', '-D_DEFAULT_SOURCE', target, '-S', '-o', '-', '-x', 'c', '-'], input=text % f'#include "{name}"', capture_output=True, text=True, check=True).stdout
                wide += [l.split('#')[0].split(None, 1) for l in asm.split('\n') if '%zmm' in l.split('#')[0]]
            zero = sum('xor' in op and len(set(re.findall(r'[^, \t]+', args))) == 1 for op, args in wide)
            moves = sum(op.startswith('vmov') for op, args in wide)
            print('%s %s, %s, %s: %d, %d, %d' % (cc, version, target, form, zero, moves, len(wide) - zero - moves))
