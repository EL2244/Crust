#!/usr/bin/env python3
"""tokens.py: GCC's preprocessor gives the same tokens as clang's for the C files of this machine's architecture, under the options of expand.py; pragmas apart."""
import os, platform, re, subprocess, sys, tempfile
code = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../code')
files = ['target_' + t for t in ('neon sha3 v2 apple' if platform.machine() == 'aarch64' else 'avx2 avx512y avx512 zen').split()]
files += 'target_portable keccak_portable kem_portable dsa_portable dsa_sample_portable api sha3'.split()
def tokens(cc, f, *more):
    with tempfile.TemporaryDirectory() as empty:
        for h in 'stddef stdint string'.split(): open(f'{empty}/{h}.h', 'w')
        text = subprocess.run([cc, '-O2', '-nostdinc', f'-I{empty}', f'-I{code}/include', f'-I{code}/c', '-E', '-P', '-D_Alignas(n)=__attribute__((aligned(n)))',
                               '-D_Static_assert(a,b)=asserted', '-Drestrict=', *more, f'{code}/c/{f}.c'], capture_output=True, text=True, check=True).stdout
    return re.findall(r'"(?:\\.|[^"])*"|\w+|<<=|>>=|\.\.\.|->|\+\+|--|<<|>>|&&|\|\||[-+*/%&|^<>=!]=|\S', re.sub(r'^ *#pragma .*\n', '', text, flags=re.M))
bad = 0
for f in files:
    a, b = tokens('clang', f), tokens('gcc', f)
    bad += a != b
    print(f'{f}.c: {len(a)} tokens,', 'equal' if a == b else 'DIFFERENT at ' + ' '.join(next(a[i:i + 9] for i in range(len(a) + 1) if a[i:i + 1] != b[i:i + 1])))
seen = tokens('clang', files[0]) != tokens('gcc', files[0], '-DFASTPQ_TAINT')
print('control, FASTPQ_TAINT defined for gcc:', 'different' if seen else 'MISSED')
sys.exit(bad or not seen)
