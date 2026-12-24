#!/usr/bin/env python3
"""Instructions per cycle for one instruction form; prints rows of rates.tsv. RUN='taskset -c 3' ./rates.py CORE

R runs through the registers, and S and T are registers written 15 and 9 instructions earlier. Registers with a number are not written."""
import os
import platform
import subprocess
import sys
import tempfile

if len(sys.argv) != 2:
    sys.exit(__doc__)
flags = set(open('/proc/cpuinfo').read().split()) if os.path.exists('/proc/cpuinfo') else {'sha3'}
if platform.machine() in ('aarch64', 'arm64'):
    forms = ['eor vR.16b, vS.16b, vT.16b', 'shl vR.2d, vS.2d, #1', 'mul vR.4s, vS.4s, v31.4s', 'sqdmulh vR.4s, vS.4s, v31.4s',
             'mul vR.8h, vS.8h, v31.8h', 'eor xR, xR, x17', 'eor xR, xR, x17, ror #7']
    if 'sha3' in flags:
        forms += ['eor3 vR.16b, vR.16b, vS.16b, vT.16b', 'bcax vR.16b, vR.16b, vS.16b, vT.16b', 'rax1 vR.2d, vS.2d, vT.2d',
                  'xar vR.2d, vS.2d, vT.2d, #7']
    chain, loop, options = 'add x1, x1, x17', 'subs %0, %0, #1\\nb.ne 1b', '-march=armv8.2-a+sha3'
    used = [f'x{r}' for r in range(12)] + [f'v{r}' for r in range(24)]
else:
    forms, wide = ['vpxor %ymm15, %ymmR, %ymmR', 'vpsllq $1, %ymmR, %ymmR'], 'avx512vl' in flags
    if wide:
        forms += [f.replace('W', w + 'mm') for w in 'yz' for f in (
            'vpxorq %WS, %WT, %WR', 'vprolq $7, %WS, %WR', 'vpternlogq $0x96, %W30, %W31, %WR', 'vpternlogq $0x96, %WS, %W31, %WR',
            'vpternlogq $0x96, %WS, %WT, %WR')]
    chain, loop, options = 'add %rcx, %rdx', 'dec %0\\njnz 1b', '-mavx512f' * wide
    used = ['rdx'] + [f'xmm{r}' for r in range(24 if wide else 12)]


def timed(code, n):
    body = '\\n'.join(code).replace('%', '%%')
    return f'''({{ long n = {n}; double t = now();
      __asm__ volatile("1:\\n{body}\\n{loop}" : "+r"(n) : : {', '.join(f'"{r}"' for r in used)}, "cc"); (now() - t) / {n * len(code)}; }})'''


# The length of a cycle is taken from dependent additions that run right after the form, at the clock frequency that it leaves.
c = '''#include <stdio.h>
#include <time.h>
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + t.tv_nsec * 1e-9; }
int main(int n, char **core) {'''
for form in forms:
    n = 24 if 'S' in form else 12
    code = [form.replace('R', str(r)).replace('S', str((r + 9) % n)).replace('T', str((r + 15) % n)) for r in range(n)] * (96 // n)
    c += f'''{{ double best = 1, cycle = 1; for (int r = 0; r < 400; r++) {{ double t = {timed(code, 20000)}, u = {timed([chain] * 96, 2000)};
      if (t < best) best = t; if (u < cycle) cycle = u; }}
      printf("%s\\t%s\\t%.2f\\n", core[1], "{form}", cycle / best); }}'''
with tempfile.TemporaryDirectory() as d:
    open(d + '/a.c', 'w').write(c + '}\n')
    subprocess.run(['cc', '-O1', *options.split(), d + '/a.c', '-o', d + '/a'], check=True)
    subprocess.run(os.environ.get('RUN', '').split() + [d + '/a', sys.argv[1]], check=True)
