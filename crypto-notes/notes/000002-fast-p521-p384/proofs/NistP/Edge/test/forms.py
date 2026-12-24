#!/usr/bin/env python3
"""forms.py [write]: the functions of forms/ as gcc and clang compile them give forms/expected.txt, which TestReadC.lean asks of the interpreter."""
import os, shutil, subprocess, sys, tempfile
d = os.path.dirname(os.path.realpath(__file__)) + '/forms'
main = '''#include "forms.h"
#include <stdio.h>
uint64_t f0(uint64_t), f1(uint64_t), f2(uint64_t), f3(uint64_t), f4(uint64_t), f5(uint64_t), f6(uint64_t), f7(uint64_t), f8(uint64_t);
int main(void) {
  uint64_t (*f[])(uint64_t) = {f0, f1, f2, f3, f4, f5, f6, f7, f8}, x[] = {0, 1, 2, 3, 1000, 0xffffffff, 1ull << 63, -1ull};
  static __attribute__((aligned(64))) uint64_t w[40];
  for (int i = 0; i < 9; i++) for (int j = 0; j < 8; j++) printf("f%d %llu %llu\\n", i, (unsigned long long)x[j], (unsigned long long)f[i](x[j]));
  for (int k = 0; k < 8; k++) printf("skew %d %llu\\n", k, (unsigned long long)fastp_line((fastp_room *)(w + 8 - k)));
}
'''
seen = set()
with tempfile.TemporaryDirectory() as t:
    open(t + '/main.c', 'w').write(main)
    for cc in filter(shutil.which, ('gcc', 'clang')):
        for o in ('-O0', '-O2', '-O3', '-O1 -fsanitize=address,undefined -fno-sanitize-recover=all'):
            subprocess.run(f'{cc} {o} -std=gnu99 -I{d} -o {t}/a {t}/main.c {d}/a.c {d}/b.c', shell=True, check=True)
            seen.add(subprocess.check_output(t + '/a', text=True))
if sys.argv[1:] == ['write'] and len(seen) == 1: open(d + '/expected.txt', 'w').write(next(iter(seen)))
same = seen == {open(d + '/expected.txt').read()}
print('no difference' if same else 'DIFFERENT'); sys.exit(not same)
