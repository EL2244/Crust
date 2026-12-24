#!/usr/bin/env python3
"""lists.py x86|a64 [near]: the distinct instruction lines of the assembly files. Code labels become T and data labels D;
with near, displacements on x86-64 are taken modulo 64, so that accesses fall into the test buffer."""
import glob, os, re, sys
arch = sys.argv[1]
seen = {}
for f in sorted(glob.glob(os.path.dirname(os.path.abspath(__file__)) + '/../../code/asm/' + {'x86': 'x86_64', 'a64': 'aarch64'}[arch] + '/*.S')):
    for l in re.findall(r'^ +((?:[a-z{]|\.inst|FASTP_ADR).*?) *(?://.*)?$', open(f).read(), re.M):
        l = re.sub(r'^((call|j|b|bl|b\.\w+|[ct]bn?z)\w* (.*, )?)[A-Za-z_]\w+$', r'\1T', l) if re.match(r'call|j|bl? |b\.|[ct]bn?z', l) else l
        l = re.sub(r'[^\s,]+\(%rip\)', 'D(%rip)', re.sub(r'(FASTP_ADR \w+), .*', r'\1, D', l))
        if len(sys.argv) > 2: l = re.sub(r'(-?\d+)\(', lambda m: '%d(' % (int(m[1]) % 64), l)
        seen[l] = 1
print('\n'.join(seen))
