#!/usr/bin/env python3
"""forms_of.py FILE.S.. > FORMS: the instructions of AArch64 files as difftest forms: general registers below x29 renamed in
order of appearance (x1, x2, ..), vector registers likewise, branch targets T, the symbol of FASTP_ADR D; one of each."""
import re, sys
out = set()
for f in sys.argv[1:]:
    for line in open(f):
        s = line.split('//')[0].strip()
        if not s or s.startswith(('#', '.', '*', '/*')) or s.endswith(':') or (s.startswith('FASTP_') and not s.startswith('FASTP_ADR')):
            continue
        if s.startswith('FASTP_ADR'):
            s = re.sub(r',\s*\S+$', ', D', s)
        mn = s.split()[0]
        if mn in ('brk', 'udf'):  # traps, which have no meaning in the model
            continue
        if mn in ('b', 'bl', 'cbz', 'cbnz', 'tbz', 'tbnz') or mn.startswith('b.'):
            s = re.sub(r'\w+$', 'T', s)
        s = re.sub(r'\{v(\d+)(\.\w+) *- *v(\d+)\.\w+\}', lambda m: '{%s}' % ', '.join('v%d%s' % (k, m[2]) for k in range(int(m[1]), int(m[3]) + 1)), s)
        gm, vm = {}, {}
        for r in re.findall(r'v(\d+)', ''.join(re.findall(r'\{[^}]*\}', s))): vm.setdefault(int(r), len(vm) + 1)  # lists stay consecutive
        def g(m):
            n = int(m[2])
            if n >= 29: return m[0]
            return '%s%d' % (m[1], gm.setdefault(n, len(gm) + 1))
        def v(m): return '%s%d' % (m[1], vm.setdefault(int(m[2]), len(vm) + 1))
        s = re.sub(r'\b([xw])(\d+)\b', g, s)
        out.add(re.sub(r'\b([vqdsbhz])(\d+)\b', v, s))
print('\n'.join(sorted(out)))
