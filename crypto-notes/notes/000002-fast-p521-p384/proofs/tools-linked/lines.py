#!/usr/bin/env python3
"""lines.py x86|a64 OUT FILE..: every distinct instruction of the files, assembled by GNU as (OUT.bin), with its address (OUT.map).  Targets of branches become T (near and far), other names D."""
import re, subprocess, sys
from forms import form
a64, out = sys.argv[1] == 'a64', sys.argv[2]
tool = lambda t: ('aarch64' if a64 else 'x86_64') + '-linux-gnu-' + t
L = {}
for f in sys.argv[3:]:
    for l in open(f):
        l = l.split('//')[0].split('#@')[0].strip()
        l = {'.inst 0xd503415f': 'msr dit, #1', '.inst 0xd50330ff': 'sb'}.get(l, l)
        if not l or l[0] in '.#/*' or l.endswith(':') or (l.startswith('FASTP_') and not re.match('FASTP_(ADR|CALL)', l)): continue
        l = re.sub(r'^FASTP_CALL', 'bl' if a64 else 'call', l)
        br = re.match(r'(b|bl|b\.\w+|cbn?z|tbn?z|adr) ' if a64 else r'(j\w+|call\w?) +[^*]', l)
        l = re.sub(r'\b(\.?L\w+|[a-z]\w*_\w+)$', 'T', l) if br else re.sub(r'(?<![%\w])(\.?L\w*_\w+|fastp\w+)', 'D', l)
        l = re.sub(r'\bD\+(\d+)', lambda m: 'D+%d' % (int(m[1]) % 1024), l)      # within the page of the runs
        L[l] = bool(br)
if a64 and not any(l.startswith('mov x') for l in L): L['mov x0, x1'] = False      # hw probes the core with a move
if not any(L.values()): L['b T' if a64 else 'jmp T'] = True
n = len(L)
L = [l for l in L if not L[l]] + [l for l in L if L[l]] * 2
near = [k for k in range(n, len(L))]
s = ['.arch armv8.5-a+sve2+sha3+aes+sha2+sb', '.macro FASTP_ADR r, s', 'adrp \\r, \\s', 'add \\r, \\r, :lo12:\\s', '.endm'] * a64 + ['.globl _start', '_start:', 'svc #0' if a64 else 'syscall']
for k, l in enumerate(L):
    if k == n: s.append('.skip 1024')
    if k >= n and (k - n) == len(near) // 2: s += ['nop', 'T: nop']
    s += ['Q%d:' % k, l, 'E%d:' % k] + ['nop'] * (a64 or k < n)
open(out + '.s', 'w').write('\n'.join(s) + '\n')
subprocess.run([tool('as'), '-o', out + '.o', out + '.s'], check=True); subprocess.run([tool('ld'), '-static', '--defsym', 'D=0x20001800', '-o', out + '.bin', out + '.o'], check=True)
at = {w[2]: w[0] for w in map(str.split, subprocess.run([tool('nm'), out + '.bin'], capture_output=True, text=True).stdout.splitlines())}
o = open(out + '.map', 'w'); print('d', 'T', at['T'], sep='\t', file=o)
for k, l in enumerate(L): print('l', k, at['Q%d' % k], at['E%d' % k], 1 + l.startswith('FASTP_ADR'), form(l), l, sep='\t', file=o)
print(len(L), 'lines', len({form(l) for l in L}), 'forms')
