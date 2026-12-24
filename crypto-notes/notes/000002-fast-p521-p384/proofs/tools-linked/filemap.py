#!/usr/bin/env python3
"""filemap.py x86|a64 NOTE OUT: links drive.c with code/small (OUT.bin) and writes the address there of each line of the proofs' machine.S (OUT.map, OUTmachine.S).
Fails unless the lines assemble to the bytes of the program, but for addresses that the linker fills in and for paciasp and autiasp."""
import bisect, glob, re, shutil, subprocess as sp, sys
from forms import form
a64, note, out = sys.argv[1] == 'a64', sys.argv[2], sys.argv[3]
tool = lambda t: ('aarch64' if a64 else 'x86_64') + '-linux-gnu-' + t
run = lambda t, *a: sp.run([tool(t), *a], capture_output=True, text=True, check=True).stdout
S = note + '/code/small/'; text = note + '/proofs/NistP/Small/%s/machine.S' % ('A64' if a64 else 'X86'); shutil.copy(text, out + 'machine.S')
sp.run([tool('gcc'), '-O2', '-static', '-std=c99', '-D_DEFAULT_SOURCE', '-I' + S + 'c', '-I' + S + 'asm', '-Wa,-I' + S + 'asm', '-o', out + '.bin', 'drive.c', *glob.glob(S + 'c/*.c'), S + 'asm/machine_%s.S' % ('aarch64' if a64 else 'x86_64')], check=True)
nm = lambda f: {w[2]: int(w[0], 16) for w in map(str.split, run('nm', f).splitlines()) if len(w) == 3}
L, s = {}, ['.arch armv8.5-a+sve2', '.macro two r, s', 'adrp \\r, \\s', 'add \\r, \\r, :lo12:\\s', '.endm'] * a64
for n, l in enumerate(open(text), 1):
    if l.startswith('FASTP_TEXT last_part'): break      # the trap on which the model ends is not in the program
    if re.match(r'  ([a-z{]|\.inst|FASTP_ADR)', l): L[n] = l.strip(); s.append('Q%d:' % n)
    if l.startswith('FASTP_LOCAL'): L[n] = 'endbr64'
    for a, b in (r'#.*|/\*.*|FASTP_END.*', ''), (r'FASTP_TEXT.*', '.text'), (r'FASTP_RODATA.*', '.section .rodata'), (r'FASTP_LOCAL (\w+)', r'.p2align 5\n\1: Q%d: endbr64' % n), ('  FASTP_ADR  ', 'two '), ('  FASTP_ADR ', 'adr '):
        l = re.sub('^' + a, b, l)
    s.append(l.rstrip())
open(out + '.s', 'w').write('\n'.join(s) + '\n.text\nQend:\n'); run('as', '-o', out + '.o', out + '.s')
q, at = nm(out + '.o'), nm(out + '.bin'); base = at['fastp_run_neon384' if a64 else 'fastp_run_avx2384']
for f, k in ('.o', '.a'), ('.bin', '.b'): run('objcopy', '-O', 'binary', '-j', '.text', out + f, out + k)
t0 = int(re.search(r' \.text +\S+ +(\S+)', run('objdump', '-h', out + '.bin'))[1], 16)
a, b = open(out + '.a', 'rb').read(), open(out + '.b', 'rb').read()[base - t0:]
starts = sorted((q['Q%d' % n], n) for n in L); line = lambda i: starts[bisect.bisect(starts, (i, 1e9)) - 1][1]
linked = {line(int(x, 16)) for x in re.findall(r'^([0-9a-f]+) R_', run('objdump', '-r', '-j', '.text', out + '.o'), re.M)}
pac = {line(i) for i in range(q['Qend']) if a[i] != b[i]} - linked
assert all(a64 and L[n] == 'nop' and b[q['Q%d' % n]:q['Q%d' % n] + 4].hex() in ('3f2303d5', 'bf2303d5') for n in pac), sorted(pac)[:9]
print(len(L), 'instructions;', len(linked), 'with an address from the linker,', len(pac), 'for pointer authentication')
o = open(out + '.map', 'w')
for n in L: print('c', n, '%x' % (base + q['Q%d' % n]), 1 + L[n].startswith('FASTP_ADR  '), 'pac' if n in pac else form(L[n]), sep='\t', file=o)
print('d', 'end', '%x' % (base + q['Qend']), sep='\t', file=o)
for k, v in at.items():
    if k[0] == 'L': print('d', 'Lm_' + k[1:] if a64 else 'Lu_' + k[1:].lower(), '%x' % v, sep='\t', file=o)
for r in re.findall(r'R\((\d\w+),', open(S + 'c/routines.h').read()):      # the place of each routine's first instruction among the lines
    if 'Lfastp' + r in at: print('r', r, sorted(q['Q%d' % n] for n in L).index(at['Lfastp' + r] - base), sep='\t', file=o)
