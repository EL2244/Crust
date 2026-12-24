#!/usr/bin/env python3
"""text.py: writes machine.S, the text of asm/machine_aarch64.S in the form that ../../Machine reads, with further labels, and checks that both assemble to the same bytes, but for paciasp and autiasp."""
import os, re, subprocess, tempfile
here = os.path.dirname(os.path.abspath(__file__)); asm = here + '/../../../../code/small/asm'
out, body = [], []
whole = open(asm + '/machine_aarch64.S').read()
src = [l.rstrip() for l in re.sub(r'/\*.*?\*/', '', whole.replace('.L', 'L'), flags=re.S).split('\n') if l.strip()]
t, cc = tempfile.mkdtemp(), ['aarch64-linux-gnu-gcc', '-I' + asm, '-I' + here + '/../../Machine/include', '-march=armv8.5-a', '-Wa,-L', '-c']
plain = lambda s: s.replace('hint #25', 'nop').replace('hint #29', 'nop')      # the model has no pointer authentication
open(t + '/a.S', 'w').write(plain(whole)); subprocess.run(cc + [t + '/a.S', '-o', t + '/a.o'], check=True)
at = {w[2]: int(w[0], 16) for w in map(str.split, subprocess.run(['aarch64-linux-gnu-nm', '--defined-only', t + '/a.o'], capture_output=True, text=True).stdout.splitlines())}
ahead = re.findall(r'\[(?:NEOVERSE|APPLE)\w*\] = \{(\d+), (\d+)\}', re.search(r'(?s)ahead\[SETS\]\[2\] = .*?;', open(asm + '/../c/curve.c').read())[0])      # BASE loads so many KiB of its text
assert ahead and all(1024 * int(k) <= at['fastp_text_end' + c] - at['fastp_text' + c] for a in ahead for k, c in zip(a, ('384', '521'))), 'loads behind the text'
data, parts = False, 0
for i, l in enumerate(src):
    s = l.strip()
    if s == 'rodata' or data and s == '.text': data, parts = s == 'rodata', parts + 1; body.append('FASTP_RODATA small_data%d' % parts if data else 'FASTP_TEXT small_native')
    if data: s = re.sub(r'^(\.p2align \d+)$', r'\1, 0x0', s)
    if s.startswith('text '): s = s.split()[1] + ':'
    s = re.sub(r'#\((L\w+) - (L\w+) \+ 255\) / 256', lambda m: '#%d' % ((at[m[1]] - at[m[2]] + 255) // 256), s)
    s = re.sub(r'^address (x\d+, L)', r'FASTP_ADR  \1', s)      # two instructions, which the model takes as one
    s = {'.inst 0x2518e40%d' % n: 'pfalse p%d.b' % n for n in range(8)}.get(s, s)
    if not s or s == 'rodata' or s.startswith(('#', '//', '/*', '.cfi', 'endfunction', '.text', '.arch_extension no')): continue
    if s.startswith('function '): s = s.split()[1] + ':'
    m = re.fullmatch(r'cbnz x3, (L\w+)', src[i + 1].strip()) if i + 1 < len(src) else None
    if m and s == 'sub x3, x3, #1': body.append(m[1] + '_end:')
    s = re.sub(r'#(\d+)\*(\d+)', lambda m: '#%d' % (int(m[1]) * int(m[2])), s.replace('hint #34', 'bti c'))
    s = re.sub(r'^(and x.*)#-(\d+)$', lambda m: m[1] + '#%#x' % (2**64 - int(m[2])), s)
    s = re.sub(r'^adr (x\d+, L)', r'FASTP_ADR \1', s)      # one instruction here
    if s.startswith('.p2align') and next(x for x in reversed(body) if not x.endswith(':')) == '  ' + s: continue      # nothing lies between
    body.append(s if s.endswith(':') else '  ' + s)
# further labels: (name, label, the first instruction behind it that matches, instructions from there)
store = r'st[pr1] .*\[x[017]\b'
marks = [('LWMUL_reduce', 'LWMUL_row', 'b Lreduce', 0),
         ('Lcheck_st', 'LCHECK', 'str x0', 0), ('Lstatus', 'LEND', 'add x0', 0), ('Lstatus_end', 'LEND', 'cbz', 0),
         ('LINVERT_limbs', 'LINVERT', 'ldp', 0), ('LINVERT_asks', 'LINVERT_split', r'ldr x24, .sp', 0), ('LINVERT_low', 'LINVERT_steps', 'ssra', 0), ('LINVERT_above', 'LINVERT_steps', 'umov', 0), ('LINVERT_next', 'LINVERT_steps', 'lsl w21', 1),
         ('LINVERT_step1', 'LINVERT_steps', 'cs(neg|inc|inv)', 1), *((f'LINVERT_step{k + 1}', f'LINVERT_step{k}', 'cs(neg|inc|inv)', 1) for k in range(1, 12)),
         ('LINVERT_close', 'LINVERT_rest', 'mov x15', 0), ('LINVERT_count', 'LINVERT_steps', 'subs', 0), ('LINVERT_signed', 'LINVERT_last', 'csneg', 1), ('LINVERT_reduce', 'LINVERT_words', 'b Lreduce', 0)]
marks += [(l + '_st', l, store, 0) for l in 'LWADD Lreduce LADD384 LSUB384 LADD384s LSUB384s Lsquare384w Lcarry521 Lcarry521s'.split() + [f'L{x}{f}' for f in ('384', '521', '384s', '521s') for x in ('plus', 'minus')] + [f'Lscan{f}{x}' for f in ('384', '521', '384s', '521s', '384w') for x in ('', '_negate')]]
marks += [('LGET384_reduce', 'Lget384', 'b Lreduce', 0), ('Lmul384_step', 'Lmul384', 'add x2, x2, x30', 0), ('LGET521_reduce', 'LGET521', 'b Lreduce', 0), ('Lpair521_mul', 'Lpair521', 'b.eq', 1)]
marks += [(f'Lproducts{f}', f'Lplaced{f}', 'cbz', 1) for f in ('384s', '521s')]
marks += [(l + '_end', l, 'ret', 0) for l in ('Lplus384w', 'Lminus384w', 'Lreduce384w')] + [(l + '_back', l, 'ldp x0, x1, .sp, #288', 0) for l in ('Lproducts384w', 'Lsquares384w')]
marks += [('Lstep384w_double', 'Lstep384w', r'stp x4, x5, .x0, #-96', 0), ('Lstep384w_doubled', 'Lstep384w', 'bl Lplus384w', 1), ('Ltwice384w_cut_end', 'Ltwice384w_cut', 'sub x19', 0)]
marks += [('Lproducts384_end', 'Lproducts384', r'ldr x30, \[sp, #248', 0)] + [x for f in ('384s', '521s') for x in ((f'Lstep{f}_last', f'Lstep{f}_end', 'cbnz', 1), (f'Lstep{f}_last_end', f'Lstep{f}_end', 'b Lnext', 0))]
for name, label, pattern, more in marks:
    if label + ':' not in body: continue
    i = body.index(label + ':')
    while i < len(body) and not re.match(pattern, body[i].strip()): i += 1
    body.insert(i + more, name + ':')
text = '\n'.join(('  .p2align 5\n' if l.startswith('fastp_run') else '') + l for l in body)
open(here + '/machine.S', 'w').write('#include "fastp_asm_a64.h"\n/* Written by text.py; do not edit. */\n#@ vl any\nFASTP_TEXT small_native\n' + plain(re.sub(r'\b(?:L|fastp_)(\w+)', r'Lm_\1', text)) + '\n')
open(t + '/b.S', 'w').write(re.sub(r'FASTP_RODATA.*', '.section .rodata', re.sub(r'FASTP_ADR (?=x)', 'adr ', open(here + '/machine.S').read())))
subprocess.run(cc[:-3] + ['-march=armv8.5-a+sve2', '-Wa,-L', '-c', t + '/b.S', '-o', t + '/b.o'], check=True)
for o in 'ab':      # linked, for the addresses of data
    subprocess.run(['aarch64-linux-gnu-ld', '-e0', '-o', t + '/%s.elf' % o, t + '/%s.o' % o], check=True)
    subprocess.run(['aarch64-linux-gnu-objcopy', '-O', 'binary', '-j', '.text', '-j', '.rodata', t + '/%s.elf' % o, t + '/' + o], check=True)
assert not re.search(r';|^\s*#\s*define|\.set|\.equ', re.sub(r'(?s)/\*.*?\*/', '', whole), re.M), 'a form that is not read'
code_sections = re.findall(r'^ *\d+ (\S+) .*\n.*CODE', subprocess.run(['aarch64-linux-gnu-objdump', '-h', t + '/a.o'], capture_output=True, text=True).stdout, re.M)
places = lambda o: {re.sub(r'^Lm_(run_|text)', r'fastp_\1', w[2]): w[:2] for w in map(str.split, subprocess.run(['aarch64-linux-gnu-nm', '--defined-only', t + '/%s.o' % o], capture_output=True, text=True).stdout.splitlines())}
exported = {n: v for n, v in places('a').items() if v[1].isupper()}
assert code_sections == ['.text'] and exported and all(v[1] == 'T' and places('b')[n][0] == v[0] for n, v in exported.items()), 'other symbols'
assert not re.search(r'^[0-9a-f]+ R_(?!AARCH64_(ADR_PREL_PG_HI21|ADD_ABS_LO12_NC) +\.(rodata|text))', subprocess.run(['aarch64-linux-gnu-objdump', '-r', '-j', '.text', t + '/a.o'], capture_output=True, text=True).stdout, re.M), 'relocations'
loaded = re.findall(r'^ *\d+ (\S+) +0*([0-9a-f]+) .*\n.*ALLOC', subprocess.run(['aarch64-linux-gnu-objdump', '-h', t + '/a.o'], capture_output=True, text=True).stdout, re.M)
assert {n for n, size in loaded if size != '0'} <= {'.text', '.rodata', '.eh_frame', '.note.gnu.property'}, loaded
assert open(t + '/a', 'rb').read() == open(t + '/b', 'rb').read() != b'', 'bytes differ'
names = lambda o, p: {m[3]: m[1] for l in subprocess.run(['aarch64-linux-gnu-nm', t + o], capture_output=True, text=True).stdout.split('\n') if (m := re.fullmatch(r'(\w+) (\w) ' + p, l))}
exported = names('/a.o', r'(?<=T )fastp_(\w+)')      # the entries and the ends of the routines' text lie at their labels, and nothing else is exported
assert exported and len(exported) == len(names('/a.o', r'(?<=[A-Z] )(\w+)')) and exported.items() <= names('/b.o', r'\.?Lm_(\w+)').items(), exported
print(len(body), 'lines')
