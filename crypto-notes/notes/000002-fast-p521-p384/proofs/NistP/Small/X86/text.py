#!/usr/bin/env python3
"""text.py ASM_DIR FILE.S OUT.S: writes the file in the text that ../../Machine reads (macros of fastp_asm.h, labels with an underscore), assembles both
and demands the same bytes of code and data.  Trusted for: the program of the theorems is the file."""
import os, re, subprocess, sys, tempfile
d, src, out = sys.argv[1:4]
a64 = 'aarch64' in src
tool = lambda t: ('aarch64-linux-gnu-' if a64 else '') + t
lines = ['#include "fastp_asm%s.h"' % ('_a64' * a64), '/* Written by text.py from %s; do not edit. */' % src, 'FASTP_TEXT small_text']
tmp = tempfile.mkdtemp()
subprocess.run([tool('gcc'), '-c', '-I', d, '-o', tmp + '/n.o', os.path.join(d, src)], check=True)
at = {w[2]: int(w[0], 16) for w in map(str.split, subprocess.run([tool('nm'), tmp + '/n.o'], capture_output=True, text=True).stdout.splitlines()) if len(w) == 3}
ahead = re.findall(r'\[(?!NEOVERSE|APPLE)\w+\] = \{(\d+), (\d+)\}', re.search(r'(?s)ahead\[SETS\]\[2\] = .*?;', open(d + '/../c/curve.c').read())[0])      # BASE loads so many KiB of its text
assert ahead and all(1024 * int(k) <= at['fastp_text_end' + c] - at['fastp_text' + c] for a in ahead for k, c in zip(a, ('384', '521'))), 'loads behind the text'
text = re.sub(r'\t\.rept (\d+)\n(.*\n)\t\.endr\n', lambda m: m[2] * int(m[1]), open(os.path.join(d, src)).read())
text = re.sub(r'\$(\(\(.*\))(?=, %)', lambda m: '$%d' % eval(m[1], at), text)      # distances between labels
for a, b in re.findall(r'(?m)^(L\w+):\n(?:\s*(?:\.cfi.*|/?\*.*|gap.*|)\n)*\s*\.p2align \d\n(L\w+):', text):      # a place before padding, from the label behind it
    if a in at: text = text.replace('leaq %s(' % a, 'leaq %s-%d(' % (b, at[b] - at[a]))
text = re.sub(r'\t\.skip (\d+), 0xcc\n', lambda m: '\tint3\n' * int(m[1]), text)
text = re.sub(r'\.byte .*/\* (xchgq .*) \*/', r'\1', text)
text = re.sub(r'(?s)/\*.*?\*/', '', text)
text = re.sub(r'\tgap \d+\n|(?<=\n)Lstart:\n', '', text)      # for other assemblers; only distances name the start
text = '\n\n' + re.sub(r'/\*.*?\*/', '', text.split('\n', 2)[2], flags=re.S)
code, data, pad, late = lines, [], False, []
for l in text.splitlines():
    t = re.sub(r'\bL(?!fastp|part)([A-Za-z0-9_]+)', lambda m: 'Lu_' + m[1].lower(), l.strip().replace('fastp_run_', 'fastprun_').replace('{vex3} ', ''))
    w = t.split()
    if t == '.text': lines = code
    elif t == 'late': lines = late; lines.append('FASTP_TEXT late_%d' % len(late))      # behind all other text
    elif not w or t.startswith(('/*', '//', '.cfi', '#', 'text ')): continue
    elif pad:
        assert t in ('endbr64', 'bti c'), t
        pad = False
    elif w[0] == 'function': lines.append('FASTP_LOCAL ' + w[1]); pad = True
    elif w[0] == 'endfunction': lines.append('FASTP_END ' + w[1])
    elif w[0] == 'rodata': lines = data; lines.append('FASTP_RODATA small_data' + str(len(data)) * (not a64))      # a block for each routine
    elif w[0] == '.p2align' and lines is data: lines.append('  .p2align %s, 0x0' % w[1])
    else: lines.append(('' if t.endswith(':') else '  ') + t)
lines = code + data
lines = [l for l in lines if not (l.endswith('_last:') and not any(x.endswith(' ' + l[:-1]) or l[:-1] + '(' in x for x in lines))]      # ends, which only distances named
named = set(re.findall(r'L\w+', '\n'.join(l for l in lines + late if not l.endswith(':'))))
lines, late = ([l for l, n in zip(x, x[1:] + ['']) if not (l.endswith(':') and n.endswith('0xcc') and l[:-1] not in named)] for x in (lines, late))      # and ends before traps
last = 0 if a64 else 2
lines += late + ['FASTP_TEXT last_part', '  int3'][:last]      # the model ends on a trap
open(out, 'w').write('\n'.join(lines) + '\n')
back = '\n'.join(re.sub(r'^FASTP_LOCAL (\w+)', r'.p2align 5\n\1: ' + ('bti c' if a64 else 'endbr64'), re.sub(r'^FASTP_RODATA.*', '.section .rodata', re.sub(r'^FASTP_END.*', '', re.sub(r'^FASTP_TEXT.*', '.text', l)))) for l in lines[3:len(lines) - last])
open(tmp + '/b.s', 'w').write(back + '\n')
open(tmp + '/l.ld', 'w').write('SECTIONS { . = 0x10000; .text : { *(.text) } . = 0x400000; .rodata : { *(.rodata) } /DISCARD/ : { *(*) } }')
for s, o in ((os.path.join(d, src), 'a'), (tmp + '/b.s', 'b')):
    subprocess.run([tool('gcc'), '-c', '-I', d, '-o', tmp + '/%s.o' % o, s], check=True)
    subprocess.run([tool('ld'), '-T', tmp + '/l.ld', '-e', '0', '--oformat', 'binary' if not a64 else 'elf64-littleaarch64', '-s', '-o', tmp + '/' + o, tmp + '/%s.o' % o], check=True)
assert not re.search(r';|^\s*#\s*define|\.set|\.equ', re.sub(r'(?s)/\*.*?\*/', '', open(os.path.join(d, src)).read()), re.M), 'a form that is not read'
code_sections = re.findall(r'^ *\d+ (\S+) .*\n.*CODE', subprocess.run([tool('objdump'), '-h', tmp + '/a.o'], capture_output=True, text=True).stdout, re.M)
places = lambda o: {re.sub(r'fastprun_|Lm_run_', 'fastp_run_', w[2]): w[:2] for w in map(str.split, subprocess.run([tool('nm'), '--defined-only', tmp + '/%s.o' % o], capture_output=True, text=True).stdout.splitlines())}
exported = {n: v for n, v in places('a').items() if v[1].isupper() and not n.startswith('fastp_text')}
assert code_sections == ['.text'] and exported and all(v[1] == 'T' and places('b')[n][0] == v[0] for n, v in exported.items()), 'other symbols'
loaded = re.findall(r'^ *\d+ (\S+) +0*([0-9a-f]+) .*\n.*ALLOC', subprocess.run([tool('objdump'), '-h', tmp + '/a.o'], capture_output=True, text=True).stdout, re.M)
assert {n for n, size in loaded if size != '0'} <= {'.text', '.rodata', '.eh_frame', '.note.gnu.property'}, loaded
assert open(tmp + '/a', 'rb').read() == open(tmp + '/b', 'rb').read(), 'the bytes differ'
nm = lambda o: [w for w in map(str.split, subprocess.run([tool('nm'), tmp + o], capture_output=True, text=True).stdout.splitlines()) if len(w) == 3]
exported = {(w[2].replace('fastp_run_', 'fastprun_'), w[0], 't') for w in nm('/a.o') if w[1].isupper() and not w[2].startswith('fastp_text')}      # the entries lie where the proofs begin, and nothing else is exported
assert exported and all(w[1] == 'T' for w in nm('/a.o') if w[1].isupper()) and exported <= {(w[2], w[0], w[1]) for w in nm('/b.o')}, exported
print(len(lines), 'lines, same bytes')
