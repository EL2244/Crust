"""python3 text.py IMAGE.o > p.s: the binary as assembly text with labels, for rewrite.py."""
import re, subprocess, sys
run = lambda *a: subprocess.run(a, capture_output=True, text=True).stdout.split('\n')
sym = sorted((int(l.split()[0], 16), l.split()[2]) for l in run('nm', sys.argv[1]) if l and l.split()[2] != 'prog_image')
first = next(a for a, n in sym if n == 'm_out1')
subprocess.run(['objcopy', '-O', 'binary', '-j', '.text', sys.argv[1], sys.argv[1] + '.bin'], check=True)
raw = open(sys.argv[1] + '.bin', 'rb').read()
code = [(int(m.group(1), 16), re.sub(r'^(jmp|call|ret)q|^(\w+)\.s\b', r'\1\2', m.group(2).strip()))
        for l in run('objdump', '-d', '--no-show-raw-insn', '-M', 'suffix', f'--start-address={first}', sys.argv[1])
        if (m := re.match(r'^\s*([0-9a-f]+):\t(.*)$', l)) and 'int3' not in l]
to = {int(m.group(1), 16) for _, t in code if (m := re.match(r'^j\w+\s+([0-9a-f]+) <', t))}; name = dict(sym)
print('\t.section .rodata\n\t.balign 64\ntables:')
for i in range(0, first, 32): print('\t.byte ' + ','.join(map(str, raw[i:min(i + 32, first)])))
print('\t.text')
for a, t in code:
    if a in name: print((f'\t.globl {name[a]}\n' if name[a].startswith('prog_') else '') + f'\t.type {name[a]}, @function\n{name[a]}:')
    if a in to: print(f'.L{a:x}:')
    t = re.sub(r'^(j\w+)\s+([0-9a-f]+) <.*', r'\1\t.L\2', t)
    t = re.sub(r'^call\s+[0-9a-f]+ <(\w+)>', r'call\t\1', t)
    t = re.sub(r'-?0x[0-9a-f]+\(%rip\)(\S+)\s+# ([0-9a-f]+) <.*', lambda m: f'tables+{int(m.group(2), 16)}(%rip){m.group(1)}', t)
    print('\t' + re.sub(r'^(\S+)\s+', r'\1\t', t))
print('\t.section .note.GNU-stack,"",@progbits')
