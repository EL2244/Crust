#!/usr/bin/env python3
"""rustas.py INCLUDE .. FILE -o OBJECT: assembles through global_asm, the .inc file first, with a table of lines for CrossCheck."""
import os, re, subprocess, sys, tempfile
inc, f, o = sys.argv[1], sys.argv[-3], os.path.abspath(sys.argv[-1])
head = open(inc + '/fastp_elf.inc').read() + '''.file 1 "%s"
.section .debug_abbrev,"",@progbits
.byte 1, 0x11, 0, 0x10, 0x17, 0x03, 0x08, 0, 0, 0
.section .debug_info,"",@progbits
.long 16
.short 4
.long 0
.byte 8, 1
.long 0
.asciz "m.S"
.text
''' % os.path.abspath(f)
loc = lambda n, l: '' if re.match(r'(\s*[\w.]+:)*\s*\.', l) else '.loc 1 %d' % n      # directives have no place in the table
with tempfile.TemporaryDirectory() as d:
    open(d + '/g.s', 'w').write(head + ''.join('%s\n%s\n' % (loc(n + 1, l), l) for n, l in enumerate(open(f).read().split('\n'))))
    open(d + '/l.rs', 'w').write('#![no_std]\ncore::arch::global_asm!(include_str!("g.s"), options(att_syntax, raw));\n')
    r = subprocess.run(['rustc', '--crate-type=lib', '--emit=obj', '-Cllvm-args=--save-temp-labels', '-o', o, 'l.rs'], cwd=d, capture_output=True, text=True)
for kind, text, n in re.findall(r'^(error|warning): (.*)\n(?:.*\n){1,3}? *--> <inline asm>:(\d+)', r.stderr, re.M):
    print('m.S:%d: %s: %s' % ((int(n) - 1 - head.count('\n')) // 2, kind, text), file=sys.stderr)
sys.exit(r.returncode)
