#!/usr/bin/env python3
"""text.py FILE.S > open.S: the routines in doubles, with the labels of Small/X86/text.py.  Not trusted: the link checks that this program lies in that of Small/X86/machine.S."""
import re, struct, sys
t = open(sys.argv[1]).read()
t = t[t.index('\nLfastp384_open_base:'):]
code, data = t.split('Lopen384last:')[0], t[t.index('\nLopen384table:'):].split('\tlate')[0]
def lines(s):
    for l in re.sub(r'(?s)/\*.*?\*/', '', s).splitlines():
        l = re.sub(r'\bL(?!fastp)([A-Za-z0-9_]+)', lambda m: 'Lu_' + m[1].lower(), l.strip())
        if l.startswith('.double'): l = '.quad ' + ', '.join('0x%x' % struct.unpack('<Q', struct.pack('<d', float(x)))[0] for x in l[7:].split(','))
        if l and not l.startswith(('.cfi', 'gap', '#', '//')): yield ('' if l.endswith(':') else '  ') + l
print('\n'.join(['#include "fastp_asm.h"', 'FASTP_TEXT open_text', *lines(code), 'FASTP_RODATA open_data', '  .p2align 6, 0x0', *lines(data)]))
