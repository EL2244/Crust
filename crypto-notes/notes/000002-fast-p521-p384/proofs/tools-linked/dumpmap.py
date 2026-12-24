#!/usr/bin/env python3
"""dumpmap.py DUMP_PY PACKAGE GOARCH COMMITTED.S OUT: runs dump.py, requires its text to be the committed one, keeps the binary (OUT.bin) and writes the address of each line (OUT.map)."""
import os, re, shutil, sys
dump, pkg, arch, committed, base = sys.argv[1:]
sys.argv = [dump, pkg, arch, base + '.S', base]
src = open(dump).read().replace("        text.append('  ' + ", "        where_.append(a); text.append('  ' + ").replace("text, data, want = [], {}, []", "text, data, want, where_ = [], {}, [], []")
__file__ = os.path.realpath(dump)
exec(src)
assert open(base + '.S').read() == open(committed).read(), 'not the committed text'
shutil.copy(tmp + '/t', base + '.bin')
from forms import form
at, o = iter(where_), open(base + '.map', 'w')
for n, l in enumerate(open(committed), 1):
    if l.startswith('  ') and not l.startswith('  .'):
        a = next(at); k = 1 + l.startswith('  FASTP_ADR')
        if k == 2: assert next(at) == a + 4
        print('c', n, '%x' % a, k, form(l.strip()), sep='\t', file=o)
assert next(at, None) is None
print('d', 'end', '%x' % (syms[names[-1]][0] + syms[names[-1]][1]), sep='\t', file=o)
for s, d in data.items(): print('d', label(s), '%x' % d[0], sep='\t', file=o)
