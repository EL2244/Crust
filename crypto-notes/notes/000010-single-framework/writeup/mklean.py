#!/usr/bin/env python3
"""Writes table-lean.tex, the names in ../lean/Claims.lean by section and topic. With an argument it prints them."""
import re, sys
rows = []
for line in open('../lean/Claims.lean', encoding='utf8'):
    if m := re.match(r'/-! ## (.*) \(Section (\d+)\) -/', line): rows.append((m[2], m[1].replace('–', '--'), []))
    if m := re.match(r'#guard_msgs in #check (\S+)', line): rows[-1][2].append(m[1].removeprefix('Frm.'))
with sys.stdout if sys.argv[1:] else open('table-lean.tex', 'w', encoding='utf8') as f:
    for sec, topic, names in rows:
        f.write('\\item[%s, %s.] %s\n' % (sec, topic, ', '.join('\\lean{%s}' % n.replace('_', '\\_') for n in names)))
