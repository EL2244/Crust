#!/usr/bin/env python3
"""listed.py [FILE..]: the mnemonics of ifma.S, avx2.S, slow.S and the files against the extract of Intel's list in code/small/tests/step_x86.h.  Exits 1 unless those that it lacks are the ones below, which README.md names."""
import os, re, sys
here = os.path.dirname(os.path.realpath(__file__))
SECRET = 'bzhi sarx vpbroadcastq vmovdqu16 kxorw'
PUBLIC = 'kmovq kmovw knotw vpcmpgtq ldmxcsr stmxcsr lfence vzeroupper call ret nopl nopw'
ALIAS = dict(cmpq='cmp', orl='or', movabs='mov', movsbq='movsx', movl='mov')
lists = re.findall(r'(?s)(?:timed|compiled) =(.*?)/\* assumed', open(here + '/../../../../code/small/tests/step_x86.h').read())
listed = set(' '.join(re.findall(r'"(.*?)"', ''.join(lists))).split())
used = {l.split()[0] for f in [here + '/ifma.S', here + '/avx2.S', here + '/slow.S'] + sys.argv[1:] for l in open(f) if re.match(r'  [a-ik-z]', l)}      # without jumps
other = {ALIAS.get(m, m) for m in used} - listed
print(len(used), 'mnemonics; not in the extract:', *sorted(other))
sys.exit(other != set((SECRET + ' ' + PUBLIC).split()))
