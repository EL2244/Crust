#!/usr/bin/env python3
"""seeded_scan.py (in the Lake directory): changes one instruction of scan384 or scan521 at a time and runs the checks, compiled; prints those that pass."""
import concurrent.futures as cf, os, re, subprocess, tempfile
d = 'NistP/GoSmall/Asm/'; text = open(d + 'neon.S').read().split('\n')
RUN = """import NistP.GoSmall.Check.ArmScan
import Isa.Text
open Isa NistP.GoSmall.Asm.Arm
#eval show IO Unit from do
  let p := (← Isa.Core.readFiles ["%s"] false (a64 := true)).prog
  IO.println ([("Lgo_scan384", 8), ("Lgo_scan521", 9)].all fun (u, L) => let X := Scanning.find p u L; X.small p && X.indexOk p && X.groupOk p)
"""
def change(l):
    if m := re.search(r'#(0x[0-9a-f]+|\d+)\]?$', l): return l[:m.start(1)] + str(int(m[1], 0) ^ (8 if '[' in l else 1)) + l[m.end(1):]
    if m := re.match(r'(.*v)(\d+)(\.\w+)$', l): return m[1] + str(int(m[2]) ^ 1) + m[3]
    return {'  ret': '  nop'}.get(l) or re.sub(r'x(\d+)', lambda m: 'x%d' % (int(m[1]) ^ 1), l, count=1).replace('b.ne', 'b.eq')
def run(i):
    with tempfile.TemporaryDirectory(dir='.lake') as t:
        open(t + '/x.S', 'w').write('\n'.join(text[:i] + [change(text[i])] * (i < len(text)) + text[i + 1:]))
        open(t + '/r.lean', 'w').write(RUN % (t + '/x.S'))
        return subprocess.run(['lake', 'lean', t + '/r.lean'], capture_output=True, text=True).stdout.strip() == 'true'
lines = [i for u in ('384', '521') for i in range(text.index(f'Lgo_scan{u}:') + 1, text.index('  ret', text.index(f'Lgo_scan{u}:')) + 1) if text[i].startswith('  ') and change(text[i]) != text[i]]
text.append(''); assert run(len(text) - 1)
with cf.ThreadPoolExecutor(int(os.environ.get('J', 8))) as e: passed = [i for i, ok in zip(lines, e.map(run, lines)) if ok]
print(len(lines) - len(passed), 'of', len(lines), 'refused'); [print(i + 1, text[i], '->', change(text[i])) for i in passed]
