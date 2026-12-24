#!/usr/bin/env python3
"""gate.py MODULE.. (from the directory of the Lean package, after a build): fails unless each unit has a theorem ending in _ok that names it, and the theorems
were built from the files as they are.  Axioms are the matter of scripts/basis.py."""
import glob, re, subprocess, sys
here = 'NistP/GoSmall/Asm/'
want = {}
for p in 'ifma', 'avx2', 'slow', 'neon':
    text = open(here + p + '.S').read()
    for u in {u for u in re.findall(r'^Lgo_(\w+):', text, re.M) if not re.search(r'_\d+$|_local$', u)} - set(re.findall(r'FASTP_RODATA go_(\w+)', text)): want[p, u] = []
names = ['fences_ok', 'masks_ok', 'units_met', 'served_met', 'leaf_met', 'division_met', 'division30_met', 'lag_met', 'Jointly.ifma_ran', 'Jointly.avx2_ran', 'Jointly.neon_ran', 'Jointly.scans_ran', 'Refused.refused_all', 'ifma_text', 'avx2_text', 'slow_text', 'slow_met', 'slow_plain', 'neon_text']
found = sorted({(re.findall(r'(?m)^namespace NistP.GoSmall.Asm(.*)', open(f).read())[-1] + '.')[1:] + t for f in glob.glob(here + '*.lean') for t in re.findall(r'^/-- STATUS.*?-/\ntheorem (\S+_ok)\b', open(f).read(), re.M | re.S)} - set(names))
open('.lake/gate.lean', 'w').write(''.join('import %s\n' % m for m in sys.argv[1:]) + '#sources\nopen NistP.GoSmall.Asm\nset_option maxRecDepth 100000\n' + ''.join(
    '#eval IO.println "== %s"\n#check @%s\n' % (t, t) for t in names + found))
out = subprocess.run(['lake', 'env', 'lean', '.lake/gate.lean'], capture_output=True, text=True, check=True).stdout
sources = re.findall(r'SOURCE \S+ (\S+) (\d+) (\d+)', out)
assert set(glob.glob(here + '*.S') + glob.glob(here + '*.fn')) <= {s[0] for s in sources}
for path, size, total in sources:
    b = open(path, 'rb').read()
    assert (len(b), int.from_bytes(b, 'big') % (2 ** 55 - 55)) == (int(size), int(total)), path + ' was not read again'
for t, says in re.findall(r'(?s)== (\S+)\n(.*?)(?=\n== |\Z)', out):
    assert not t.endswith('_text') or re.fullmatch(r'\S+ :\s*\S*Dump\.Holds\s.*\s\S*\b%s\s*' % t[:-5], says, re.S), t
    for p, u in want:
        if t in found and '"Lgo_%s"' % u in says and re.search(r'Loaded\s+env\s+\S*\b%s\b' % p.replace('neon', '(armv8|armFor)'), says): want[p, u].append(t)
assert all(want.values()), [k for k, v in want.items() if not v]
print(len(names + found), 'theorems on', len(want), 'units')
