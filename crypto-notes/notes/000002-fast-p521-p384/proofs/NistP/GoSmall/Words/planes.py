#!/usr/bin/env python3
"""planes.py PACKAGE (relative to this directory), after driver.py: writes planes_calls.go, planes.wanted and planes.sizes, for the calls of touch that sum makes.  Not trusted."""
import os, re, sys
os.chdir(os.path.dirname(os.path.realpath(__file__)))
src, L = sys.argv[1], {384: 8, 521: 11}
tables = lambda bits, c, n: [2 ** ((m + 1) * -(-bits // c) // n - m * -(-bits // c) // n - 1) for m in range(n)]
dims = lambda name: [(int(b), int(c), int(n)) for b, a in re.findall(r'"P-(384|521)/%s": +{(.*)},' % name, open(src + '/ecdsa.go').read()) for c, n in [re.findall(r'{(\d+), (\d+)}', a)[0], (-(-int(b) // 6), 1)]]
touches = sorted({(e, c, k) for f, entry in (('ifma', {384: 16, 521: 22}), ('avx2', {384: 16, 521: 20}), ('neon', {384: 16, 521: 18}), ('words', {384: 12}), ('go', {384: 12, 521: 18}))
                  for b, c, n in dims(f) for e in [entry[b]] for k in tables(b, c, n)})
go = '// Written by planes.py. Do not edit.\n\npackage fastp\n\n'
for e, k, n in touches: go += f'func touch_{e}_{k}_{n}(t *[{e * n}]uint64, d *[{k}]uint16) uint64 {{ return touch(t[:], d[:], {e}) }}\n'
open('planes_calls.go', 'w').write(go)
names = ['touch_%d_%d_%d' % t for t in touches]
open('planes.wanted', 'w').write(''.join(f'{n} {n}\n' for n in names))
open('planes.sizes', 'w').write(
    f'/-- Words of an entry, digits, entries of the table. -/\ndef touches : List (Nat × Nat × Nat) := {touches}\n')
