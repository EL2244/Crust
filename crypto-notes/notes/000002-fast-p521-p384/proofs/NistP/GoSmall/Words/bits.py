#!/usr/bin/env python3
"""bits.py, after driver.py: writes bits.jobs and BitsShapes.lean from driver.go.  Not trusted, but for the list of shapes, which the statement names."""
import os, re
os.chdir(os.path.dirname(os.path.realpath(__file__)))
t = open('driver.go').read()
jobs = [f'{f} {f} ' + ('i o' if f.startswith('fill') else 'o i') for f in re.findall(r'^func ((?:setBytes|fillBytes|leftmost|digits_)\w+)\(', t, re.M)]
jobs += ['halve halve x', 'xorInner xorInner o i', 'xorOuter xorOuter o i']
open('bits.jobs', 'w').write('\n'.join(jobs) + '\n')
shapes = re.findall(r'^var (\w+) = shape{columns: (\d+), teeth: (\d+), count: (\d+)', t, re.M)
open('BitsShapes.lean', 'w').write('-- Written by bits.py. Do not edit.\nimport NistP.GoSmall.Check.Model\nnamespace NistP.GoSmall.Words.Bits\n\n'
    '/-- The shapes of driver.go. -/\ndef shapes : List (String × Shape) := [' + ', '.join(f'("{n}", ⟨{c}, {k}, {m}, 0, 0⟩)' for n, c, k, m in shapes) + ']\n\nend NistP.GoSmall.Words.Bits\n')
