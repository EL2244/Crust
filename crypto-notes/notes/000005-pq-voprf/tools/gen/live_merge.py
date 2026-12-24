#!/usr/bin/env python3
"""Writes lean/Sylvanite/Proof/Math/Live/KeySuites.lean from KeySuite*.lean and LiftSuites.lean, for the suites of params/suites.json."""
import re
from fractions import Fraction as Fr
from put import LEAN, J, put
lift, o = (LEAN / 'Proof/Math/Live/LiftSuites.lean').read_text(), ''
for n in (s['name'] for s in J['suites']):
    r = re.search(r'\(1 - f₂\) \* \((\d+) / (\d+)\)', (LEAN / f'Proof/Math/Live/KeySuite{n}.lean').read_text())
    f = re.search(rf'theorem {n}_group2\b.*?ofReal \((\d+) / 10 \^ 6\)', lift, re.S)
    if not (r and f): continue
    a = int((10**6 - int(f[1])) * Fr(int(r[1]), int(r[2])))
    o += f'''
theorem {n}_keyCoins : (({a} : ℕ) : ℝ≥0∞) / 10 ^ 6 ≤
    Pr suite_{n}.keyCoins fun s => suite_{n}.cert s.wit ∧ s.K2 :=
  (div_le_ofReal (by norm_num)).trans ({n}_keyCoins_of (by norm_num) (by norm_num) {n}_group2)
'''
put(o, "Proof/Math/Live/KeySuites")
