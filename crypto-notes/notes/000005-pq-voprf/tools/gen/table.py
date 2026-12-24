#!/usr/bin/env python3
"""Writes lean/Sylvanite/{Spec,Proof}/Math/Numbers/Table.lean from params/suites.json and the table of bounds in params/bounds.md.
Run it after params/security_table.py. The entries are copied; Lean checks them."""
import re
from fractions import Fraction as Fr
from math import isqrt, log2
from put import ROOT, J, put
S = J['suites']
doc = (ROOT / 'params/bounds.md').read_text()
text = re.search(r'<!-- BEGIN bounds -->\n(.*?)<!-- END bounds -->', doc, re.S)[1]
lo, hi = (round(float(x) * 10) for x in re.search(r'searching nonces takes 2\^([\d.]+) to 2\^([\d.]+) Keccak', doc).groups())
head, *rows = [[c.strip() for c in l.strip('|').split(' | ')] for l in text.splitlines() if l.startswith('| ')]
assert head[1:] == [s['name'] for s in S]
S0, PI = Fr(214308, 100), Fr(3141593, 10**6)
ten = lambda x: round(-float(x) * 10)
q_ = lambda x: f'{x.numerator} / {x.denominator}'
def root_up(x, a, digits):
    "least multiple of 10^-digits whose a-th power is at least x"
    lg = lambda n: log2(n >> max(0, n.bit_length() - 64)) + max(0, n.bit_length() - 64)
    c = int(2 ** ((lg(x.numerator) - lg(x.denominator)) / a) * 10**digits) - 2
    while Fr(c, 10**digits) ** a < x: c += 1
    return Fr(c, 10**digits)
o = ['', f'def repairText : ℕ × ℕ := ({lo}, {hi})\n']
for i, s in enumerate(S):
    n = s['name']; p = s['pk']; cell = lambda r: rows[r][i + 1].split(' / '); W = lambda k: S0 * int(s[k]['W'])
    prj = cell(0); assert prj[0] == prj[1] and ten(prj[0]) % 10 == 0
    v = dict(prj=ten(prj[0]) // 10)
    for r, names in ((1, 'clDeg clSum clQry'), (2, 'epsCl'), (3, 'pkDeg pkBatch pkQry'), (4, 'epsPk'), (5, 'rank'), (7, 'smooth d0 d1'), (8, 'smp')):
        v.update(zip(names.split(), map(ten, cell(r)), strict=True))
    v['entCl'], v['entPk'] = map(int, cell(6)); v['leanAtt'], v['leanSes'] = (-int(x) for x in cell(9))
    v['pmax'] = 'none' if cell(10) == ['-'] else 'some %d' % ten(cell(10)[0]); v['ratio'] = round(float(cell(11)[0]) * 1000)
    loss, a = cell(12)[0].split(', '); v['loss'] = round(float(loss) * 100); v['order'] = a = int(a)
    bud = Fr(4 ** s['kappa_beta']) / W('lad_beta') + int(s['sigma1_sq']) / W('lad_r') + int(s['sigma2']) ** 2 / W('lad_w') + int(s['u1']) ** 2 / W('lad_y1') + int(s['u2']) ** 2 / W('lad_y2')
    y = Fr(int(Fr(3141592, 10**6) / bud * 10**7), 10**7)
    k, sg, F = p['jg'], S0 * int(p['lad_g']['W']), sum(int(g['f2']) for g in p['groups'])
    x = lambda a: PI * a * (a - 1) / sg * F
    c = root_up(Fr(4 ** s["lam"]) / (1 - x(a)) ** k, 2 * a, 6)
    o.append(f'def shown_{n} : Shown where\n' + ''.join(f'  {a} := {b}\n' for a, b in v.items()))
    o.append(f'''def inputs_{n} : Inputs := ⟨{s['client']['a']}, {p['a']}⟩

theorem table_{n} : Holds consts_{n} cl_{n} keyCfg_{n} c{n} inputs_{n} shown_{n} :=
  holds_of_checks (k := ⟨{q_(y)}, {isqrt(int(W('lad_beta')))}, {q_(c)}⟩)
    (by constructor <;> decide +kernel) ⟨fits_{n}, matches_{n}⟩
    ⟨sound_{n}_xi, sound_{n}_w, sound_{n}_guard⟩

theorem tableLean_{n} : (∃ ε₁ ε₂, ε₁ + ε₂ ≤ 1 / 2 ^ shown_{n}.leanAtt ∧
      suite_{n}.ViewHides (cl_{n}_ok.sim (H := consts_{n}.hashes)) c{n}.Good ε₁ ∧
      suite_{n}.ShortWhp ε₂) ∧
    Simulated suite_{n} (cl_{n}_ok.sim (H := consts_{n}.hashes)) c{n}.Good shown_{n}.leanSes :=
  ⟨privacy_{n}, SuiteId.{n}.simulated⟩

theorem repair_{n} : Repair (2 ^ cl_{n}.logN) cl_{n}.l (cl_{n}.k + cl_{n}.l) cl_{n}.g repairText.1 repairText.2 ∧
    Repair (2 ^ keyCfg_{n}.logD) keyCfg_{n}.l keyCfg_{n}.dq keyCfg_{n}.g repairText.1 repairText.2 := by
  rw [Repair, Repair, Nat.choose_eq_fast_choose]; decide +kernel
''')
    if s['mode']: o.append(f'theorem pMax_{n} : suite_{n}.SelSound (pMax consts_{n}) :=\n  selSound_pMax _ (by decide +kernel) (by decide +kernel) fun _ a b => ({n}_fold a b).le\n')
o.append('/-- The analysis thresholds. -/\ndef inputsText : List (String × List String) :=\n  [%s]\n' % ', '.join('("%s", inputs_%s.text)' % (s['name'], s['name']) for s in S))
o.append('/-- Control: the check refuses an entry that is 0.2 bit too good. -/\nexample : le2 (d0N c%s) (shown_%s.d0 + 2) = false := by\n  decide +kernel\n' % ((S[0]['name'],) * 2))
o.append('/-- The table, row by row. -/\ndef tableText : List (String × List String) :=\n  render [%s]\n' % ', '.join('shown_' + s['name'] for s in S))
put('\n'.join(o), ("Spec/Math/Numbers/Table", r"shown_|inputs_"), "Proof/Math/Numbers/Table")
