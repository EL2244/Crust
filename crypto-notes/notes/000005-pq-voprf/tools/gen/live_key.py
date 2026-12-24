#!/usr/bin/env python3
"""Writes lean/Sylvanite/Proof/Math/Live/KeySuite*.lean from params/suites.json."""
import sys
from put import ROOT, J, put
sys.path.insert(0, str(ROOT / 'params'))
from live_key import key_coins
q = lambda x: f"{x.numerator} / {x.denominator}"
for s in J['suites']:
    n = s['name']; o = key_coins(J, s); k = o['knobs']; r = o['r']; c = n.lower()
    body = '' if r == 0 else f'''
def knobs_{n} : KeyKnobs :=
  ⟨{k['tn']}, {k['t2']}, {k['Y0']}, {k['f0']}, {k['Y1']}, {k['f1']}, {k['X']}, {k['a']}, {k['b']}, {q(k['ut'])}, {q(k['uk'])}⟩

theorem knobs_{n}_ok : knobs_{n}.ok {c} {s['deg']} {s['d']} {s['n']} {s['m']} {s['tau'] - 1} {s['weight']} {s['CL']} ({q(r)}) = true := by
  decide +kernel

set_option maxRecDepth 4000 in
theorem {n}_keyCoins_of {{f₂ : ℝ}} (h0 : 0 ≤ f₂) (h1 : f₂ ≤ 1)
    (hk : Pr (piPMF fun _ : {n}.Blk => suite_{n}.Dk)
      (fun k => {s['pk']['groups'][2]['f2']} < Neg.nsqV fun b => {n}.short (k b)) ≤ ENNReal.ofReal f₂) :
    ENNReal.ofReal ((1 - f₂) * ({q(r)})) ≤
      Pr suite_{n}.keyCoins fun c => suite_{n}.cert c.wit ∧ c.K2 := by
  have := keyCoins_rate (S := suite_{n}) Nizk.keyFits_{n}
    (consts_{n}.eta_law _ (by decide +kernel)) (K := knobs_{n}) nsq_t{s['d']}.le knobs_{n}_ok h0 h1 hk
  rwa [show ((({q(r)} : ℚ)) : ℝ) = {q(r)} by norm_num] at this
'''
    put(body, f'Proof/Math/Live/KeySuite{n}')
