import Sylvanite.Proof.Math.Live.KeyCoins
import Sylvanite.Proof.Math.Protocol.Instances
/-! The rate at which the secrets of a V192 key pass (K1) and (K2).
Written by tools/gen/live_key.py from params/suites.json. -/
namespace Sylvanite.Live
open Suites Privacy Math.PkCert.Suites

def knobs_V192 : KeyKnobs :=
  ⟨1977971471617, 1672029, 1037, 10356, 1043, 40993, 61573471142, 2545911709069, 1760613748831, 15 / 512, 117 / 1024⟩

theorem knobs_V192_ok : knobs_V192.ok v192 512 64 7 5 0 134 16310000 (333 / 500) = true := by
  decide +kernel

set_option maxRecDepth 4000 in
theorem V192_keyCoins_of {f₂ : ℝ} (h0 : 0 ≤ f₂) (h1 : f₂ ≤ 1)
    (hk : Pr (piPMF fun _ : V192.Blk => suite_V192.Dk)
      (fun k => 30181480 < Neg.nsqV fun b => V192.short (k b)) ≤ ENNReal.ofReal f₂) :
    ENNReal.ofReal ((1 - f₂) * (333 / 500)) ≤
      Pr suite_V192.keyCoins fun c => suite_V192.cert c.wit ∧ c.K2 := by
  have := keyCoins_rate (S := suite_V192) Nizk.keyFits_V192
    (consts_V192.eta_law _ (by decide +kernel)) (K := knobs_V192) nsq_t64.le knobs_V192_ok h0 h1 hk
  rwa [show (((333 / 500 : ℚ)) : ℝ) = 333 / 500 by norm_num] at this

end Sylvanite.Live
