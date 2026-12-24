import Sylvanite.Proof.Math.Live.KeyCoins
import Sylvanite.Proof.Math.Protocol.Instances
/-! The rate at which the secrets of a B192 key pass (K1) and (K2).
Written by tools/gen/live_key.py from params/suites.json. -/
namespace Sylvanite.Live
open Suites Privacy Math.PkCert.Suites

def knobs_B192 : KeyKnobs :=
  ⟨1977971471617, 1672029, 1035, 10355, 1036, 41381, 98038149672, 2286868453752, 2710766680305, 25 / 1024, 69 / 512⟩

theorem knobs_B192_ok : knobs_B192.ok b192 512 64 7 8 0 127 16350000 (83 / 125) = true := by
  decide +kernel

set_option maxRecDepth 4000 in
theorem B192_keyCoins_of {f₂ : ℝ} (h0 : 0 ≤ f₂) (h1 : f₂ ≤ 1)
    (hk : Pr (piPMF fun _ : B192.Blk => suite_B192.Dk)
      (fun k => 30181480 < Neg.nsqV fun b => B192.short (k b)) ≤ ENNReal.ofReal f₂) :
    ENNReal.ofReal ((1 - f₂) * (83 / 125)) ≤
      Pr suite_B192.keyCoins fun c => suite_B192.cert c.wit ∧ c.K2 := by
  have := keyCoins_rate (S := suite_B192) Nizk.keyFits_B192
    (consts_B192.eta_law _ (by decide +kernel)) (K := knobs_B192) nsq_t64.le knobs_B192_ok h0 h1 hk
  rwa [show (((83 / 125 : ℚ)) : ℝ) = 83 / 125 by norm_num] at this

end Sylvanite.Live
