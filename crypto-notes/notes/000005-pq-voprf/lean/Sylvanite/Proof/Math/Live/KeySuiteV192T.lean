import Sylvanite.Proof.Math.Live.KeyCoins
import Sylvanite.Proof.Math.Protocol.Instances
/-! The rate at which the secrets of a V192T key pass (K1) and (K2).
Written by tools/gen/live_key.py from params/suites.json. -/
namespace Sylvanite.Live
open Suites Privacy Math.PkCert.Suites

def knobs_V192T : KeyKnobs :=
  ⟨1977971471617, 1672029, 1033, 10436, 1037, 41113, 122248059494, 3275826694494, 3336680080438, 11 / 512, 125 / 1024⟩

theorem knobs_V192T_ok : knobs_V192T.ok v192t 512 64 7 5 1 152 19210000 (663 / 1000) = true := by
  decide +kernel

set_option maxRecDepth 4000 in
theorem V192T_keyCoins_of {f₂ : ℝ} (h0 : 0 ≤ f₂) (h1 : f₂ ≤ 1)
    (hk : Pr (piPMF fun _ : V192T.Blk => suite_V192T.Dk)
      (fun k => 60362960 < Neg.nsqV fun b => V192T.short (k b)) ≤ ENNReal.ofReal f₂) :
    ENNReal.ofReal ((1 - f₂) * (663 / 1000)) ≤
      Pr suite_V192T.keyCoins fun c => suite_V192T.cert c.wit ∧ c.K2 := by
  have := keyCoins_rate (S := suite_V192T) Nizk.keyFits_V192T
    (consts_V192T.eta_law _ (by decide +kernel)) (K := knobs_V192T) nsq_t64.le knobs_V192T_ok h0 h1 hk
  rwa [show (((663 / 1000 : ℚ)) : ℝ) = 663 / 1000 by norm_num] at this

end Sylvanite.Live
