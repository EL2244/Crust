import Sylvanite.Proof.Math.Live.KeyCoins
import Sylvanite.Proof.Math.Protocol.Instances
/-! The rate at which the secrets of a P192T key pass (K1) and (K2).
Written by tools/gen/live_key.py from params/suites.json. -/
namespace Sylvanite.Live
open Suites Privacy Math.PkCert.Suites

def knobs_P192T : KeyKnobs :=
  ⟨89567584, 41, 1050, 10199, 1119, 36445, 401472, 16390660, 10971480, 47 / 512, 21 / 128⟩

theorem knobs_P192T_ok : knobs_P192T.ok p192t 256 256 9 1 1 73 34770 (333 / 500) = true := by
  decide +kernel

set_option maxRecDepth 4000 in
theorem P192T_keyCoins_of {f₂ : ℝ} (h0 : 0 ≤ f₂) (h1 : f₂ ≤ 1)
    (hk : Pr (piPMF fun _ : P192T.Blk => suite_P192T.Dk)
      (fun k => 1957 < Neg.nsqV fun b => P192T.short (k b)) ≤ ENNReal.ofReal f₂) :
    ENNReal.ofReal ((1 - f₂) * (333 / 500)) ≤
      Pr suite_P192T.keyCoins fun c => suite_P192T.cert c.wit ∧ c.K2 := by
  have := keyCoins_rate (S := suite_P192T) Nizk.keyFits_P192T
    (consts_P192T.eta_law _ (by decide +kernel)) (K := knobs_P192T) nsq_t256.le knobs_P192T_ok h0 h1 hk
  rwa [show (((333 / 500 : ℚ)) : ℝ) = 333 / 500 by norm_num] at this

end Sylvanite.Live
