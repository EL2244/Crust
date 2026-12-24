import Ogive.Proof.Plan.Score
import Common.Tools.Renyi
/-! # Two steps of finite order on one variable -/
noncomputable section
namespace Ogive.Ints
open Common
open scoped ENNReal

theorem triangle : Triangle := fun β p p' p'' a ha => by
  by_cases t : renyi (2 * a) p p' = ⊤
  · have := one_le_renyi (a := 2 * a - 1) (by linarith) p' p''
    rw [t, ENNReal.top_rpow_of_pos (by norm_num), ENNReal.top_mul (ENNReal.rpow_pos_of_nonneg (zero_lt_one.trans_le this) (by norm_num)).ne']
    exact le_top
  have sub := support_subset_of_renyi (by linarith) t
  have h := holder (fun x => p x ^ (2 * a) * p' x ^ (1 - 2 * a)) (fun x => p' x ^ (2 * a - 1) * p'' x ^ (1 - (2 * a - 1)))
    (θ := 1 / 2) (by norm_num) (by norm_num)
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at h
  simp only [renyi_eq_sum]
  refine le_trans (ENNReal.tsum_le_tsum fun x => ?_) h
  by_cases z : p x = 0
  · simp [z, show 0 < a by linarith]
  have z' : p' x ≠ 0 := sub z
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_assoc, ← mul_assoc (p' x ^ _), ← ENNReal.rpow_add _ _ z' (p'.apply_ne_top x),
    show (1 - 2 * a) * (1 / 2) + (2 * a - 1) * (1 / 2) = 0 by ring, ENNReal.rpow_zero, one_mul, show 2 * a * (1 / 2) = a by ring,
    show (1 - (2 * a - 1)) * (1 / 2) = 1 - a by ring]
end Ogive.Ints
