import Moulin.IdealSigner.Statement.Number
import Moulin.IdealSigner.Main
import Moulin.IdealSigner.Released.Main
import Moulin.IdealSigner.Strong.Main
/-! The figures of the ideal signer as multiples of one price. -/
noncomputable section
namespace Moulin.IdealSigner.Number
open Common Real

theorem scaled {k K Y e w : ℝ} (k0 : 0 ≤ k) (hK : 1.221 * k + 0.002 ≤ K) (he : e ≤ 1 / 2 ^ 148) (y0 : 0 ≤ Y + e)
    (h : w ≤ k * (Y + e) ^ (0.9978 : ℝ) + 1 / 2 ^ 137) : w ≤ K * max Y (1 / 2 ^ 128) := by
  have a : Y ≤ max Y (1 / 2 ^ 128) := le_max_left _ _
  have b : 1 / 2 ^ 128 ≤ max Y (1 / 2 ^ 128) := le_max_right _ _
  generalize max Y (1 / 2 ^ 128) = δ at *
  have δ0 : 0 < δ := lt_of_lt_of_le (by positivity) b
  have e1 : e ≤ 0.0001 * δ := he.trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left b (by norm_num)))
  have e2 : (1 / 2 ^ 137 : ℝ) ≤ 0.002 * δ := le_trans (by norm_num) (mul_le_mul_of_nonneg_left b (by norm_num))
  have z0 : 0 < 1.0001 * δ := by positivity
  have s1 : (Y + e) ^ (0.9978 : ℝ) ≤ (1.0001 * δ) ^ (0.9978 : ℝ) := rpow_le_rpow y0 (by linarith) (by norm_num)
  have s2 : (1 / 1.22 : ℝ) ≤ (1.0001 * δ) ^ (0.0022 : ℝ) := by
    refine le_trans ?_ (rpow_le_rpow (by positivity) (show (1 / 2 ^ 128 : ℝ) ≤ _ by linarith) (by norm_num))
    have : ((1 / 4 : ℝ) ^ (64 : ℝ)) = 1 / 2 ^ 128 := by
      rw [show (64 : ℝ) = (64 : ℕ) by norm_num, rpow_natCast]; norm_num
    rw [← this, ← rpow_mul (by norm_num)]
    refine le_trans ?_ (rpow_le_rpow_of_exponent_ge (z := 64 * 0.0022) (y := ((7 : ℕ) : ℝ)⁻¹) (by norm_num) (by norm_num) (by norm_num))
    rw [← pow_rpow_inv_natCast (x := 1 / 1.22) (n := 7) (by norm_num) (by norm_num)]
    exact rpow_le_rpow (by positivity) (by norm_num) (by positivity)
  have s3 : (1.0001 * δ) ^ (0.9978 : ℝ) ≤ 1.22 * (1.0001 * δ) := by
    rw [show (0.9978 : ℝ) = 1 - 0.0022 by norm_num, rpow_sub z0, rpow_one]
    exact (div_le_div_of_nonneg_left z0.le (by norm_num) s2).trans_eq (by ring)
  have s4 : k * (Y + e) ^ (0.9978 : ℝ) ≤ k * (1.221 * δ) := mul_le_mul_of_nonneg_left ((s1.trans s3).trans (by linarith)) k0
  have s5 := mul_le_mul_of_nonneg_right hK δ0.le
  linarith

theorem base {Y : ℝ} (h : 0 ≤ Released.late Y) : 0 ≤ Y + 1 / 2 ^ 199 := by
  have : (1 / 2 ^ 198 : ℝ) ≤ 2.545 * (1 / 2 ^ 199) := by norm_num
  unfold Released.late at h
  linarith

theorem priced : Priced := fun C n d h M r hQ hd q => by
  have p : (0 : ℝ) ≤ 1 / 2 ^ 148 := by positivity
  have t := @ENNReal.toReal_nonneg
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨fun A hn hs => ?_, fun A hn hs => ?_⟩
  · obtain ⟨a, b⟩ := in_numbers C A n d h M r hQ hn hs hd q
    obtain ⟨c, e⟩ := Released.in_numbers C A n d h M r hQ hn hs hd q
    exact ⟨⟨scaled (by norm_num) (by norm_num) le_rfl (add_nonneg (add_nonneg t t) p) a,
        scaled (by norm_num) (by norm_num) (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num)))
          (base_positive C _) b⟩,
      scaled (by norm_num) (by norm_num) le_rfl (add_nonneg (add_nonneg t t) p) c,
      scaled (by norm_num) (by norm_num) (by norm_num) (base (Released.base_positive C _)) e⟩
  · obtain ⟨a, b⟩ := Strong.in_numbers C A n d h M r hQ hn hs hd q
    exact ⟨scaled (by norm_num) (by norm_num) le_rfl (add_nonneg (add_nonneg (add_nonneg t t) t) p) a,
      scaled (by norm_num) (by norm_num) (by norm_num) (base (Strong.base_positive C _)) b⟩
end Moulin.IdealSigner.Number
