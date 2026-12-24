import Ml87.Glaze.Moulin.Proof.Engine.KerRows
import Ml87.Glaze.MoulinUnaided.Proof.Shared.Plan
-- A copy of `MoulinUnaided.Proof.Shared.Rows`, cut to what is used here, with no constant changed.
open _root_.Common Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared
open Classical Finset
open scoped ENNReal
open Moulin.Engine.Ker

theorem rows : Rows := fun N cover hc => by
  rw [lawD_eq]
  calc _ ≤ mean (lawOf (portLaw true) (family fun _ : Party N => family fun _ : Fin 32 => row (G := N))) (fun y =>
        ∑ B ∈ cover, ∑ g : Fin 32, if ∑ c ∈ B, (len2 (y c g).1 + len2 (y c g).2) ≤ 4050 ^ 2 then 0 else 1) :=
        mean_mono _ fun y hy => ?_
    _ ≤ ∑ B ∈ cover, ∑ g : Fin 32, 1 / 2 ^ 300 := by
      simp only [mean_sum]
      exact sum_le_sum fun B hB => sum_le_sum fun g _ => long_row _ (hc B hB) g
    _ = #cover / 2 ^ 295 := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [div_eq_mul_inv (#cover : ℝ≥0∞), one_div, show (2 : ℝ≥0∞) ^ 300 = 2 ^ 5 * 2 ^ 295 from pow_add 2 5 295,
        ENNReal.mul_inv (by simp) (by simp), ← mul_assoc (_ : ℝ≥0∞) (2 ^ 5)⁻¹,
        show ((32 : ℕ) : ℝ≥0∞) = 2 ^ 5 by norm_num, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    _ ≤ _ := ENNReal.div_le_div_right (le_mul_of_one_le_left' (by norm_num)) _
  split_ifs with h
  · exact zero_le
  · simp only [mem_support_family] at hy
    simp only [not_forall, not_and] at h
    obtain ⟨B, hB, g, hg⟩ := h fun c g e => in_row (hy c g) e
    refine le_trans ?_ (single_le_sum (fun _ _ => zero_le) hB)
    refine le_trans ?_ (single_le_sum (fun _ _ => zero_le) (mem_univ g))
    rw [if_neg hg]
end MoulinUnaided.Engine.Shared
