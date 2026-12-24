import Common.HintMlwe.Proof.Sides
/-! # One part: the map and the real distribution are within a factor of each other -/
noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real
open scoped ENNReal NNReal MatrixOrder

namespace Common.Gauss.HintBlock

open Common.Gauss.OneHint

/-- The widths of the map meet the premises of the lemma on one hint. -/
lemma widths {pw σ B : ℝ} (hB : 0 < B) (hσ : 2 < σ) (hp : 0 < pw) (h4 : 4 ≤ pw ^ 2 - width pw σ B ^ 2) :
    Widths pw √((σ ^ 2 - 4) / B) (width pw σ B) √(pw ^ 2 - width pw σ B ^ 2) := by
  have hs : 0 < σ ^ 2 - 4 := by nlinarith
  have hx : 0 < (1 / pw ^ 2 + B / (σ ^ 2 - 4))⁻¹ := by positivity
  refine ⟨hp, Real.sqrt_pos.mpr (by positivity), Real.sqrt_pos.mpr hx, Real.sqrt_pos.mpr (by linarith), ?_,
    Real.sq_sqrt (by linarith)⟩
  rw [width, Real.sq_sqrt hx.le, Real.sq_sqrt (by positivity), one_div, inv_inv, one_div_div]

/-- The two costs of rounding stay under the stated factor. -/
lemma cost_le (n M : ℕ) : logBand 2 (Fintype.card (Idx M n)) + logBand 2 (Fintype.card (Fin (n * 256))) ≤
    ((M : ℝ) + 1) * n / (11 * 2 ^ 100) := by
  have h1 := logBand_two_le
  have h2 : (2 : ℝ) ^ (-(100.4 : ℝ)) ≤ 2 ^ (-(100 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h3 : (2 : ℝ) ^ (-(100 : ℝ)) = 1 / 2 ^ 100 := by
    rw [Real.rpow_neg (by norm_num), one_div]
    norm_cast
  unfold logBand at h1 ⊢
  set L := Real.log ((1 + delta 2) / (1 - delta 2))
  have hL : L ≤ 1 / (2816 * 2 ^ 100) := by
    rw [le_div_iff₀ (by positivity)]
    have : (2816 : ℝ) * L ≤ 1 / 2 ^ 100 := by push_cast at h1; linarith
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  simp only [Fintype.card_prod, Fintype.card_fin]
  push_cast
  calc (M : ℝ) * (n * 256) * L + n * 256 * L = ((M + 1) * n * 256) * L := by ring
    _ ≤ ((M + 1) * n * 256) * (1 / (2816 * 2 ^ 100)) := by gcongr
    _ = _ := by ring

end Common.Gauss.HintBlock

namespace Common
open Common.Gauss Common.Gauss.OneHint Common.Gauss.HintBlock

theorem blockBound : Block := by
  intro n M pw σ B o g hB hσ hp h4 hP mapped chi
  have W := widths hB hσ hp h4
  have hs : 0 < σ ^ 2 - 4 := by nlinarith
  have hsg : √((σ ^ 2 - 4) / B) ^ 2 = (σ ^ 2 - 4) / B := Real.sq_sqrt (by positivity)
  have hsm : (2 : ℝ) ≤ √(pw ^ 2 - width pw σ B ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have H := real_near_sim (ι := Fin (n * 256)) (α := 2) (fun _ => W) (by norm_num) fun _ => hsm
  have hm : mapped = _ := mapped_eq W.sm_pos hsg o g
  have hr := realSide_eq (sg := √((σ ^ 2 - 4) / B)) hp.ne' o g ((σ ^ 2 - 4) • (1 - B⁻¹ • (stack n o * (stack n o)ᵀ)))
  have hb := realBlock_eq (pw := pw) (by linarith : σ ≠ 0) o g
  have hi := inner_within hσ hB hsg o hP g
  have hK : ENNReal.ofReal (Real.exp (logBand 2 (Fintype.card (Idx M n)))) *
      ENNReal.ofReal (Real.exp (logBand 2 (Fintype.card (Fin (n * 256))))) ≤ chi := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (cost_le n M))
  have h1 := (mean_mono' (each _ fun _ => gauss pw) fun s => (hi s).1).trans_eq (mean_const_mul _ _ _)
  have h2 := (mean_mono' (each _ fun _ => gauss pw) fun s => (hi s).2).trans_eq (mean_const_mul _ _ _)
  rw [← hb, ← hr] at h1 h2
  have h3 := (lintegral_mono' H.1 (le_refl fun p => Φ o g ((σ ^ 2 - 4) • (1 - B⁻¹ • (stack n o * (stack n o)ᵀ)))
    p.1 p.2)).trans_eq (lintegral_smul_measure _ _)
  have h4' := (lintegral_mono' H.2 (le_refl fun p => Φ o g ((σ ^ 2 - 4) • (1 - B⁻¹ • (stack n o * (stack n o)ᵀ)))
    p.1 p.2)).trans_eq (lintegral_smul_measure _ _)
  rw [← hm, smul_eq_mul] at h3 h4'
  constructor
  · refine h1.trans ((mul_le_mul_right h3 _).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_left hK _
  · refine h4'.trans ((mul_le_mul_right h2 _).trans ?_)
    rw [← mul_assoc, mul_comm (ENNReal.ofReal _) (ENNReal.ofReal _)]
    exact mul_le_mul_left hK _

end Common
