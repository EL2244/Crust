import LowerBounds.Reject.Masked.Statement
/-! # Crude bounds on the normal tail and on the numbers built from it -/
noncomputable section
namespace LowerBounds.Reject.Masked.Witness.Tails
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

/-- The tail holds the strip of width `δ` above `K`, where the density is at least its value at `K + δ`. -/
theorem le_tail {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ) : δ * gaussianPDFReal 0 1 (K + δ) ≤ tail K := by
  have h1 : ENNReal.ofReal (δ * gaussianPDFReal 0 1 (K + δ)) ≤ gaussianReal 0 1 (Ioi K) := by
    rw [gaussianReal_apply _ one_ne_zero]
    refine le_trans ?_ (lintegral_mono_set (Ioc_subset_Ioi_self (a := K + δ) (b := K)))
    refine le_trans (le_of_eq ?_) (setLIntegral_mono' (f := fun _ => ENNReal.ofReal (gaussianPDFReal 0 1 (K + δ)))
      measurableSet_Ioc fun y hy => ENNReal.ofReal_le_ofReal ?_)
    · rw [setLIntegral_const, Real.volume_Ioc, add_sub_cancel_left, mul_comm δ,
        ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    · simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
      have := hy.1; have := hy.2
      nlinarith
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 h1

theorem tail_pos {K : ℝ} (hK : 0 ≤ K) : 0 < tail K :=
  lt_of_lt_of_le (by have := gaussianPDFReal_pos 0 1 (K + 1) one_ne_zero; linarith) (le_tail hK zero_le_one)

/-- The depth is at least the cut. -/
theorem le_depth {K κ : ℝ} (hK : 0 < K) (hκ : 0 < κ) : K ≤ depth K κ := by
  have ht := tail_pos hK.le
  have hb : ∀ y ∈ Ioi K, y ^ (-κ) ≤ K ^ (-κ) := fun y hy => rpow_le_rpow_of_nonpos hK (le_of_lt hy) (by linarith)
  have hp : ∀ y ∈ Ioi K, 0 < y ^ (-κ) := fun y hy => rpow_pos_of_pos (hK.trans hy) _
  have hi : IntegrableOn (fun y : ℝ => y ^ (-κ)) (Ioi K) (gaussianReal 0 1) :=
    Measure.integrableOn_of_bounded (M := K ^ (-κ)) (measure_ne_top _ _) (by fun_prop)
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun y hy => by
        rw [Real.norm_of_nonneg (hp y hy).le]; exact hb y hy))
  have h1 : ∫ y in Ioi K, y ^ (-κ) ∂gaussianReal 0 1 ≤ K ^ (-κ) * tail K := by
    refine (setIntegral_mono_on hi (integrableOn_const (measure_ne_top _ _)) measurableSet_Ioi hb).trans (le_of_eq ?_)
    rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
  have h2 : 0 < ∫ y in Ioi K, y ^ (-κ) ∂gaussianReal 0 1 := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun y hy => (hp y hy).le)) hi]
    refine lt_of_lt_of_le ?_ (measure_mono (s := Ioi K) fun y hy => ⟨(hp y hy).ne', hy⟩)
    exact pos_iff_ne_zero.2 fun h => ht.ne' (by simp [tail, Measure.real, h])
  calc K = (K ^ (-κ)) ^ (-1 / κ) := by
        rw [← rpow_mul hK.le, show -κ * (-1 / κ) = 1 by field_simp, rpow_one]
    _ ≤ _ := rpow_le_rpow_of_nonpos (div_pos h2 ht) ((div_le_iff₀ ht).2 h1) (by rw [neg_div]; simp; positivity)

theorem both_nonneg (K ϱ : ℝ) : 0 ≤ both K ϱ := div_nonneg measureReal_nonneg (sq_nonneg _)

/-- Both exceed the cut no more often than one does. -/
theorem both_le {K : ℝ} (hK : 0 ≤ K) (ϱ : ℝ) : both K ϱ ≤ 1 / tail K := by
  have ht := tail_pos hK
  rw [both, div_le_div_iff₀ (by positivity) ht, one_mul, pow_two (tail K)]
  refine mul_le_mul_of_nonneg_right ?_ ht.le
  refine (measureReal_mono (s₂ := Ioi K ×ˢ univ) (fun p hp => ⟨hp.1, trivial⟩)).trans (le_of_eq ?_)
  rw [measureReal_prod_prod]; simp [tail]

end LowerBounds.Reject.Masked.Witness.Tails
