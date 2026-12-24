import LowerBounds.Reject.Hidden.Proof.Core
import LowerBounds.Reject.Hidden.Proof.Defs
/-! # Mixtures of patterns survive noise -/
noncomputable section
namespace LowerBounds.Reject.Hidden
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

theorem mixDeficit_of (h : PatternMean) : MixDeficit := by
  intro d t I _ μ _ P B M s δ δ₁ hP hM h0 h1 d0 d1 e0 e1 hs
  have lo : ∀ i, ENNReal.ofReal (1 - δ₁) ≤ blur (P i).val 1 0 := fun i => (h d (P i) 1 δ₁ 0 e0 e1.le (hs i).2).1
  have hi : ∀ i, blur (P i).val 1 0 ≤ ENNReal.ofReal (1 + δ₁) := fun i => (h d (P i) 1 δ₁ 0 e0 e1.le (hs i).2).2
  have z0 : ∀ i, blur (P i).val 1 0 ≠ 0 := fun i => ((ENNReal.ofReal_pos.2 (by linarith)).trans_le (lo i)).ne'
  have zt : ∀ i, blur (P i).val 1 0 ≠ ⊤ := fun i => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hi i)
  have mc : ∀ (a : ℝ) (c : Space d), Measurable fun p : I × Space d => (P p.1).val (c + a • p.2) := fun a c =>
    hP.comp (f := fun p : I × Space d => (p.1, c + a • p.2)) (by fun_prop)
  have mz : Measurable fun i => blur (P i).val 1 0 := (mc 1 0).lintegral_prod_right'
  have mq : Measurable fun p : I × Space d => (P p.1).val p.2 / blur (P p.1).val 1 0 := hP.div (mz.comp measurable_fst)
  have mm : Measurable (mix μ P) := mq.lintegral_prod_left'
  have swap : ∀ (a : ℝ) (c : Space d), blur (mix μ P) a c = ∫⁻ i, blur (P i).val a c / blur (P i).val 1 0 ∂μ := fun a c => by
    refine (lintegral_lintegral_swap (f := fun n i => (P i).val (c + a • n) / blur (P i).val 1 0)
      (((mc a c).div (mz.comp measurable_fst)).comp measurable_swap).aemeasurable).trans (lintegral_congr fun i => ?_)
    simp only [div_eq_mul_inv]
    exact lintegral_mul_const _ ((mc a c).comp measurable_prodMk_left)
  refine smoothed_holds d t B M s _ _ hM h0 h1 (div_pos (by linarith) (by linarith)) mm ?_ fun c => ?_
  · have := swap 1 0
    simp only [ENNReal.div_self (z0 _) (zt _), lintegral_const, measure_univ, mul_one] at this
    simp only [blur, zero_add, one_smul] at this
    rw [this]; exact ENNReal.one_ne_top
  · rw [swap, ENNReal.ofReal_div_of_pos (by linarith), ← mul_one (_ / _), ← measure_univ (μ := μ), ← lintegral_const]
    exact lintegral_mono fun i => ENNReal.div_le_div (h d (P i) s δ c d0 d1.le (hs i).1).1 (hi i)

theorem mixtures_of (h : MixDeficit) : Mixtures := by
  intro d t I _ μ _ P B M s δ δ₁ ε hP hM h0 h1 d0 d1 e0 e1 hs he f
  have hf : 0 < f := div_pos (by linarith) (by linarith)
  have := (h d t I μ P B M s δ δ₁ hP hM h0 h1 d0 d1 e0 e1 hs).trans he
  rw [← le_div_iff₀' hf]
  refine csInf_le ⟨0, fun _ hx => hx.1⟩ ⟨(div_pos hM hf).le, ?_⟩
  rw [ENNReal.ofReal_div_of_pos hf, ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.2 hf).ne')
    (.inl ENNReal.ofReal_ne_top), mul_comm]
  exact this

end LowerBounds.Reject.Hidden
