import LowerBounds.Reject.Masked.Proof.Normal
/-! # A test function bounds the mean square of a smoothed function -/
noncomputable section
namespace LowerBounds.Reject.Masked.Tilt
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal InnerProductSpace

variable {α : Type} [Fintype α]

theorem measurable_smooth (ρ : ℝ) {F : Euc α → ℝ≥0∞} (hF : Measurable F) : Measurable (smooth ρ F) :=
  Measurable.lintegral_prod_right' (f := fun p : Euc α × Euc α => F (ρ • p.1 + √(1 - ρ ^ 2) • p.2)) (hF.comp (by fun_prop))

/-- The inequality of Cauchy and Schwarz with a positive weight. -/
theorem sq_le_weighted {X : Type} [MeasurableSpace X] (μ : Measure X) {f k : X → ℝ≥0∞} (hf : Measurable f)
    (hk : Measurable k) (h0 : ∀ x, k x ≠ 0) (h1 : ∀ x, k x ≠ ∞) :
    (∫⁻ x, f x ∂μ) ^ 2 ≤ (∫⁻ x, k x ∂μ) * ∫⁻ x, f x ^ 2 / k x ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f := fun x => k x ^ (1 / 2 : ℝ)) (g := fun x => (f x ^ 2 / k x) ^ (1 / 2 : ℝ)) (by fun_prop) (by fun_prop)
  have e1 : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = a := fun a => by rw [← ENNReal.rpow_mul]; norm_num
  have e2 : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ 2 = a := fun a => by rw [← ENNReal.rpow_natCast]; exact e1 a
  have e3 : ∀ x, ((fun x => k x ^ (1 / 2 : ℝ)) * fun x => (f x ^ 2 / k x) ^ (1 / 2 : ℝ)) x = f x := fun x => by
    rw [Pi.mul_apply, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_div_cancel (h0 x) (h1 x),
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  simp only [e1, e3] at h
  refine (pow_le_pow_left' h 2).trans_eq ?_
  rw [mul_pow, e2, e2]

/-- Smoothing is symmetric. -/
theorem smooth_symm {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) {H G : Euc α → ℝ≥0∞} (hH : Measurable H) (hG : Measurable G) :
    ∫⁻ x, H x * smooth ρ G x ∂normal α = ∫⁻ y, smooth ρ H y * G y ∂normal α := by
  set σ := √(1 - ρ ^ 2) with hσ
  have h : ρ ^ 2 + σ ^ 2 = 1 := by rw [hσ, sq_sqrt (by linarith)]; ring
  have mK : Measurable fun p : Euc α × Euc α => H (ρ • p.1 + σ • p.2) * G p.1 := by fun_prop
  have mJ : Measurable fun p : Euc α × Euc α => H p.1 * G (ρ • p.1 + σ • p.2) := by fun_prop
  have e := (preserving_turn (α := α) h).lintegral_comp mK
  have back : ∀ x y : Euc α, ρ • (ρ • x + σ • y) + σ • (σ • x - ρ • y) = x := fun x y => by
    calc _ = (ρ ^ 2 + σ ^ 2) • x := by module
      _ = x := by rw [h, one_smul]
  simp only [back] at e
  rw [lintegral_prod _ mJ.aemeasurable, lintegral_prod _ mK.aemeasurable] at e
  calc _ = ∫⁻ x, ∫⁻ y, H x * G (ρ • x + σ • y) ∂normal α ∂normal α :=
        lintegral_congr fun x => (lintegral_const_mul _ (by fun_prop)).symm
    _ = _ := e
    _ = _ := lintegral_congr fun x =>
        lintegral_mul_const (μ := normal α) (f := fun y => H (ρ • x + σ • y)) (G x) (by fun_prop)

theorem lintegral_mix (U : Submodule ℝ (Euc α)) {F : Euc α → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, ∫⁻ y, F (mix U x y) ∂normal α ∂normal α = ∫⁻ x, F x ∂normal α := by
  have m1 : Measurable fun p : Euc α × Euc α => F p.1 := hF.comp measurable_fst
  have m2 : Measurable fun p : Euc α × Euc α => F (mix U p.1 p.2) := hF.comp (measurable_mix U)
  have e := (preserving_mix U).lintegral_comp m1
  rw [lintegral_prod _ m2.aemeasurable, lintegral_prod _ m1.aemeasurable] at e
  simpa using e

theorem mix_mix (U : Submodule ℝ (Euc α)) (x y : Euc α) : mix U (mix U x y) (mix U y x) = x := by
  simp [mix, map_sub, Submodule.starProjection_eq_self_iff.2 (U.starProjection_apply_mem _)]

theorem mix_add (U : Submodule ℝ (Euc α)) (ρ σ : ℝ) (g y x w : Euc α) :
    ρ • mix U g y + σ • mix U x w = mix U (ρ • g + σ • x) (ρ • y + σ • w) := by
  simp only [mix, _root_.map_add, map_smul]; module

/-- The smoothed function at a resampled point, in mean square, against a positive function `k`. -/
theorem resampled_le {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) (U : Submodule ℝ (Euc α)) {F k : Euc α → ℝ≥0∞} (hF : Measurable F)
    (hk : Measurable k) (h0 : ∀ x, k x ≠ 0) (h1 : ∀ x, k x ≠ ∞) (g : Euc α) :
    ∫⁻ y, smooth ρ F (mix U g y) ^ 2 ∂normal α ≤
      smooth ρ k g * smooth ρ (fun x => (∫⁻ w, F (mix U x w) ^ 2 ∂normal α) / k x) g := by
  set σ := √(1 - ρ ^ 2) with hσ
  have h : ρ ^ 2 + σ ^ 2 = 1 := by rw [hσ, sq_sqrt (by linarith)]; ring
  have mm := measurable_mix U
  have mf : Measurable fun q : Euc α × Euc α × Euc α =>
      F (mix U (ρ • g + σ • q.2.1) (ρ • q.1 + σ • q.2.2)) ^ 2 / k (ρ • g + σ • q.2.1) := by unfold mix; fun_prop
  have one : ∀ y, smooth ρ F (mix U g y) ^ 2 ≤ smooth ρ k g * ∫⁻ p : Euc α × Euc α,
      F (mix U (ρ • g + σ • p.1) (ρ • y + σ • p.2)) ^ 2 / k (ρ • g + σ • p.1) ∂(normal α).prod (normal α) := fun y => by
    have m1 : Measurable fun p : Euc α × Euc α => F (mix U (ρ • g + σ • p.1) (ρ • y + σ • p.2)) := by unfold mix; fun_prop
    have m2 : Measurable fun p : Euc α × Euc α => k (ρ • g + σ • p.1) := by fun_prop
    have := sq_le_weighted ((normal α).prod (normal α)) m1 m2 (fun _ => h0 _) fun _ => h1 _
    rw [lintegral_prod _ m1.aemeasurable, lintegral_prod _ m2.aemeasurable] at this
    simp only [lintegral_const, measure_univ, mul_one] at this
    refine Eq.trans_le ?_ this
    simp_rw [← mix_add]
    rw [lintegral_mix U (F := fun x => F (ρ • mix U g y + σ • x)) (by fun_prop)]
    rfl
  refine (lintegral_mono one).trans ?_
  rw [lintegral_const_mul _ mf.lintegral_prod_right']
  refine mul_le_mul_right (le_of_eq ?_) _
  rw [lintegral_lintegral_swap mf.aemeasurable, lintegral_prod _ (Measurable.lintegral_prod_left' mf).aemeasurable]
  refine lintegral_congr fun x => ?_
  have m3 : Measurable fun w => F (mix U (ρ • g + σ • x) w) ^ 2 / k (ρ • g + σ • x) := by unfold mix; fun_prop
  have m5 : Measurable fun p : Euc α × Euc α => F (mix U (ρ • g + σ • x) p.1) ^ 2 / k (ρ • g + σ • x) :=
    m3.comp measurable_fst
  have e := (preserving_turn (α := α) h).lintegral_comp m5
  have m4 : Measurable fun p : Euc α × Euc α =>
      F (mix U (ρ • g + σ • x) (ρ • p.1 + σ • p.2)) ^ 2 / k (ρ • g + σ • x) := by unfold mix; fun_prop
  rw [lintegral_prod_symm _ m4.aemeasurable, lintegral_prod _ m5.aemeasurable] at e
  simp only [lintegral_const, measure_univ, mul_one] at e
  refine e.trans ?_
  simp only [div_eq_mul_inv]
  exact lintegral_mul_const (f := fun w => F (mix U (ρ • g + σ • x) w) ^ 2) _ (by unfold mix; fun_prop)

/-- If smoothing `L` times the smoothed `k` gives at most `N k`, then `N` bounds the mean square under the weight `L`. -/
theorem schur {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) (U : Submodule ℝ (Euc α)) {F k L : Euc α → ℝ≥0∞} (hF : Measurable F)
    (hk : Measurable k) (hL : Measurable L) (h0 : ∀ x, k x ≠ 0) (h1 : ∀ x, k x ≠ ∞) {N : ℝ≥0∞}
    (hN : ∀ x, smooth ρ (fun g => L g * smooth ρ k g) x ≤ N * k x) :
    ∫⁻ g, ∫⁻ y, L (mix U g y) * smooth ρ F g ^ 2 ∂normal α ∂normal α ≤ N * ∫⁻ g, F g ^ 2 ∂normal α := by
  have mm := measurable_mix U
  have mS := measurable_smooth ρ hF
  have mk := measurable_smooth ρ hk
  have m1 : Measurable fun p : Euc α × Euc α => L p.1 * smooth ρ F (mix U p.1 p.2) ^ 2 :=
    (hL.comp measurable_fst).mul ((mS.comp mm).pow_const 2)
  have m2 : Measurable fun p : Euc α × Euc α => L (mix U p.1 p.2) * smooth ρ F p.1 ^ 2 :=
    (hL.comp mm).mul ((mS.comp measurable_fst).pow_const 2)
  have e := (preserving_mix U).lintegral_comp m1
  simp only [mix_mix] at e
  rw [lintegral_prod _ m2.aemeasurable, lintegral_prod _ m1.aemeasurable] at e
  set G : Euc α → ℝ≥0∞ := fun x => ∫⁻ w, F (mix U x w) ^ 2 ∂normal α with hG
  have mG : Measurable G := ((hF.comp mm).pow_const 2).lintegral_prod_right'
  calc _ = ∫⁻ g, ∫⁻ y, L g * smooth ρ F (mix U g y) ^ 2 ∂normal α ∂normal α := e
    _ ≤ ∫⁻ g, L g * smooth ρ k g * smooth ρ (fun x => G x / k x) g ∂normal α := lintegral_mono fun g => by
        rw [lintegral_const_mul (f := fun y => smooth ρ F (mix U g y) ^ 2) _
          ((mS.comp (mm.comp measurable_prodMk_left)).pow_const 2), mul_assoc]
        exact mul_le_mul_right (resampled_le hρ U hF hk h0 h1 g) _
    _ = ∫⁻ x, smooth ρ (fun g => L g * smooth ρ k g) x * (G x / k x) ∂normal α :=
        smooth_symm hρ (hL.mul mk) (mG.div hk)
    _ ≤ ∫⁻ x, N * G x ∂normal α := lintegral_mono fun x => by
        refine (mul_le_mul_left (hN x) _).trans_eq ?_
        rw [mul_assoc, ENNReal.mul_div_cancel (h0 x) (h1 x)]
    _ = _ := by rw [lintegral_const_mul _ mG, hG, lintegral_mix U (hF.pow_const 2)]

end LowerBounds.Reject.Masked.Tilt
