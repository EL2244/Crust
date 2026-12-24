import LowerBounds.Reject.Rests.Proof.Defs
import LowerBounds.Reject.Masked.Proof.EarlyFixed
/-! # The function `u` as a mixture, and its convexity -/
noncomputable section
namespace LowerBounds.Reject.Rests.Point
open MeasureTheory ProbabilityTheory Real Finset
open LowerBounds.Reject.Masked LowerBounds.Reject.Masked.Early
open scoped ENNReal NNReal InnerProductSpace

/-- A half space under a shifted normal. -/
theorem shifted {α : Type} [Fintype α] {ν : Euc α} (hν : ‖ν‖ ^ 2 = 1) (v : Euc α) (K : ℝ) :
    ∫⁻ z in {z | K < ⟪ν, z⟫_ℝ}, ENNReal.ofReal (exp (⟪v, z⟫_ℝ - ‖v‖ ^ 2 / 2)) ∂normal α =
      ENNReal.ofReal (tail (K - ⟪ν, v⟫_ℝ)) := by
  have hS : ∀ t : ℝ, MeasurableSet {z : Euc α | t < ⟪ν, z⟫_ℝ} := fun t => measurableSet_lt measurable_const (by fun_prop)
  have e := lintegral_shift v (F := {z : Euc α | K < ⟪ν, z⟫_ℝ}.indicator 1) (measurable_one.indicator (hS K))
  have c := chance_eq one_pos hν (K - ⟪ν, v⟫_ℝ)
  rw [sqrt_one, div_one] at c
  rw [← c, ofReal_measureReal, ← lintegral_indicator_one (hS _), ← lintegral_indicator (hS K)]
  refine Eq.trans (lintegral_congr fun z => ?_) (e.symm.trans (lintegral_congr fun z => ?_))
  · by_cases h : K < ⟪ν, z⟫_ℝ <;> simp [Set.indicator, h]
  · simp [Set.indicator, inner_add_right, sub_lt_iff_lt_add]

theorem above_nonneg (K b : ℝ) : 0 ≤ above K b := div_nonneg (mul_nonneg (exp_pos _).le (tail_pos _).le) (tail_pos _).le

theorem keep_nonneg (K χ : ℝ) : 0 ≤ keep K χ := mul_nonneg (sq_nonneg _) (exp_pos _).le

theorem keep_eq (K χ : ℝ) : keep K χ = exp (-χ ^ 2 / 4) * (tail (K + χ / 2) / tail K) ^ 2 := by
  rw [keep, above, mul_div_assoc, mul_pow, mul_right_comm, ← exp_nat_mul, ← exp_add]
  congr 2; push_cast; ring

theorem keep_le_one {K χ : ℝ} (h : 0 ≤ χ) : keep K χ ≤ 1 := by
  rw [keep_eq]
  refine mul_le_one₀ (exp_le_one_iff.2 (by linarith [sq_nonneg χ])) (sq_nonneg _) (pow_le_one₀
    (div_nonneg (tail_pos _).le (tail_pos _).le) ((div_le_one (tail_pos K)).2 ?_))
  exact measureReal_mono (Set.Ioi_subset_Ioi (by linarith))

theorem measurable_keep (K : ℝ) : Measurable (keep K) := by
  rw [funext (keep_eq K)]
  exact (by fun_prop : Measurable fun χ : ℝ => exp (-χ ^ 2 / 4)).mul
    (((measurable_tail.comp (by fun_prop : Measurable fun χ : ℝ => K + χ / 2)).div_const _).pow_const 2)

/-- The standard normal above `K`, with its mass. -/
def upper (K : ℝ) : Measure ℝ := (gaussianReal 0 1).restrict (Set.Ioi K)

instance (K : ℝ) : IsFiniteMeasure (upper K) := by unfold upper; infer_instance

theorem upper_exp (K b : ℝ) :
    ∫⁻ y, ENNReal.ofReal (exp (-(b * y))) ∂upper K = ENNReal.ofReal (exp (b ^ 2 / 2) * tail (K + b)) := by
  set e : Euc Unit := EuclideanSpace.single () 1
  have he : ‖e‖ ^ 2 = 1 := by simp [e]
  have m := map_inner e
  rw [he, Real.toNNReal_one] at m
  have h := shifted he (-b • e) K
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, mul_pow, he] at h
  simp only [real_inner_smul_left, Real.norm_eq_abs, sq_abs, mul_one, sub_neg_eq_add] at h
  rw [upper, ← m, setLIntegral_map measurableSet_Ioi (by fun_prop) (by fun_prop), ENNReal.ofReal_mul (exp_pos _).le, ← h,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
  congr 2; ring

/-- The function `u` as a mixture over two normals above `K`. -/
theorem keep_mix (K χ : ℝ) : ENNReal.ofReal (keep K χ) = ENNReal.ofReal (1 / tail K ^ 2) *
    ∫⁻ p, ENNReal.ofReal (exp (-((p.1 + p.2) / 2 * χ) - χ ^ 2 / 2)) ∂(upper K).prod (upper K) := by
  have e : ∀ p : ℝ × ℝ, ENNReal.ofReal (exp (-((p.1 + p.2) / 2 * χ) - χ ^ 2 / 2)) = ENNReal.ofReal (exp (-χ ^ 2 / 2)) *
      (ENNReal.ofReal (exp (-(χ / 2 * p.1))) * ENNReal.ofReal (exp (-(χ / 2 * p.2)))) := fun p => by
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← exp_add]
    congr 2; ring
  have m : Measurable fun y : ℝ => ENNReal.ofReal (exp (-(χ / 2 * y))) := by fun_prop
  have h0 : 0 ≤ exp ((χ / 2) ^ 2 / 2) * tail (K + χ / 2) := mul_nonneg (exp_pos _).le (tail_pos _).le
  simp only [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_prod_mul m.aemeasurable m.aemeasurable, upper_exp,
    ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), keep, above]
  congr 1; ring

theorem ae_upper (K : ℝ) : ∀ᵐ p ∂(upper K).prod (upper K), K < p.1 ∧ K < p.2 := by
  have h : ∀ᵐ y ∂upper K, K < y := ae_restrict_mem measurableSet_Ioi
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h, Measure.quasiMeasurePreserving_snd.ae h] with p a b using ⟨a, b⟩

theorem convex_one {a : ℝ} (ha : 1 ≤ a) : ConvexOn ℝ (Set.Ici 0) fun x : ℝ => exp (-(a * x) - x ^ 2 / 2) := by
  have d : ∀ x : ℝ, HasDerivAt (fun x : ℝ => exp (-(a * x) - x ^ 2 / 2)) (-(a + x) * exp (-(a * x) - x ^ 2 / 2)) x := fun x =>
    ((((hasDerivAt_id' x).const_mul a).neg.sub ((hasDerivAt_pow 2 x).div_const 2)).exp).congr_deriv (by
      simp only [Pi.sub_apply, Pi.neg_apply]; push_cast; ring)
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 0) (f'' := fun x => ((a + x) ^ 2 - 1) * exp (-(a * x) - x ^ 2 / 2))
    (by fun_prop) (fun x _ => (d x).hasDerivWithinAt) (fun x _ => HasDerivAt.hasDerivWithinAt ?_) fun x hx => ?_
  · exact ((((hasDerivAt_id' x).const_add a).neg).mul (d x)).congr_deriv (by simp only [Pi.neg_apply]; ring)
  · have : 0 ≤ x := (interior_subset hx : x ∈ Set.Ici 0)
    exact mul_nonneg (by nlinarith) (exp_pos _).le

/-- Jensen's inequality for `u`. -/
theorem keep_sum {T : ℕ} {K : ℝ} (hK : 1 ≤ K) {w t : Fin T → ℝ} (hw : ∀ h, 0 ≤ w h) (h1 : ∑ h, w h = 1) (ht : ∀ h, 0 ≤ t h) :
    ENNReal.ofReal (keep K (∑ h, w h * t h)) ≤ ∑ h, ENNReal.ofReal (w h) * ENNReal.ofReal (keep K (t h)) := by
  simp only [keep_mix, mul_left_comm _ (ENNReal.ofReal (1 / tail K ^ 2)), ← mul_sum]
  refine mul_le_mul_right ?_ _
  simp only [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [← lintegral_finsetSum _ fun h _ => by fun_prop]
  refine lintegral_mono_ae ((ae_upper K).mono fun p hp => ?_)
  simp only [← ENNReal.ofReal_mul (hw _)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun h _ => mul_nonneg (hw h) (exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal ((convex_one (a := (p.1 + p.2) / 2) (by linarith [hp.1, hp.2])).map_sum_le
    (fun h _ => hw h) h1 fun h _ => ht h)

end LowerBounds.Reject.Rests.Point
