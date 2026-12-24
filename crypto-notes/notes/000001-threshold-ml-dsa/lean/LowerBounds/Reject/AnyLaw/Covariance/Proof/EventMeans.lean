import LowerBounds.Reject.AnyLaw.Covariance.Proof.EventTail
import LowerBounds.Reject.AnyLaw.Covariance.Proof.EventTilt
/-! # The cases along one direction, and the means over the other directions -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Covariance
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace

/-- The chance over the coordinate `t` along the chosen direction, when the rest gives the numbers `η` and `Q`. -/
theorem section_le {A c η Q K k₁ k₂ ν h : ℝ} (hh : 0 < h) (hK : 0 < K) (hk₂ : K < k₂)
    (hν : depth K / (k₂ - K) ≤ ν) (hA : k₂ * h ≤ A) (hc0 : 0 ≤ c) (hc : c ≤ h) (hQ : 0 ≤ Q) :
    (gaussianReal 0 1).real {t | Q + K * η < (t - K) * (A - c * t - 2 * η)} ≤
      (if (k₂ - K) * (h / 2) ≤ η then 1 else 0) + tail K * ((if k₁ * (h / 2) ≤ -η then 1 else 0) +
        min 1 (exp (-(depth K / (A + k₁ * h) * (Q + K * η)))) + exp (-(ν / h * (Q + K * η)))) := by
  have hδ := tail_pos K
  have hL := depth_pos K
  have i1 : (0 : ℝ) ≤ if (k₂ - K) * (h / 2) ≤ η then 1 else 0 := by split_ifs <;> norm_num
  have i2 : (0 : ℝ) ≤ if k₁ * (h / 2) ≤ -η then 1 else 0 := by split_ifs <;> norm_num
  have i3 : 0 ≤ min 1 (exp (-(depth K / (A + k₁ * h) * (Q + K * η)))) := le_min zero_le_one (exp_pos _).le
  have i4 := exp_pos (-(ν / h * (Q + K * η)))
  have hcK : c * K ≤ h * K := mul_le_mul_of_nonneg_right hc hK.le
  set A' := A - c * K - 2 * η with hA'
  rcases le_or_gt A' 0 with h1 | h1
  · rw [if_pos (by nlinarith)]
    exact measureReal_le_one.trans (le_add_of_nonneg_right (by positivity))
  set Q' := Q + K * η with hQ'
  have h2 : (gaussianReal 0 1).real {t | Q' < (t - K) * (A - c * t - 2 * η)} ≤ tail K * exp (-(depth K / A' * Q')) := by
    refine le_trans (measureReal_mono (fun t ht => ?_)) ((tail_le_tangent K (K + Q' / A')).trans_eq ?_)
    · have ht : Q' < (t - K) * (A - c * t - 2 * η) := ht
      have : Q' / A' < t - K := (div_lt_iff₀ h1).2 (by nlinarith [mul_nonneg hc0 (sq_nonneg (t - K))])
      exact (by linarith : K + Q' / A' < t)
    · congr 3; ring
  refine h2.trans (le_add_of_nonneg_of_le i1 (mul_le_mul_of_nonneg_left ?_ hδ.le))
  rcases le_or_gt 0 Q' with h3 | h3
  · have h4 : exp (-(depth K / A' * Q')) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    by_cases h5 : k₁ * (h / 2) ≤ -η
    · rw [if_pos h5]; linarith
    · have h6 : depth K / (A + k₁ * h) ≤ depth K / A' :=
        div_le_div_of_nonneg_left hL.le h1 (by nlinarith [mul_nonneg hc0 hK.le])
      have h7 : exp (-(depth K / A' * Q')) ≤ exp (-(depth K / (A + k₁ * h) * Q')) :=
        exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right h6 h3))
      linarith [le_min h4 h7]
  · have h4 : η < 0 := by nlinarith
    have h5 : depth K / A' ≤ ν / h := by
      refine (div_le_div_of_nonneg_left hL.le (mul_pos (sub_pos.2 hk₂) hh) (by nlinarith)).trans ?_
      rw [← div_div]; gcongr
    have h6 : exp (-(depth K / A' * Q')) ≤ exp (-(ν / h * Q')) := exp_le_exp.2 (by nlinarith)
    linarith

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

theorem inner_tail {m : E} {b c : ℝ} (hm : ‖m‖ ≤ b) (hb : 0 < b) (hc : 0 < c) :
    (stdGaussian E).real {x | c * b ≤ ⟪m, x⟫} ≤ tail c := by
  have hs : MeasurableSet {y : ℝ | c * b ≤ y} := measurableSet_Ici
  refine le_trans (le_of_eq ?_) (scaled_tail (norm_nonneg m) hm hb hc)
  have e := congrArg (fun μ : Measure ℝ => μ.real {y | c * b ≤ y}) (map_inner m)
  rwa [map_measureReal_apply (by fun_prop) hs, map_measureReal_apply (by fun_prop) hs] at e

/-- The projection off a vector `e`. -/
def off (e : E) : E →ₗ[ℝ] E := LinearMap.id - (innerₛₗ ℝ e).smulRight e

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem off_apply (e x : E) : off e x = x - ⟪e, x⟫ • e := by simp [off]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem off_symm (e : E) : (off e).IsSymmetric := fun x y => by
  simp only [off_apply, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm e x]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The form at `off e x + t e`. -/
theorem form_split {H : E →ₗ[ℝ] E} (hS : H.IsSymmetric) {e : E} (x : E) (t : ℝ) :
    ⟪off e x + t • e, H (off e x + t • e)⟫ =
      ⟪off e x, H (off e x)⟫ + 2 * t * ⟪off e (H e), x⟫ + t ^ 2 * ⟪e, H e⟫ := by
  rw [off_symm e (H e) x, map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, ← hS e, real_inner_comm (H e) (off e x)]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The cross term has deviation at most `h / 2`. -/
theorem norm_cross_le {H : E →ₗ[ℝ] E} (hS : H.IsSymmetric) (h0 : ∀ x, 0 ≤ ⟪x, H x⟫) {h : ℝ} (hpos : 0 < h)
    (hh : ∀ x, ⟪x, H x⟫ ≤ h * ‖x‖ ^ 2) {e : E} (he : ‖e‖ = 1) : ‖off e (H e)‖ ≤ h / 2 := by
  have h1 := h0 (H e - h • e)
  have h2 := hh (H e)
  rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_right, ← hS e (H e), real_inner_self_eq_norm_sq] at h1
  have h3 : ‖H e‖ ^ 2 ≤ h * ⟪e, H e⟫ := le_of_mul_le_mul_left (by nlinarith) hpos
  have h4 : ‖off e (H e)‖ ^ 2 = ‖H e‖ ^ 2 - ⟪e, H e⟫ ^ 2 := by
    rw [off_apply, norm_sub_sq_real, norm_smul, he, real_inner_smul_right, real_inner_comm e (H e), mul_one, norm_eq_abs,
      sq_abs]
    ring
  exact abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (⟪e, H e⟫ - h / 2)]) (by positivity) |>.2

/-- Leaving out one direction raises the transform of the form by at most `√(1 + 2 s ⟪e, H e⟫)`. -/
theorem mean_off_le {H : E →ₗ[ℝ] E} (hS : H.IsSymmetric) (h0 : ∀ x, 0 ≤ ⟪x, H x⟫) {e : E} (he : ‖e‖ = 1) {s : ℝ}
    (hs : 0 ≤ s) : ∫ x, exp (-(s * ⟪off e x, H (off e x)⟫)) ∂stdGaussian E ≤
      √(1 + 2 * (s * ⟪e, H e⟫)) * ∫ x, exp (-(s * ⟪x, H x⟫)) ∂stdGaussian E := by
  have hc : Continuous H := H.continuous_of_finiteDimensional
  have ho : Continuous (off e) := (off e).continuous_of_finiteDimensional
  have hp : 0 ≤ s * ⟪e, H e⟫ := mul_nonneg hs (h0 e)
  have hr : 0 < √(1 + 2 * (s * ⟪e, H e⟫)) := by positivity
  have bd : ∀ y : E, ‖exp (-(s * ⟪y, H y⟫))‖ ≤ 1 := fun y => by
    rw [norm_eq_abs, abs_of_pos (exp_pos _)]; exact exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hs (h0 y)))
  have hi : Integrable (fun p : E × ℝ => exp (-(s * ⟪off e p.1 + p.2 • e, H (off e p.1 + p.2 • e)⟫)))
      ((stdGaussian E).prod (gaussianReal 0 1)) :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (ae_of_all _ fun p => bd _)
  have e1 : ∫ x, exp (-(s * ⟪x, H x⟫)) ∂stdGaussian E = ∫ x, ∫ t,
      exp (-(s * ⟪off e x + t • e, H (off e x + t • e)⟫)) ∂gaussianReal 0 1 ∂stdGaussian E := by
    rw [← integral_prod _ hi]
    conv_lhs => rw [← map_split he]
    rw [integral_map (Measurable.aemeasurable (by fun_prop)) (Continuous.aestronglyMeasurable (by fun_prop))]
    simp only [off_apply]
  rw [e1, ← integral_const_mul]
  refine integral_mono (Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (ae_of_all _ fun x => bd _))
    (hi.integral_prod_left.const_mul _) fun x => ?_
  have e2 : ∀ t : ℝ, exp (-(s * ⟪off e x + t • e, H (off e x + t • e)⟫)) = exp (-(s * ⟪off e x, H (off e x)⟫)) *
      exp (-(2 * s * ⟪off e (H e), x⟫) * t - s * ⟪e, H e⟫ * t ^ 2) := fun t => by
    rw [form_split hS, ← exp_add]; congr 1; ring
  simp only [e2]
  rw [integral_const_mul, integral_exp_quadratic _ hp, mul_left_comm, ← mul_assoc (√_), mul_inv_cancel₀ hr.ne', one_mul]
  exact le_mul_of_one_le_right (exp_pos _).le (one_le_exp (by positivity))

/-- The mean of `exp(-s (Q + K η))` over the other directions. -/
theorem mean_le {H : E →ₗ[ℝ] E} (hS : H.IsSymmetric) (h0 : ∀ x, 0 ≤ ⟪x, H x⟫) {h : ℝ} (hpos : 0 < h)
    (hh : ∀ x, ⟪x, H x⟫ ≤ h * ‖x‖ ^ 2) {e : E} (he : ‖e‖ = 1) {s : ℝ} (hs : 0 ≤ s) (K : ℝ) :
    Integrable (fun x => exp (-(s * (⟪off e x, H (off e x)⟫ + K * ⟪off e (H e), x⟫)))) (stdGaussian E) ∧
    ∫ x, exp (-(s * (⟪off e x, H (off e x)⟫ + K * ⟪off e (H e), x⟫))) ∂stdGaussian E ≤
      exp ((K * s * h) ^ 2 / 8) * √(1 + 2 * (s * h)) * ∫ x, exp (-(s * ⟪x, H x⟫)) ∂stdGaussian E := by
  have hc : Continuous H := H.continuous_of_finiteDimensional
  have ho : Continuous (off e) := (off e).continuous_of_finiteDimensional
  set S : E →ₗ[ℝ] E := s • (off e ∘ₗ H ∘ₗ off e)
  have e1 : ∀ x y, ⟪x, S y⟫ = s * ⟪off e x, H (off e y)⟫ := fun x y => by
    simp only [S, LinearMap.smul_apply, LinearMap.comp_apply, real_inner_smul_right, off_symm e x]
  have hSS : S.IsSymmetric := fun x y => by rw [real_inner_comm, e1, e1, ← hS, real_inner_comm]
  have hS0 : ∀ x, 0 ≤ ⟪x, S x⟫ := fun x => (e1 x x).symm ▸ mul_nonneg hs (h0 _)
  have e2 : (fun x => exp (-(s * (⟪off e x, H (off e x)⟫ + K * ⟪off e (H e), x⟫)))) =
      fun x => exp (⟪(-(s * K)) • off e (H e), x⟫ - ⟪x, S x⟫) := funext fun x => by
    rw [e1, real_inner_smul_left]; congr 1; ring
  have hcS : Continuous S := S.continuous_of_finiteDimensional
  rw [e2]
  refine ⟨integrable_exp_form _ (Continuous.measurable (by fun_prop)) hS0, (tilt hSS hS0 _).trans ?_⟩
  simp only [e1]
  rw [mul_assoc]
  have hn := norm_cross_le hS h0 hpos hh he
  have he' : ⟪e, H e⟫ ≤ h := by simpa [he] using hh e
  refine mul_le_mul (exp_le_exp.2 ?_) ((mean_off_le hS h0 he hs).trans ?_) (integral_nonneg fun _ => (exp_pos _).le)
    (exp_pos _).le
  · rw [norm_smul, mul_pow, norm_eq_abs, sq_abs]
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) (sq_nonneg (s * K))]
  · refine mul_le_mul_of_nonneg_right (sqrt_le_sqrt ?_) (integral_nonneg fun _ => (exp_pos _).le)
    nlinarith [mul_le_mul_of_nonneg_left he' hs]

end LowerBounds.Reject.AnyLaw.Covariance
