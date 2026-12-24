import LowerBounds.Reject.AnyLaw.Covariance.Statement
import LowerBounds.Reject.Gauss.Proof.Tail
/-! # The tail of a standard normal lies under its tangent in logarithms -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Covariance
open MeasureTheory ProbabilityTheory Real Set
open LowerBounds.Reject.Gauss (phi phi_pos hasDerivAt_phi tail_one)
open scoped ENNReal NNReal

theorem tail_nonneg (t : ℝ) : 0 ≤ tail t := measureReal_nonneg

theorem tail_le_one (t : ℝ) : tail t ≤ 1 := measureReal_le_one

theorem tail_pos (t : ℝ) : 0 < tail t := by
  refine ENNReal.toReal_pos (fun h => ?_) (measure_ne_top _ _)
  have := gaussianReal_absolutelyContinuous' 0 one_ne_zero h
  simp at this

theorem tail_anti {s t : ℝ} (h : s ≤ t) : tail t ≤ tail s := measureReal_mono (Ioi_subset_Ioi h)

theorem depth_pos (K : ℝ) : 0 < depth K := div_pos (phi_pos K) (tail_pos K)

theorem continuous_phi : Continuous phi := continuous_iff_continuousAt.2 fun y => (hasDerivAt_phi y).continuousAt

theorem tail_eq_integral (t : ℝ) : tail t = ∫ y in Ioi t, phi y := by
  rw [tail, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg fun y => gaussianPDFReal_nonneg _ _ _)]
  rfl

theorem hasDerivAt_tail (t : ℝ) : HasDerivAt tail (-phi t) t := by
  have hi : Integrable phi := integrable_gaussianPDFReal 0 1
  have e : tail = fun s => tail 0 - ∫ y in (0 : ℝ)..s, phi y := funext fun s => by
    rw [tail_eq_integral, tail_eq_integral, ← intervalIntegral.integral_Ioi_sub_Ioi' hi.integrableOn hi.integrableOn]
    ring
  rw [e]
  exact (continuous_phi.integral_hasStrictDerivAt 0 t).hasDerivAt.const_sub _

theorem mul_tail_le (t : ℝ) : t * tail t ≤ phi t := by
  rcases le_or_gt t 0 with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg h (tail_nonneg t)).trans (phi_pos t).le
  have h1 : ENNReal.ofReal t * gaussianReal 0 1 (Ioi t) ≤ ENNReal.ofReal (phi t) := by
    rw [← tail_one t h, ← setLIntegral_const]
    exact setLIntegral_mono' measurableSet_Ioi fun y hy => ENNReal.ofReal_le_ofReal (le_of_lt hy)
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal h.le, ENNReal.toReal_ofReal (phi_pos t).le] at h2

theorem le_depth (t : ℝ) : t ≤ depth t := (le_div_iff₀ (tail_pos t)).2 (mul_tail_le t)

theorem depth_mono : Monotone depth := by
  have hd : ∀ t, HasDerivAt depth ((-t * phi t * tail t - phi t * -phi t) / tail t ^ 2) t := fun t =>
    (hasDerivAt_phi t).div (hasDerivAt_tail t) (tail_pos t).ne'
  refine monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt) fun t => ?_
  rw [(hd t).deriv]
  refine div_nonneg ?_ (sq_nonneg _)
  nlinarith [mul_tail_le t, phi_pos t]

/-- The logarithm of the tail is concave, so it lies under its tangent at `K`. -/
theorem tail_le_tangent (K t : ℝ) : tail t ≤ tail K * exp (-(depth K * (t - K))) := by
  have hd : ∀ s, HasDerivAt (fun s => log (tail s)) (-depth s) s := fun s => by
    have := (hasDerivAt_tail s).log (tail_pos s).ne'
    exact HasDerivAt.congr_deriv this (by rw [neg_div]; rfl)
  have hc : ∀ a b : ℝ, ContinuousOn (fun s => log (tail s)) (Icc a b) := fun a b s _ =>
    (hd s).continuousAt.continuousWithinAt
  have key : log (tail t) ≤ log (tail K) - depth K * (t - K) := by
    rcases lt_trichotomy t K with h | rfl | h
    · obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope _ _ h (hc t K) fun s _ => hd s
      rw [eq_div_iff (sub_pos.2 h).ne'] at hc2
      nlinarith [depth_mono hc1.2.le]
    · simp
    · obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope _ _ h (hc K t) fun s _ => hd s
      rw [eq_div_iff (sub_pos.2 h).ne'] at hc2
      nlinarith [depth_mono hc1.1.le]
  rw [← exp_log (tail_pos t), ← exp_log (tail_pos K), ← exp_add]
  exact exp_le_exp.2 (by linarith)

/-- A centred normal of deviation at most `b` reaches `c b` with chance at most `tail c`. -/
theorem scaled_tail {s b c : ℝ} (hs : 0 ≤ s) (hsb : s ≤ b) (hb : 0 < b) (hc : 0 < c) :
    (gaussianReal 0 1).real {y | c * b ≤ s * y} ≤ tail c := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [tail, measureReal_congr Ioi_ae_eq_Ici]
  refine measureReal_mono fun y hy => ?_
  have hy : c * b ≤ s * y := hy
  by_contra h
  have h : y < c := not_le.1 h
  rcases le_total y 0 with h0 | h0
  · nlinarith [mul_pos hc hb, mul_nonneg hs (neg_nonneg.2 h0)]
  · nlinarith [mul_le_mul_of_nonneg_right hsb h0]

end LowerBounds.Reject.AnyLaw.Covariance
