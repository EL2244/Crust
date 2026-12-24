import LowerBounds.Reject.Gauss.Statement
/-! # The Hellinger error lies below the other measures of error

With `t = F / G`, the integrand of order `a` is `F (t^(a-1) - 1) / (a - 1) - F + G`. The quotient is the slope of a chord of
the convex map `s ↦ t^s` from `s = 0`, so it does not fall as `a` grows, and at `a = 1/2` the integrand is Hellinger's. -/
noncomputable section
namespace LowerBounds.Reject.Gauss
open Real Set

theorem hell_eq {F G : ℝ} (hF : 0 ≤ F) (hG : 0 ≤ G) : hell F G = F + G - 2 * (√F * √G) := by
  unfold hell; nlinarith [sq_sqrt hF, sq_sqrt hG]

theorem chord_mono (L : ℝ) {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) (h : s ≤ t) :
    (exp (L * s) - 1) / s ≤ (exp (L * t) - 1) / t := by
  have hc : ConvexOn ℝ univ fun s => exp (L * s) := convexOn_exp.comp_linearMap (LinearMap.mulLeft ℝ L)
  simpa using hc.secant_mono (a := 0) (mem_univ _) (mem_univ s) (mem_univ t) hs ht h

theorem errorOrders_holds : ErrorOrders := by
  intro F G hF hG
  have half : 0 < F → 0 < G → hell F G = F * ((exp (log (F / G) * -(1 / 2)) - 1) / -(1 / 2)) - F + G := fun hF' hG' => by
    have e : F * exp (log (F / G) * -(1 / 2)) = √F * √G := by
      rw [← rpow_def_of_pos (div_pos hF' hG'), rpow_neg (div_pos hF' hG').le, ← sqrt_eq_rpow, sqrt_div hF,
        inv_div, mul_div_assoc', mul_comm, mul_div_assoc, div_sqrt, mul_comm]
    rw [hell_eq hF hG, ← e]; ring
  refine ⟨?_, fun hG' => ?_, fun a ha ha1 hGa => ?_⟩
  · rw [show F - G = (√F - √G) * (√F + √G) by nlinarith [sq_sqrt hF, sq_sqrt hG], abs_mul, hell, ← sq_abs, sq]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_of_nonneg (add_nonneg (sqrt_nonneg F) (sqrt_nonneg G)), abs_le]
    constructor <;> linarith [sqrt_nonneg F, sqrt_nonneg G]
  · rcases hF.eq_or_lt with rfl | hF'
    · simp [hell, sq_sqrt hG]
    rw [half hF' hG']
    have := add_one_le_exp (log (F / G) * -(1 / 2))
    have h2 : (exp (log (F / G) * -(1 / 2)) - 1) / -(1 / 2) ≤ log (F / G) := by
      rw [div_le_iff_of_neg (by norm_num)]; linarith
    gcongr
  have ha0 : a ≠ 0 := (show 0 < a by linarith).ne'
  have ha' : a - 1 ≠ 0 := sub_ne_zero.2 ha1
  rcases hF.eq_or_lt with rfl | hF'
  · rw [renyiTerm, zero_rpow ha0]; simp [hell, sq_sqrt hG, ha']
  rcases hG.eq_or_lt with rfl | hG'
  · have h1 : a < 1 := hGa.resolve_left (lt_irrefl 0)
    rw [renyiTerm, zero_rpow (sub_pos.2 h1).ne', le_div_iff_of_neg (sub_neg.2 h1)]
    simp only [hell, sqrt_zero, sub_zero, sq_sqrt hF]
    nlinarith
  have e : F ^ a * G ^ (1 - a) = F * exp (log (F / G) * (a - 1)) := by
    rw [← rpow_def_of_pos (div_pos hF' hG'), div_rpow hF hG, rpow_sub_one hF'.ne', ← neg_sub a 1, rpow_neg hG]
    field_simp
  have := chord_mono (log (F / G)) (s := -(1 / 2)) (by norm_num) ha' (by linarith)
  rw [half hF' hG', renyiTerm, e]
  calc _ ≤ F * ((exp (log (F / G) * (a - 1)) - 1) / (a - 1)) - F + G := by gcongr
    _ = _ := by field_simp; ring

end LowerBounds.Reject.Gauss
