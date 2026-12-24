import LowerBounds.Reject.Discrete.Statement
import Common.Tools.Mean
/-! # The uniform distribution on `[-4, 4]` tilts well

A uniform value on `[-4, 4]` is `a + 3 b` for independent uniform `a, b` on `{-1, 0, 1}`. So its moment generating function
is `m(t) m(3t)` with `m(t) = (1 + 2 cosh t) / 3`, and it is enough to bound the second derivative of `log m`. -/
noncomputable section
namespace LowerBounds.Reject.Discrete
open Real Common

/-- The mean of a uniform value on `{-1, 0, 1}` under the tilt `t`. -/
def triMean (t : ℝ) : ℝ := 2 * sinh t / (1 + 2 * cosh t)

theorem tri_pos (t : ℝ) : 0 < 1 + 2 * cosh t := by have := cosh_pos t; positivity

theorem hasDerivAt_triLog (t : ℝ) : HasDerivAt (fun t => log (1 + 2 * cosh t)) (triMean t) t :=
  (((hasDerivAt_cosh t).const_mul 2).const_add 1).log (tri_pos t).ne'

theorem hasDerivAt_triMean (t : ℝ) : HasDerivAt triMean ((2 * cosh t + 4) / (1 + 2 * cosh t) ^ 2) t := by
  refine HasDerivAt.congr_deriv (((hasDerivAt_sinh t).const_mul 2).div (((hasDerivAt_cosh t).const_mul 2).const_add 1)
    (tri_pos t).ne') ?_
  congr 1; nlinarith [cosh_sq t]

theorem triVar_le (t : ℝ) : (2 * cosh t + 4) / (1 + 2 * cosh t) ^ 2 ≤ 2 / 3 := by
  rw [div_le_div_iff₀ (pow_pos (tri_pos t) 2) (by norm_num)]; nlinarith [one_le_cosh t]

theorem le_triVar (t : ℝ) : 2 / 3 - t ^ 2 / 3 ≤ (2 * cosh t + 4) / (1 + 2 * cosh t) ^ 2 := by
  obtain ⟨y, hy⟩ : ∃ y, cosh t = 1 + y := ⟨cosh t - 1, by ring⟩
  have h0 : 0 ≤ y := by linarith [one_le_cosh t]
  have h1 : 2 * y / (y + 2) ≤ t ^ 2 / 2 := by
    refine (le_log_one_add_of_nonneg h0).trans ?_
    rw [← hy, log_le_iff_le_exp (cosh_pos t)]; exact cosh_le_exp_half_sq t
  have h2 : (18 * y + 8 * y ^ 2) / (3 + 2 * y) ^ 2 ≤ 4 * y / (y + 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [mul_nonneg h0 h0, mul_nonneg h0 (mul_nonneg h0 h0)]
  have h3 : (2 * (1 + y) + 4) / (1 + 2 * (1 + y)) ^ 2 = 2 / 3 - (18 * y + 8 * y ^ 2) / (3 + 2 * y) ^ 2 / 3 := by
    field_simp; ring
  have h4 : 4 * y / (y + 2) = 2 * (2 * y / (y + 2)) := by ring
  rw [hy, h3]; linarith

/-- A function that vanishes at 0 and does not fall has the sign of its argument. -/
theorem mul_nonneg_of_deriv {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) (h0 : f 0 = 0) (h : ∀ t, 0 ≤ f' t) (t : ℝ) :
    0 ≤ t * f t := by
  have hm : Monotone f := monotone_of_deriv_nonneg (fun t => (hf t).differentiableAt) fun t => (hf t).deriv ▸ h t
  rcases le_total 0 t with ht | ht
  · exact mul_nonneg ht (h0 ▸ hm ht)
  · exact mul_nonneg_of_nonpos_of_nonpos ht (h0 ▸ hm ht)

theorem triMean_sign (t : ℝ) : 0 ≤ t * triMean t :=
  mul_nonneg_of_deriv hasDerivAt_triMean (by simp [triMean]) (fun t => by have := cosh_pos t; positivity) t

theorem le_triMean (t : ℝ) : 2 / 3 * t ^ 2 - t ^ 4 / 9 ≤ t * triMean t := by
  have := mul_nonneg_of_deriv (f := fun t => triMean t - (2 / 3 * t - t ^ 3 / 9))
    (f' := fun t => (2 * cosh t + 4) / (1 + 2 * cosh t) ^ 2 - (2 / 3 - t ^ 2 / 3))
    (fun t => HasDerivAt.congr_deriv ((hasDerivAt_triMean t).sub (((hasDerivAt_id t).const_mul (2 / 3)).sub
      ((hasDerivAt_pow 3 t).div_const 9))) (by push_cast; ring)) (by simp [triMean]) (fun t => sub_nonneg.2 (le_triVar t)) t
  nlinarith

theorem triLog_le (t h : ℝ) : log (1 + 2 * cosh (t + h)) ≤ log (1 + 2 * cosh t) + (h * triMean t + h ^ 2 / 3) := by
  have d1 : ∀ h, HasDerivAt (fun h => triMean t + 2 / 3 * h - triMean (t + h))
      (2 / 3 - (2 * cosh (t + h) + 4) / (1 + 2 * cosh (t + h)) ^ 2) h := fun h =>
    HasDerivAt.congr_deriv ((((hasDerivAt_id h).const_mul (2 / 3)).const_add (triMean t)).sub
      ((hasDerivAt_triMean (t + h)).comp_const_add t h)) (by ring)
  have s1 := mul_nonneg_of_deriv d1 (by simp) fun h => sub_nonneg.2 (triVar_le _)
  let f : ℝ → ℝ := fun h => h * triMean t + h ^ 2 / 3 - log (1 + 2 * cosh (t + h))
  have d2 : ∀ h, HasDerivAt f (triMean t + 2 / 3 * h - triMean (t + h)) h := fun h =>
    HasDerivAt.congr_deriv ((((hasDerivAt_id h).mul_const (triMean t)).add ((hasDerivAt_pow 2 h).div_const 3)).sub
      ((hasDerivAt_triLog (t + h)).comp_const_add t h)) (by push_cast; ring)
  have hc : Continuous f := continuous_iff_continuousAt.2 fun h => (d2 h).continuousAt
  have : f 0 ≤ f h := by
    rcases le_total 0 h with hh | hh
    · refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hc.continuousOn
        (fun x _ => (d2 x).differentiableAt.differentiableWithinAt) (fun x hx => ?_) Set.self_mem_Ici hh hh
      rw [interior_Ici] at hx
      rw [(d2 x).deriv]; exact (mul_nonneg_iff_of_pos_left hx).1 (s1 x)
    · refine antitoneOn_of_deriv_nonpos (convex_Iic 0) hc.continuousOn
        (fun x _ => (d2 x).differentiableAt.differentiableWithinAt) (fun x hx => ?_) hh Set.self_mem_Iic hh
      rw [interior_Iic] at hx
      have hx' : x < 0 := hx
      rw [(d2 x).deriv]; by_contra hn; nlinarith [s1 x, mul_pos (neg_pos.2 hx') (not_le.1 hn)]
  simp only [f, add_zero] at this
  linarith

theorem tri_le (t h : ℝ) : 1 + 2 * cosh (t + h) ≤ (1 + 2 * cosh t) * exp (h * triMean t + h ^ 2 / 3) := by
  have := exp_le_exp.2 (triLog_le t h)
  rwa [exp_add, exp_log (tri_pos _), exp_log (tri_pos _)] at this

theorem stock_mgf (t : ℝ) : mean (interval (-4) 8) (fun u => ENNReal.ofReal (exp (t * u))) =
    ENNReal.ofReal ((1 + 2 * cosh t) * (1 + 2 * cosh (3 * t)) / 9) := by
  rw [interval, show ∀ (f : Fin 9 → ℤ) (p : PMF (Fin 9)), f <$> p = p.map f from fun _ _ => rfl, mean_map, mean_unif,
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ => (exp_pos _).le, ENNReal.ofReal_div_of_pos (by norm_num)]
  congr 1
  · congr 1
    have e : ∀ k : ℕ, exp (t * k) = exp t ^ k := fun k => by rw [mul_comm, exp_nat_mul]
    have e' : ∀ k : ℕ, exp (t * ((-4 + (k : ℤ) : ℤ) : ℝ)) = exp t ^ k / exp t ^ 4 := fun k => by
      rw [← e, ← e, ← exp_sub]; congr 1; push_cast; ring
    have e3 : exp (3 * t) = exp t ^ 3 := by rw [← e]; congr 1; push_cast; ring
    simp only [e', Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, cosh_eq, exp_neg, e3]
    have := exp_pos t
    field_simp; ring
  · simp

theorem stockTilt_holds : StockTilt := by
  have h2 : √(20 / 3 : ℝ) ^ 2 = 20 / 3 := sq_sqrt (by norm_num)
  have h4 : √(20 / 3 : ℝ) ^ 4 = 400 / 9 := by rw [show 4 = 2 * 2 from rfl, pow_mul, h2]; norm_num
  refine ⟨fun t => (1 + 2 * cosh t) * (1 + 2 * cosh (3 * t)) / 9, fun t => triMean t + 3 * triMean (3 * t),
    fun t => ⟨by have := tri_pos t; have := tri_pos (3 * t); positivity, stock_mgf t⟩, fun t h => ?_, fun t => ⟨?_, ?_⟩⟩
  · have a := tri_le t h
    have b := tri_le (3 * t) (3 * h)
    have := tri_pos (t + h)
    have := tri_pos t
    calc _ = (1 + 2 * cosh (t + h)) * (1 + 2 * cosh (3 * t + 3 * h)) / 9 := by rw [← mul_add 3]
      _ ≤ (1 + 2 * cosh t) * exp (h * triMean t + h ^ 2 / 3) *
          ((1 + 2 * cosh (3 * t)) * exp (3 * h * triMean (3 * t) + (3 * h) ^ 2 / 3)) / 9 := by
          have := tri_pos (3 * t + 3 * h)
          gcongr
      _ = _ := by
          rw [h2, show h * (triMean t + 3 * triMean (3 * t)) + 20 / 3 * h ^ 2 / 2 =
            h * triMean t + h ^ 2 / 3 + (3 * h * triMean (3 * t) + (3 * h) ^ 2 / 3) by ring, exp_add (_ + _)]
          ring
  · nlinarith [triMean_sign t, triMean_sign (3 * t)]
  · rw [h2, h4]; nlinarith [le_triMean t, le_triMean (3 * t), sq_nonneg (t ^ 2)]

end LowerBounds.Reject.Discrete
