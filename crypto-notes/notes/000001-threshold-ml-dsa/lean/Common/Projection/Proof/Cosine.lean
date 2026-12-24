import Common.Projection.Proof.Centred

/-! # For the case s >= 2: cos t <= exp(-t^2/2) on [0, pi/2], and (cos^2 t)^s <= sum_k exp(-s (t + k pi)^2) for every t
and s >= 0. -/

open scoped BigOperators Real

namespace Common.Projection

lemma cos_le_exp_half {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ π / 2) : Real.cos t ≤ Real.exp (-(t ^ 2 / 2)) := by
  set h : ℝ → ℝ := fun x => Real.cos x * Real.exp (x ^ 2 / 2) with hh
  have hd : ∀ x, HasDerivAt h (Real.exp (x ^ 2 / 2) * (x * Real.cos x - Real.sin x)) x := by
    intro x
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (t ^ 2 / 2)) (Real.exp (x ^ 2 / 2) * x) x := by
      have := ((hasDerivAt_pow 2 x).div_const 2).exp
      convert this using 1; norm_num
    exact ((Real.hasDerivAt_cos x).mul h2).congr_deriv (by ring)
  have hanti : AntitoneOn h (Set.Icc 0 (π / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (π / 2))
    · exact fun x _ => (hd x).continuousAt.continuousWithinAt
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hd x).deriv]
      have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
      have ht := Real.le_tan hx.1.le hx.2
      rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hc] at ht
      have := Real.exp_pos (x ^ 2 / 2)
      nlinarith
  have := hanti ⟨le_refl 0, by linarith [Real.pi_pos]⟩ ⟨h0, h1⟩ h0
  simp only [hh, Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    Real.exp_zero, mul_one] at this
  have he : Real.exp (t ^ 2 / 2) * Real.exp (-(t ^ 2 / 2)) = 1 := by rw [← Real.exp_add]; simp
  have hp := Real.exp_pos (-(t ^ 2 / 2))
  nlinarith

lemma cos_sq_le_exp {t : ℝ} (ht : |t| ≤ π / 2) : Real.cos t ^ 2 ≤ Real.exp (-t ^ 2) := by
  have hc : Real.cos t = Real.cos |t| := (Real.cos_abs t).symm
  have h0 : 0 ≤ Real.cos |t| := Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg t], ht⟩
  have h1 := cos_le_exp_half (abs_nonneg t) ht
  rw [hc]
  calc Real.cos |t| ^ 2 ≤ Real.exp (-(|t| ^ 2 / 2)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = Real.exp (-t ^ 2) := by rw [← Real.exp_nat_mul, sq_abs]; congr 1; push_cast; ring

/-- The periodised bound on (cos^2 t)^s. -/
lemma cos_rpow_le_tsum {s : ℝ} (hs : 0 < s) (t : ℝ) :
    (Real.cos t ^ 2) ^ s ≤ ∑' k : ℤ, Real.exp (-s * (t + k * π) ^ 2) := by
  set k0 : ℤ := -round (t / π)
  have hk : |t + k0 * π| ≤ π / 2 := by
    have h := abs_sub_round (t / π)
    have : t + k0 * π = π * (t / π - round (t / π)) := by
      simp only [k0, Int.cast_neg]; field_simp; ring
    rw [this, abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hcos : Real.cos t ^ 2 = Real.cos (t + k0 * π) ^ 2 := (cos_sq_add_int_mul_pi t k0).symm
  have h1 : (Real.cos t ^ 2) ^ s ≤ Real.exp (-s * (t + k0 * π) ^ 2) := by
    rw [hcos, show -s * (t + k0 * π) ^ 2 = -(t + k0 * π) ^ 2 * s by ring, Real.exp_mul]
    exact Real.rpow_le_rpow (sq_nonneg _) (cos_sq_le_exp hk) hs.le
  exact h1.trans ((summable_theta_terms hs Real.pi_pos t).le_tsum k0 (fun j _ => (Real.exp_pos _).le))

end Common.Projection
