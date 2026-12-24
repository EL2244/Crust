import Moulin.Proof.Renyi.HermSpec

namespace Moulin.Proof.Renyi

lemma sin_ge_cubic {t : ℝ} (ht : 0 ≤ t) : t - t ^ 3 / 6 ≤ Real.sin t := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => Real.sin x - x + x ^ 3 / 6) (Real.cos x - 1 + x ^ 2 / 2) x := by
    intro x
    have := ((Real.hasDerivAt_sin x).sub (hasDerivAt_id x)).add ((hasDerivAt_pow 3 x).div_const 6)
    refine this.congr_deriv ?_
    norm_num; ring
  have hm : Monotone fun x : ℝ => Real.sin x - x + x ^ 3 / 6 :=
    monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt) fun x => by
      rw [(hd x).deriv]; have := Real.one_sub_sq_div_two_le_cos (x := x); linarith
  have := hm ht
  simp at this
  linarith

lemma sin_sq_ge (b : ℝ) : b ^ 2 - (b ^ 2) ^ 2 / 3 ≤ Real.sin b ^ 2 := by
  wlog hb : 0 ≤ b generalizing b
  · have := this (-b) (by linarith); simpa using this
  by_cases h3 : 3 ≤ b ^ 2
  · nlinarith [sq_nonneg (Real.sin b)]
  · have h1 := sin_ge_cubic hb
    have h2 : 0 ≤ b - b ^ 3 / 6 := by nlinarith
    have h4 : (b - b ^ 3 / 6) ^ 2 ≤ Real.sin b ^ 2 := by gcongr
    nlinarith [sq_nonneg (b ^ 3)]

lemma one_sub_le_exp {u : ℝ} (hu : 0 ≤ u) : 1 - u ≤ Real.exp (-u - u ^ 2 / 2) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => (1 - x) * Real.exp (x + x ^ 2 / 2))
      (-(x ^ 2 * Real.exp (x + x ^ 2 / 2))) x := by
    intro x
    have := ((hasDerivAt_id x).const_sub 1).mul
      (((hasDerivAt_id x).add ((hasDerivAt_pow 2 x).div_const 2)).exp)
    refine this.congr_deriv ?_
    simp; ring
  have hm : Antitone fun x : ℝ => (1 - x) * Real.exp (x + x ^ 2 / 2) :=
    antitone_of_deriv_nonpos (fun x => (hd x).differentiableAt) fun x => by
      rw [(hd x).deriv]; have : 0 ≤ x ^ 2 * Real.exp (x + x ^ 2 / 2) := by positivity
      linarith
  have h := hm hu
  simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero,
    Real.exp_zero, mul_one] at h
  have e : Real.exp (-u - u ^ 2 / 2) = (Real.exp (u + u ^ 2 / 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [e, ← one_div, le_div_iff₀ (Real.exp_pos _)]
  exact h

lemma sinh_sq_le (a : ℝ) : Real.sinh a ^ 2 ≤ a ^ 2 * Real.cosh a ^ 2 := by
  wlog ha : 0 ≤ a generalizing a
  · have := this (-a) (by linarith); simpa using this
  have hd : ∀ x : ℝ, HasDerivAt (fun x => x * Real.cosh x - Real.sinh x) (x * Real.sinh x) x := by
    intro x
    have := ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)
    refine this.congr_deriv ?_
    simp
  have hm : Monotone fun x : ℝ => x * Real.cosh x - Real.sinh x :=
    monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt) fun x => by
      rw [(hd x).deriv]
      rcases le_total 0 x with h | h
      · exact mul_nonneg h (Real.sinh_nonneg_iff.2 h)
      · exact mul_nonneg_of_nonpos_of_nonpos h (Real.sinh_nonpos_iff.2 h)
  have h := hm ha
  simp only [zero_mul, Real.sinh_zero, sub_zero] at h
  have h0 : 0 ≤ Real.sinh a := Real.sinh_nonneg_iff.2 ha
  rw [← mul_pow]
  gcongr
  linarith

lemma cosh_core {m y s : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hy : 0 ≤ y) (_hs0 : 0 ≤ s)
    (hs : y - y ^ 2 / 3 ≤ s) :
    y - (1 - m) * s - ((1 - m) * s) ^ 2 / 2 ≤ (m + y) ^ 2 / 3 := by
  have h1 : (1 - m) * (y - y ^ 2 / 3) ≤ (1 - m) * s := mul_le_mul_of_nonneg_left hs (by linarith)
  by_cases hc : y - y ^ 2 ≤ m
  · have : m * (y - y ^ 2) ≤ m * m := mul_le_mul_of_nonneg_left hc hm0
    nlinarith [sq_nonneg ((1 - m) * s)]
  · push Not at hc
    have hy1 : y < 1 := by nlinarith
    have hm4 : m ≤ 1 / 4 := by nlinarith [sq_nonneg (y - 1 / 2)]
    have h2 : 2 * y / 3 ≤ y - y ^ 2 / 3 := by nlinarith
    have h3 : y / 2 ≤ (1 - m) * s := by
      have : (3 / 4) * (2 * y / 3) ≤ (1 - m) * (y - y ^ 2 / 3) :=
        mul_le_mul (by linarith) h2 (by positivity) (by linarith)
      linarith
    have h4 : (y / 2) ^ 2 ≤ ((1 - m) * s) ^ 2 := by gcongr
    have h5 : 0 ≤ m * y ^ 2 := by positivity
    nlinarith [sq_nonneg (y - 2 * m)]

lemma cosh_real (a b : ℝ) : Real.cos b ^ 2 * Real.cosh a ^ 2 + Real.sin b ^ 2 * Real.sinh a ^ 2 ≤
    Real.exp (a ^ 2 - b ^ 2 + (a ^ 2 + b ^ 2) ^ 2 / 3) := by
  set m := min (a ^ 2) 1 with hm
  have hm0 : 0 ≤ m := le_min (sq_nonneg a) zero_le_one
  have hm1 : m ≤ 1 := min_le_right _ _
  have hma : m ≤ a ^ 2 := min_le_left _ _
  have hsh : Real.sinh a ^ 2 ≤ m * Real.cosh a ^ 2 := by
    rcases le_total (a ^ 2) 1 with h | h
    · rw [hm, min_eq_left h]; exact sinh_sq_le a
    · rw [hm, min_eq_right h, Real.cosh_sq]; linarith
  have hc : Real.cosh a ^ 2 ≤ Real.exp (a ^ 2) := by
    have h := Real.cosh_le_exp_half_sq a
    have : Real.exp (a ^ 2) = Real.exp (a ^ 2 / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [this]; gcongr
  have hs0 := sq_nonneg (Real.sin b)
  have hu0 : 0 ≤ (1 - m) * Real.sin b ^ 2 := mul_nonneg (by linarith) hs0
  have hcore := cosh_core hm0 hm1 (sq_nonneg b) hs0 (sin_sq_ge b)
  have hmon : (m + b ^ 2) ^ 2 ≤ (a ^ 2 + b ^ 2) ^ 2 := by
    have := sq_nonneg b
    gcongr
  have h1 : 1 - (1 - m) * Real.sin b ^ 2 ≤ Real.exp (-b ^ 2 + (a ^ 2 + b ^ 2) ^ 2 / 3) :=
    (one_sub_le_exp hu0).trans (Real.exp_le_exp.2 (by linarith))
  calc Real.cos b ^ 2 * Real.cosh a ^ 2 + Real.sin b ^ 2 * Real.sinh a ^ 2
      ≤ Real.cos b ^ 2 * Real.cosh a ^ 2 + Real.sin b ^ 2 * (m * Real.cosh a ^ 2) := by gcongr
    _ = Real.cosh a ^ 2 * (1 - (1 - m) * Real.sin b ^ 2) := by rw [Real.cos_sq']; ring
    _ ≤ Real.cosh a ^ 2 * Real.exp (-b ^ 2 + (a ^ 2 + b ^ 2) ^ 2 / 3) := by gcongr
    _ ≤ Real.exp (a ^ 2) * Real.exp (-b ^ 2 + (a ^ 2 + b ^ 2) ^ 2 / 3) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

lemma norm_cosh_sq (w : ℂ) : ‖Complex.cosh w‖ ^ 2 =
    Real.cos w.im ^ 2 * Real.cosh w.re ^ 2 + Real.sin w.im ^ 2 * Real.sinh w.re ^ 2 := by
  have h : Complex.cosh w = ((Real.cosh w.re * Real.cos w.im : ℝ) : ℂ)
      + ((Real.sinh w.re * Real.sin w.im : ℝ) : ℂ) * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im w]
    rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
    push_cast; ring
  rw [h, Complex.sq_norm, Complex.normSq_add_mul_I]; ring

theorem herm_cosh : HermSpec.Cosh := by
  intro w
  have hw : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hre : (-w ^ 2 / 2).re = -(w.re ^ 2 - w.im ^ 2) / 2 := by
    simp [pow_two]
  refine abs_le_of_sq_le_sq' ?_ (Real.exp_pos _).le |>.2
  rw [norm_mul, mul_pow, norm_cosh_sq, Complex.norm_exp, hre, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  calc _ ≤ Real.exp (w.re ^ 2 - w.im ^ 2 + (w.re ^ 2 + w.im ^ 2) ^ 2 / 3) *
        Real.exp ((2 : ℕ) * (-(w.re ^ 2 - w.im ^ 2) / 2)) := by
        gcongr; exact cosh_real _ _
    _ = _ := by
        rw [← Real.exp_add]; congr 1
        have : ‖w‖ ^ 4 = (w.re ^ 2 + w.im ^ 2) ^ 2 := by rw [← hw]; ring
        rw [this]; push_cast; ring

end Moulin.Proof.Renyi
