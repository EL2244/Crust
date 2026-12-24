import Common.Tools.GaussTheta
/-! # Masses of the discrete Gaussian on ℤ: symmetry, shifts, centres and residue classes -/
noncomputable section
open Real
open scoped ENNReal
namespace Common.Gauss

/-! ## The normalising sum at different centres -/

lemma rho_neg (s x : ℝ) : rho s (-x) = rho s x := by unfold rho; rw [neg_sq]

lemma rho_le_one (s x : ℝ) : rho s x ≤ 1 :=
  exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by positivity))

/-- Scaling: `ρ_s(m x) = ρ_{s/m}(x)`. -/
lemma rho_mul {m : ℝ} (hm : m ≠ 0) (s x : ℝ) : rho s (m * x) = rho (s / m) x := by
  unfold rho; congr 1
  by_cases hs : s = 0
  · simp [hs]
  · field_simp

lemma theta_neg (s u : ℝ) : theta s (-u) = theta s u := by
  unfold theta
  rw [← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun j => ?_
  rw [← rho_neg]; congr 1; simp only [Equiv.neg_apply]; push_cast; ring

/-- The normalising sum is largest at integer centres. -/
theorem theta_le_zero {s : ℝ} (hs : 0 < s) (u : ℝ) : theta s u ≤ theta s 0 := by
  set G : ℤ → ℝ := fun n => exp (-2 * π ^ 2 * s ^ 2 * (n : ℝ) ^ 2) with hG
  set F : ℝ → ℤ → ℂ := fun u n =>
    Complex.exp (-π * ((2 * π * s ^ 2 : ℝ) : ℂ) * n ^ 2 + 2 * π * (Complex.I * u) * n) with hF
  have hn : ∀ u n, ‖F u n‖ = G n := by
    intro u n
    simp only [hF, hG, Complex.norm_exp]
    congr 1
    have : (-(π : ℂ) * ((2 * π * s ^ 2 : ℝ) : ℂ) * (n : ℂ) ^ 2 + 2 * π * (Complex.I * u) * n)
        = ((-2 * π ^ 2 * s ^ 2 * (n : ℝ) ^ 2 : ℝ) : ℂ) + ((2 * π * u * n : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  have h0 : ∀ n, F 0 n = ((G n : ℝ) : ℂ) := by
    intro n; simp only [hF, hG, Complex.ofReal_exp]; congr 1; push_cast; ring
  have hc : -2 * π ^ 2 * s ^ 2 < 0 := by have : 0 < 2 * π ^ 2 * s ^ 2 := by positivity
                                         linarith
  have hN : Summable fun n : ℕ => exp (-2 * π ^ 2 * s ^ 2 * (n : ℝ) ^ 2) :=
    Real.summable_exp_nat_mul_of_ge hc (f := fun j : ℕ => (j : ℝ) ^ 2) fun i => by
      have : i ≤ i ^ 2 := Nat.le_self_pow (by norm_num) i
      exact_mod_cast this
  have hS : Summable G := by
    apply Summable.of_nat_of_neg
    · simpa [hG] using hN
    · simpa [hG] using hN
  have p0 := theta_poisson hs 0
  have pu := theta_poisson hs u
  have e0 : theta s 0 = s * √(2 * π) * ∑' n, G n := by
    have : (∑' n : ℤ, F 0 n) = ((∑' n, G n : ℝ) : ℂ) := by simp_rw [h0]; exact (Complex.ofReal_tsum _).symm
    rw [show (∑' n : ℤ, Complex.exp (-π * ((2 * π * s ^ 2 : ℝ) : ℂ) * n ^ 2 + 2 * π * (Complex.I * ((0 : ℝ) : ℂ)) * n))
      = ∑' n : ℤ, F 0 n from rfl, this, ← Complex.ofReal_mul] at p0
    exact_mod_cast p0
  have hc' : 0 ≤ s * √(2 * π) := by positivity
  calc theta s u ≤ ‖(theta s u : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
    _ = s * √(2 * π) * ‖∑' n, F u n‖ := by
        rw [pu, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc']
    _ ≤ s * √(2 * π) * ∑' n, ‖F u n‖ := by
        gcongr; exact norm_tsum_le_tsum_norm (by simpa only [hn] using hS)
    _ = _ := by simp only [hn]; rw [e0]

/-- At centre 0 the normalising sum is `s√(2π) (1 + δ(s))` exactly. -/
theorem theta_zero_eq {s : ℝ} (hs : 0 < s) : theta s 0 = s * √(2 * π) * (1 + delta s) := by
  have p0 := theta_poisson hs 0
  have e : (∑' n : ℤ, Complex.exp (-π * ((2 * π * s ^ 2 : ℝ) : ℂ) * n ^ 2 + 2 * π * (Complex.I * ((0 : ℝ) : ℂ)) * n))
      = ((∑' n : ℤ, exp (-2 * π ^ 2 * s ^ 2 * (n : ℝ) ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [e, ← Complex.ofReal_mul] at p0
  have e0 : theta s 0 = s * √(2 * π) * ∑' n : ℤ, exp (-2 * π ^ 2 * s ^ 2 * (n : ℝ) ^ 2) := by exact_mod_cast p0
  have hg := summable_delta hs
  have e1 : ∀ n : ℕ, exp (-2 * π ^ 2 * s ^ 2 * (((n : ℤ) + 1 : ℤ) : ℝ) ^ 2) = exp (-2 * π ^ 2 * s ^ 2 * ((n : ℝ) + 1) ^ 2) :=
    fun n => by push_cast; rfl
  have e2 : ∀ n : ℕ, exp (-2 * π ^ 2 * s ^ 2 * ((-((n : ℤ) + 1) : ℤ) : ℝ) ^ 2) = exp (-2 * π ^ 2 * s ^ 2 * ((n : ℝ) + 1) ^ 2) :=
    fun n => by push_cast; rw [neg_sq]
  rw [e0, tsum_of_add_one_of_neg_add_one (f := fun n : ℤ => exp (-2 * π ^ 2 * s ^ 2 * (n : ℝ) ^ 2))
    (by simpa only [e1] using hg) (by simpa only [e2] using hg)]
  simp only [e1, e2, delta]
  congr 1; simp; ring

theorem le_theta_zero {s : ℝ} (hs : 0 < s) : s * √(2 * π) ≤ theta s 0 := by
  rw [theta_zero_eq hs]
  exact le_mul_of_one_le_right (by positivity) (by linarith [delta_nonneg s])

/-- Above the smoothing width the normalising sum barely depends on the centre:
`(1 - δ)/(1 + δ) ≤ θ_s(c)/θ_s(0) ≤ 1`. -/
theorem theta_ratio_mem {a s : ℝ} (ha : 0 < a) (has : a ≤ s) (c : ℝ) :
    (1 - delta a) / (1 + delta a) ≤ theta s c / theta s 0 ∧ theta s c / theta s 0 ≤ 1 := by
  have hs : 0 < s := ha.trans_le has
  have h0 := theta_pos hs 0
  have hd := delta_nonneg a
  have hc : 0 < s * √(2 * π) := by positivity
  refine ⟨?_, (div_le_one h0).2 (theta_le_zero hs c)⟩
  rw [div_le_div_iff₀ (by linarith) h0]
  by_cases h1 : delta a ≤ 1
  · calc (1 - delta a) * theta s 0 ≤ (1 - delta a) * (s * √(2 * π) * (1 + delta a)) := by
          exact mul_le_mul_of_nonneg_left (theta_mem ha has 0).2 (by linarith)
      _ = s * √(2 * π) * (1 - delta a) * (1 + delta a) := by ring
      _ ≤ _ := by gcongr; exact (theta_mem ha has c).1
  · have := theta_pos hs c
    nlinarith

/-- The ratio of the normalising sums at any two centres is at most `(1 + δ)/(1 - δ)`. -/
theorem theta_div_le {a s : ℝ} (ha : 1 ≤ a) (has : a ≤ s) (u v : ℝ) :
    theta s u / theta s v ≤ (1 + delta a) / (1 - delta a) := by
  have ha0 : 0 < a := by linarith
  have hs : 0 < s := by linarith
  have hq : 0 < 1 - delta a := by linarith [delta_lt_one ha]
  have hc : 0 < s * √(2 * π) := by positivity
  calc theta s u / theta s v ≤ s * √(2 * π) * (1 + delta a) / (s * √(2 * π) * (1 - delta a)) := by
        have := delta_nonneg a
        gcongr
        exacts [(theta_mem ha0 has u).2, (theta_mem ha0 has v).1]
    _ = _ := by field_simp

/-! ## Masses, symmetry and shifts -/

theorem gauss_pos {s : ℝ} (hs : s ≠ 0) (u : ℝ) (x : ℤ) : 0 < gauss s u x := by
  rw [gauss_apply hs]; exact ENNReal.ofReal_pos.2 (div_pos (rho_pos _ _) (theta_pos' hs u))

theorem mem_support_gauss {s : ℝ} (hs : s ≠ 0) (u : ℝ) (x : ℤ) : x ∈ (gauss s u).support :=
  (PMF.mem_support_iff _ _).2 (gauss_pos hs u x).ne'

/-- No value has a mass above `1/θ_s(u)`. -/
theorem gauss_le {s : ℝ} (hs : s ≠ 0) (u : ℝ) (x : ℤ) : gauss s u x ≤ .ofReal (theta s u)⁻¹ := by
  rw [gauss_apply hs, ← one_div]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (rho_le_one _ _) (theta_pos' hs u).le)

/-- Moving the centre by an integer moves the masses. -/
theorem gauss_add_int {s : ℝ} (hs : s ≠ 0) (u : ℝ) (t x : ℤ) : gauss s (u + t) x = gauss s u (x - t) := by
  rw [gauss_apply hs, gauss_apply hs, theta_add_int]
  congr 3; push_cast; ring

lemma gauss_shift {s : ℝ} (hs : s ≠ 0) (t x : ℤ) : gauss s 0 (x - t) = gauss s t x := by
  rw [← gauss_add_int hs, zero_add]

theorem gauss_neg {s : ℝ} (hs : s ≠ 0) (u : ℝ) (x : ℤ) : gauss s (-u) (-x) = gauss s u x := by
  rw [gauss_apply hs, gauss_apply hs, theta_neg, ← rho_neg]
  congr 3; push_cast; ring

/-- Adding an integer to a Gaussian value moves its centre. -/
theorem gauss_map_add {s : ℝ} (hs : s ≠ 0) (u : ℝ) (t : ℤ) : (gauss s u).map (· + t) = gauss s (u + t) := by
  ext x
  rw [PMF.map_apply, tsum_eq_single (x - t), if_pos (sub_add_cancel x t).symm, gauss_add_int hs]
  intro y hy
  rw [if_neg fun h => hy (by rw [h, add_sub_cancel_right])]

/-- The negative of a Gaussian value is Gaussian around the negative centre. -/
theorem gauss_map_neg {s : ℝ} (hs : s ≠ 0) (u : ℝ) : (gauss s u).map (fun x => -x) = gauss s (-u) := by
  ext x
  rw [PMF.map_apply, tsum_eq_single (-x), if_pos (neg_neg x).symm, ← gauss_neg hs, neg_neg]
  intro y hy
  rw [if_neg fun h => hy (by rw [h, neg_neg])]

/-- The ratio of two masses around one centre. -/
theorem gauss_ratio {s : ℝ} (hs : s ≠ 0) (u : ℝ) (x y : ℤ) :
    gauss s u x = .ofReal (exp ((((y : ℝ) - u) ^ 2 - ((x : ℝ) - u) ^ 2) / (2 * s ^ 2))) * gauss s u y := by
  rw [gauss_apply hs, gauss_apply hs, ← ENNReal.ofReal_mul (exp_pos _).le, ← mul_div_assoc, rho, rho, ← exp_add]
  congr 3; ring

/-- Masses fall away from the centre. -/
theorem gauss_anti {s : ℝ} (hs : s ≠ 0) (u : ℝ) {x y : ℤ} (h : |(y : ℝ) - u| ≤ |(x : ℝ) - u|) :
    gauss s u x ≤ gauss s u y := by
  rw [gauss_ratio hs u x y]
  refine mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (exp_le_one_iff.2 ?_))
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_le_sq.2 h]) (by positivity)

/-! ## Residue classes -/

/-- The mass of the class of `x` modulo `m`. -/
theorem tsum_gauss_class {s : ℝ} (hs : s ≠ 0) (u : ℝ) {m : ℤ} (hm : m ≠ 0) (x : ℤ) :
    ∑' k : ℤ, gauss s u (x + m * k) = .ofReal (theta (s / m) ((u - x) / m) / theta s u) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have e : ∀ k : ℤ, rho s (((x + m * k : ℤ) : ℝ) - u) = rho (s / m) (k - (u - x) / m) := fun k => by
    rw [← rho_mul hm']; congr 1; push_cast; field_simp; ring
  simp only [gauss_apply hs, e]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => div_nonneg (rho_pos _ _).le (theta_pos' hs u).le)
    ((summable_rho' (div_ne_zero hs hm') _).div_const _), tsum_div_const]
  rfl

/-- Smoothing of `mℤ`: `m` times the mass of any class lies within `(δ(s/m) + δ(s))/(1 - δ(s))` of 1. -/
theorem class_near {s : ℝ} (hs : 1 ≤ s) (u : ℝ) {m : ℕ} (hm : 0 < m) (x : ℤ) :
    |m * (∑' k : ℤ, gauss s u (x + m * k)).toReal - 1| ≤ (delta (s / m) + delta s) / (1 - delta s) := by
  have hs0 : 0 < s := by linarith
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hq : 0 < 1 - delta s := by linarith [delta_lt_one hs]
  have ht := theta_pos hs0 u
  have hsm : 0 < s / m := div_pos hs0 hm'
  rw [tsum_gauss_class hs0.ne' u (by exact_mod_cast hm.ne'), Int.cast_natCast,
    ENNReal.toReal_ofReal (div_nonneg (theta_pos hsm _).le ht.le)]
  have hc : 0 < s * √(2 * π) := by positivity
  have h1 := theta_abs_sub_le hsm ((u - x) / m)
  have h2 := theta_abs_sub_le hs0 u
  have h3 := (theta_mem hs0 le_rfl u).1
  have e : (m : ℝ) * (theta (s / m) ((u - x) / m) / theta s u) - 1 =
      (m * (theta (s / m) ((u - x) / m) - s / m * √(2 * π)) - (theta s u - s * √(2 * π))) / theta s u := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos ht]
  have h4 : |m * (theta (s / m) ((u - x) / m) - s / m * √(2 * π)) - (theta s u - s * √(2 * π))| ≤
      s * √(2 * π) * (delta (s / m) + delta s) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos hm']
    have : (m : ℝ) * |theta (s / m) ((u - x) / m) - s / m * √(2 * π)| ≤ s * √(2 * π) * delta (s / m) :=
      (mul_le_mul_of_nonneg_left h1 hm'.le).trans_eq (by field_simp)
    linarith
  calc _ ≤ s * √(2 * π) * (delta (s / m) + delta s) / (s * √(2 * π) * (1 - delta s)) := by
        have := delta_nonneg s
        have := delta_nonneg (s / m)
        gcongr
    _ = _ := by field_simp

/-- From width 6 on, a discrete Gaussian is uniform modulo 9 up to `2.01 exp(-2π² a²/81)`. -/
theorem class_nine {a : ℝ} (ha : 6 ≤ a) (u : ℝ) (x : ℤ) :
    |9 * (∑' k : ℤ, gauss a u (x + 9 * k)).toReal - 1| ≤ 2.01 * exp (-2 * π ^ 2 * a ^ 2 / 81) := by
  have h := class_near (s := a) (by linarith) u (m := 9) (by norm_num) x
  simp only [Nat.cast_ofNat] at h
  refine h.trans ?_
  set r := exp (-2 * π ^ 2 * a ^ 2 / 81) with hr
  have hp := pi_sq_gt
  have ha2 : 36 ≤ a ^ 2 := by nlinarith
  have r0 : 0 < r := exp_pos _
  have hX : 8 ≤ 2 * π ^ 2 * a ^ 2 / 81 := by rw [le_div_iff₀ (by norm_num)]; nlinarith
  have r1 : r ≤ 1 / 2000 := by
    have h1 : r ≤ exp (-8) := exp_le_exp.2 (by linarith [neg_div 81 (2 * π ^ 2 * a ^ 2)])
    have h3 : exp 8 = exp 1 ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
    have h2 : (2000 : ℝ) ≤ exp 8 := by
      have := Real.exp_one_gt_d9
      rw [h3]
      calc (2000 : ℝ) ≤ 2.7 ^ 8 := by norm_num
        _ ≤ exp 1 ^ 8 := by gcongr; linarith
    rw [exp_neg] at h1
    exact h1.trans ((inv_anti₀ (by norm_num) h2).trans_eq (one_div _).symm)
  have d1 : delta (a / 9) ≤ 2 * (r * (1 - r)⁻¹) := by
    have := delta_le_geom (s := a / 9) (by linarith)
    rwa [show -2 * π ^ 2 * (a / 9) ^ 2 = -2 * π ^ 2 * a ^ 2 / 81 by ring] at this
  have hr2 : exp (-2 * π ^ 2 * a ^ 2) ≤ r * r := by
    rw [hr, ← exp_add]; exact exp_le_exp.2 (by nlinarith)
  have d2 : delta a ≤ 2 * (r * r * (1 - r * r)⁻¹) := by
    refine (delta_le_geom (s := a) (by linarith)).trans ?_
    have h1 : r * r < 1 := by nlinarith
    have h2 : (1 - exp (-2 * π ^ 2 * a ^ 2))⁻¹ ≤ (1 - r * r)⁻¹ := inv_anti₀ (by linarith) (by linarith)
    have h3 : 0 ≤ (1 - exp (-2 * π ^ 2 * a ^ 2))⁻¹ := inv_nonneg.2 (by linarith)
    exact mul_le_mul_of_nonneg_left (mul_le_mul hr2 h2 h3 (by positivity)) (by norm_num)
  have i1 : (1 - r)⁻¹ ≤ 1.001 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
  have i2 : (1 - r * r)⁻¹ ≤ 1.001 := by rw [inv_le_comm₀ (by nlinarith) (by norm_num)]; norm_num; nlinarith
  have d1' : delta (a / 9) ≤ 2.002 * r := by nlinarith
  have d2' : delta a ≤ 0.002 * r := by nlinarith [mul_pos r0 r0]
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith

end Common.Gauss
