import Ml87.Glaze.Common.Tools.GaussTheta
-- A copy of `Common.Tools.GaussMass`, cut to what is used here, with no constant changed.
/-! # Masses of the discrete Gaussian on ℤ: symmetry, shifts and centres -/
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

end Common.Gauss
