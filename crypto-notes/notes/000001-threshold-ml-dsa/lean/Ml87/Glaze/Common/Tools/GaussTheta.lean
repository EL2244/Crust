import Ml87.Common.Dist
-- A copy of `Common.Tools.GaussTheta`, cut to what is used here, with no constant changed.
/-! # The discrete Gaussian on ℤ: its normalising sum and its mass

The claims read `rho`, `theta` and `delta`. The rest serves proofs. -/
noncomputable section

open MeasureTheory ProbabilityTheory Matrix Real

namespace Common.Gauss

/-- The Gaussian weight `ρ_s(x) = exp(-x²/(2s²))`. -/
noncomputable def rho (s x : ℝ) : ℝ := rexp (-x ^ 2 / (2 * s ^ 2))

/-- The normalising sum `θ_s(u) = ∑_{j ∈ ℤ} ρ_s(j - u)` of the discrete Gaussian centred at `u`. -/
noncomputable def theta (s u : ℝ) : ℝ := ∑' j : ℤ, rho s ((j : ℝ) - u)

/-- The smoothing error `δ(s) = 2 ∑_{j ≥ 1} exp(-2π² s² j²)` of the lattice `ℤ` at width `s`. -/
noncomputable def delta (s : ℝ) : ℝ :=
  2 * ∑' j : ℕ, rexp (-2 * π ^ 2 * s ^ 2 * ((j : ℝ) + 1) ^ 2)

lemma rho_pos (s x : ℝ) : 0 < rho s x := Real.exp_pos _

lemma summable_delta {s : ℝ} (hs : 0 < s) :
    Summable fun j : ℕ => rexp (-2 * π ^ 2 * s ^ 2 * ((j : ℝ) + 1) ^ 2) := by
  have hc : -2 * π ^ 2 * s ^ 2 < 0 := by
    have : 0 < 2 * π ^ 2 * s ^ 2 := by positivity
    linarith
  refine Real.summable_exp_nat_mul_of_ge hc (f := fun j : ℕ => ((j : ℝ) + 1) ^ 2) fun i => ?_
  have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  nlinarith

lemma delta_nonneg (s : ℝ) : 0 ≤ delta s := by
  unfold delta
  have : 0 ≤ ∑' j : ℕ, rexp (-2 * π ^ 2 * s ^ 2 * ((j : ℝ) + 1) ^ 2) :=
    tsum_nonneg fun j => (Real.exp_pos _).le
  linarith

/-- The smoothing error falls as the width grows. -/
theorem delta_antitone {a s : ℝ} (ha : 0 < a) (has : a ≤ s) : delta s ≤ delta a := by
  unfold delta
  have hs : 0 < s := lt_of_lt_of_le ha has
  have := (summable_delta hs).tsum_le_tsum (fun j => ?_) (summable_delta ha)
  · linarith
  · apply Real.exp_le_exp.mpr
    have h1 : a ^ 2 ≤ s ^ 2 := by nlinarith
    have h2 : 0 ≤ 2 * π ^ 2 * ((j : ℝ) + 1) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 h2]

/-- `δ(s) ≤ 2r/(1 - r)` with `r = exp(-2π² s²)`. -/
lemma delta_le_geom {s : ℝ} (hs : 0 < s) :
    delta s ≤ 2 * (rexp (-2 * π ^ 2 * s ^ 2) * (1 - rexp (-2 * π ^ 2 * s ^ 2))⁻¹) := by
  set c := -2 * π ^ 2 * s ^ 2 with hc
  have hc0 : c < 0 := by
    have : 0 < 2 * π ^ 2 * s ^ 2 := by positivity
    linarith
  have hr1 : rexp c < 1 := by simpa using Real.exp_lt_exp.mpr hc0
  have hr0 : 0 ≤ rexp c := (Real.exp_pos _).le
  have hg : HasSum (fun j : ℕ => rexp c * rexp c ^ j) (rexp c * (1 - rexp c)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr1).mul_left _
  unfold delta
  have := (summable_delta hs).tsum_le_tsum (fun j => ?_) hg.summable
  · rw [hg.tsum_eq] at this; linarith
  · rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h2 : (j : ℝ) + 1 ≤ ((j : ℝ) + 1) ^ 2 := by nlinarith
    have h3 : c * ((j : ℝ) + 1) ^ 2 ≤ c * ((j : ℝ) + 1) := by nlinarith
    rw [← hc]; linarith

/-- A bound `δ(s) ≤ 2^-k` from a bound on `2π² s²`. -/
lemma delta_le_rpow {s k : ℝ} (hs : 0 < s) (h8 : 8 ≤ 2 * π ^ 2 * s ^ 2)
    (hk : (k + 1) * Real.log 2 + 1 / 1000 ≤ 2 * π ^ 2 * s ^ 2) : delta s ≤ (2 : ℝ) ^ (-k) := by
  have h := delta_le_geom hs
  set c := 2 * π ^ 2 * s ^ 2 with hc
  have e : -2 * π ^ 2 * s ^ 2 = -c := by rw [hc]; ring
  rw [e] at h
  have hr : rexp (-c) ≤ 1 / 2000 := by
    have h1 : rexp (-c) ≤ rexp (-8) := Real.exp_le_exp.mpr (by linarith)
    have h2 : (2000 : ℝ) ≤ rexp 8 := by
      have := Real.exp_one_gt_d9
      have h3 : rexp 8 = rexp 1 ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h3]
      calc (2000 : ℝ) ≤ 2.7 ^ 8 := by norm_num
        _ ≤ rexp 1 ^ 8 := by gcongr; linarith
    have h4 : rexp (-8) ≤ 1 / 2000 := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h2
    linarith
  have hr0 : 0 < rexp (-c) := Real.exp_pos _
  have hinv : (1 - rexp (-c))⁻¹ ≤ rexp (1 / 1000) := by
    have h1 : (1 : ℝ) / 1000 + 1 ≤ rexp (1 / 1000) := Real.add_one_le_exp _
    have h2 : (1 - rexp (-c))⁻¹ ≤ (1 - 1 / 2000 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    have h3 : (1 - 1 / 2000 : ℝ)⁻¹ ≤ 1 / 1000 + 1 := by norm_num
    linarith
  have h2 : (2 : ℝ) = rexp (Real.log 2) := (Real.exp_log (by norm_num)).symm
  calc delta s ≤ 2 * (rexp (-c) * rexp (1 / 1000)) := by
        refine h.trans ?_; gcongr
    _ = rexp (Real.log 2 + (-c + 1 / 1000)) := by
        rw [Real.exp_add, Real.exp_add, ← h2]
    _ ≤ rexp (Real.log 2 * (-k)) := Real.exp_le_exp.mpr (by nlinarith)
    _ = (2 : ℝ) ^ (-k) := by rw [Real.rpow_def_of_pos (by norm_num)]

lemma pi_sq_gt : (9.8696 : ℝ) < π ^ 2 := by
  have := Real.pi_gt_d6
  nlinarith

/-- `δ(2) ≤ 2^-112.9`. -/
theorem delta_two_le : delta 2 ≤ (2 : ℝ) ^ (-(112.9 : ℝ)) := by
  have h1 := pi_sq_gt
  have h2 := Real.log_two_lt_d9
  apply delta_le_rpow (by norm_num) <;> nlinarith

/-- `δ(3) ≤ 2^-255.2`. -/
theorem delta_three_le : delta 3 ≤ (2 : ℝ) ^ (-(255.2 : ℝ)) := by
  have h1 := pi_sq_gt
  have h2 := Real.log_two_lt_d9
  apply delta_le_rpow (by norm_num) <;> nlinarith

/-- `δ(a) < 1` from width 1 on. -/
theorem delta_lt_one {a : ℝ} (ha : 1 ≤ a) : delta a < 1 := by
  have h1 := pi_sq_gt
  have h2 := Real.log_two_lt_d9
  have h3 : delta 1 ≤ (2 : ℝ) ^ (-(27 : ℝ)) := by
    apply delta_le_rpow (by norm_num) <;> nlinarith
  have h4 : (2 : ℝ) ^ (-(27 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  exact lt_of_le_of_lt ((delta_antitone one_pos ha).trans h3) h4

/-- Poisson summation: `θ_s(u) = s√(2π) ∑_n exp(-2π² s² n²) e^{2πi u n}`. -/
lemma theta_poisson {s : ℝ} (hs : 0 < s) (u : ℝ) :
    (theta s u : ℂ) = (s * √(2 * π) : ℝ) *
      ∑' n : ℤ, Complex.exp (-π * ((2 * π * s ^ 2 : ℝ) : ℂ) * n ^ 2 + 2 * π * (Complex.I * u) * n) := by
  have ha : 0 < 2 * π * s ^ 2 := by positivity
  have h := Complex.tsum_exp_neg_quadratic (a := ((2 * π * s ^ 2 : ℝ) : ℂ))
    (by rw [Complex.ofReal_re]; exact ha) (Complex.I * u)
  rw [h]
  have hsq : ((2 * π * s ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((s * √(2 * π) : ℝ) : ℂ) := by
    have : (2 * π * s ^ 2) ^ (1 / 2 : ℝ) = s * √(2 * π) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le]; ring
    rw [← this, Complex.ofReal_cpow ha.le]; norm_num
  have hne : ((s * √(2 * π) : ℝ) : ℂ) ≠ 0 := by
    have : 0 < s * √(2 * π) := by positivity
    exact_mod_cast this.ne'
  rw [hsq, ← mul_assoc, mul_one_div_cancel hne, one_mul]
  unfold theta rho
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rw [Complex.ofReal_exp]
  congr 1
  have hI : Complex.I * (Complex.I * (u : ℂ)) = -(u : ℂ) := by
    rw [← mul_assoc, Complex.I_mul_I]; ring
  rw [hI]
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hp' : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  ring

/-- Smoothing of `ℤ`: `θ_s(u)` lies within a factor `1 ± δ(s)` of `s√(2π)`, for every real centre `u`. -/
theorem theta_abs_sub_le {s : ℝ} (hs : 0 < s) (u : ℝ) :
    |theta s u - s * √(2 * π)| ≤ s * √(2 * π) * delta s := by
  set F : ℤ → ℂ := fun n =>
    Complex.exp (-π * ((2 * π * s ^ 2 : ℝ) : ℂ) * n ^ 2 + 2 * π * (Complex.I * u) * n) with hF
  have hn : ∀ n : ℤ, ‖F n‖ = rexp (-2 * π ^ 2 * s ^ 2 * (n : ℝ) ^ 2) := by
    intro n
    rw [hF]
    simp only [Complex.norm_exp]
    congr 1
    have : (-(π : ℂ) * ((2 * π * s ^ 2 : ℝ) : ℂ) * (n : ℂ) ^ 2 + 2 * π * (Complex.I * u) * n)
        = ((-2 * π ^ 2 * s ^ 2 * (n : ℝ) ^ 2 : ℝ) : ℂ) + ((2 * π * u * n : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  have hg := summable_delta hs
  have h1 : ∀ n : ℕ, ‖F ((n : ℤ) + 1)‖ = rexp (-2 * π ^ 2 * s ^ 2 * ((n : ℝ) + 1) ^ 2) := by
    intro n; rw [hn]; push_cast; ring_nf
  have h2 : ∀ n : ℕ, ‖F (-((n : ℤ) + 1))‖ = rexp (-2 * π ^ 2 * s ^ 2 * ((n : ℝ) + 1) ^ 2) := by
    intro n; rw [hn]; push_cast; ring_nf
  have s1 : Summable fun n : ℕ => F ((n : ℤ) + 1) :=
    Summable.of_norm (by simpa only [h1] using hg)
  have s2 : Summable fun n : ℕ => F (-((n : ℤ) + 1)) :=
    Summable.of_norm (by simpa only [h2] using hg)
  have hsplit := tsum_of_add_one_of_neg_add_one s1 s2
  have h0 : F 0 = 1 := by simp [hF]
  have b1 : ‖∑' n : ℕ, F ((n : ℤ) + 1)‖ ≤
      ∑' j : ℕ, rexp (-2 * π ^ 2 * s ^ 2 * ((j : ℝ) + 1) ^ 2) :=
    tsum_of_norm_bounded hg.hasSum fun n => (h1 n).le
  have b2 : ‖∑' n : ℕ, F (-((n : ℤ) + 1))‖ ≤
      ∑' j : ℕ, rexp (-2 * π ^ 2 * s ^ 2 * ((j : ℝ) + 1) ^ 2) :=
    tsum_of_norm_bounded hg.hasSum fun n => (h2 n).le
  have hb : ‖(∑' n : ℤ, F n) - 1‖ ≤ delta s := by
    rw [hsplit, h0]
    have : (∑' n : ℕ, F ((n : ℤ) + 1)) + 1 + (∑' n : ℕ, F (-((n : ℤ) + 1))) - 1
        = (∑' n : ℕ, F ((n : ℤ) + 1)) + ∑' n : ℕ, F (-((n : ℤ) + 1)) := by ring
    rw [this]
    unfold delta
    linarith [norm_add_le (∑' n : ℕ, F ((n : ℤ) + 1)) (∑' n : ℕ, F (-((n : ℤ) + 1)))]
  have hc : 0 < s * √(2 * π) := by positivity
  have hp := theta_poisson hs u
  have : ((theta s u - s * √(2 * π) : ℝ) : ℂ)
      = ((s * √(2 * π) : ℝ) : ℂ) * ((∑' n : ℤ, F n) - 1) := by
    rw [Complex.ofReal_sub, hp]; ring
  calc |theta s u - s * √(2 * π)| = ‖((theta s u - s * √(2 * π) : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
    _ = s * √(2 * π) * ‖(∑' n : ℤ, F n) - 1‖ := by
        rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
    _ ≤ s * √(2 * π) * delta s := by gcongr

/-- The same with the error `δ(a)` of any smaller width `a ≤ s`. -/
theorem theta_mem {a s : ℝ} (ha : 0 < a) (has : a ≤ s) (u : ℝ) :
    s * √(2 * π) * (1 - delta a) ≤ theta s u ∧ theta s u ≤ s * √(2 * π) * (1 + delta a) := by
  have hs : 0 < s := lt_of_lt_of_le ha has
  have h := abs_le.mp (theta_abs_sub_le hs u)
  have hc : 0 < s * √(2 * π) := by positivity
  have hd := mul_le_mul_of_nonneg_left (delta_antitone ha has) hc.le
  constructor <;> nlinarith [h.1, h.2]

lemma summable_rho {s : ℝ} (hs : 0 < s) (u : ℝ) : Summable fun j : ℤ => rho s ((j : ℝ) - u) := by
  have hc : -(1 / (4 * s ^ 2)) < 0 := by
    have : 0 < 1 / (4 * s ^ 2) := by positivity
    linarith
  have key : ∀ x : ℝ, rho s (x - u) ≤ rexp (u ^ 2 / (2 * s ^ 2)) * rexp (-(1 / (4 * s ^ 2)) * x ^ 2) := by
    intro x
    unfold rho
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h4 : 0 < 4 * s ^ 2 := by positivity
    have : -(x - u) ^ 2 / (2 * s ^ 2) - (u ^ 2 / (2 * s ^ 2) + -(1 / (4 * s ^ 2)) * x ^ 2)
        = -((x - 2 * u) ^ 2) / (4 * s ^ 2) := by field_simp; ring
    have h5 : -((x - 2 * u) ^ 2) / (4 * s ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (x - 2 * u)]) h4.le
    linarith
  have hN : Summable fun n : ℕ => rexp (-(1 / (4 * s ^ 2)) * (n : ℝ) ^ 2) :=
    Real.summable_exp_nat_mul_of_ge hc (f := fun j : ℕ => (j : ℝ) ^ 2) fun i => by
      have : i ≤ i ^ 2 := Nat.le_self_pow (by norm_num) i
      exact_mod_cast this
  have hZ : Summable fun n : ℤ => rexp (-(1 / (4 * s ^ 2)) * (n : ℝ) ^ 2) := by
    apply Summable.of_nat_of_neg
    · simpa using hN
    · simpa using hN
  exact Summable.of_nonneg_of_le (fun j => (rho_pos _ _).le) (fun j => key j) (hZ.mul_left _)

lemma theta_pos {s : ℝ} (hs : 0 < s) (u : ℝ) : 0 < theta s u :=
  (summable_rho hs u).tsum_pos (fun _ => (rho_pos _ _).le) 0 (rho_pos _ _)

/-- `θ_s` has period 1. -/
lemma theta_add_int (s u : ℝ) (v : ℤ) : theta s (u + v) = theta s u := by
  unfold theta
  rw [← (Equiv.addRight v).tsum_eq]
  refine tsum_congr fun j => ?_
  simp only [Equiv.coe_addRight]
  push_cast
  congr 1; ring

/-- `ρ_s` depends on `s²` alone. -/
lemma rho_abs (s x : ℝ) : rho |s| x = rho s x := by unfold rho; rw [sq_abs]

lemma summable_rho' {s : ℝ} (hs : s ≠ 0) (u : ℝ) : Summable fun j : ℤ => rho s ((j : ℝ) - u) := by
  simpa [rho_abs] using summable_rho (abs_pos.mpr hs) u

lemma theta_abs (s u : ℝ) : theta |s| u = theta s u := by unfold theta; simp [rho_abs]

lemma theta_pos' {s : ℝ} (hs : s ≠ 0) (u : ℝ) : 0 < theta s u := by
  rw [← theta_abs]; exact theta_pos (abs_pos.mpr hs) u

/-- The weights in the definition of `gauss` sum to `θ_s(u)`. -/
lemma tsum_weights {s : ℝ} (hs : s ≠ 0) (u : ℝ) :
    (∑' x : ℤ, ENNReal.ofReal (Real.exp (-((x : ℝ) - u) ^ 2 / (2 * s ^ 2)))) = ENNReal.ofReal (theta s u) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => (Real.exp_pos _).le) (summable_rho' hs u)]
  rfl

/-- The mass of the discrete Gaussian: `ρ_s(x - u)/θ_s(u)`. -/
theorem gauss_apply {s : ℝ} (hs : s ≠ 0) (u : ℝ) (x : ℤ) :
    gauss s u x = ENNReal.ofReal (rho s ((x : ℝ) - u) / theta s u) := by
  have ht := theta_pos' hs u
  have hw := tsum_weights hs u
  have hc : (∑' x : ℤ, ENNReal.ofReal (Real.exp (-((x : ℝ) - u) ^ 2 / (2 * s ^ 2)))) ≠ 0 ∧
      (∑' x : ℤ, ENNReal.ofReal (Real.exp (-((x : ℝ) - u) ^ 2 / (2 * s ^ 2)))) ≠ ⊤ := by
    rw [hw]; exact ⟨by simpa using ht, ENNReal.ofReal_ne_top⟩
  unfold gauss
  rw [dif_pos hc, PMF.normalize_apply, hw, ENNReal.ofReal_div_of_pos ht, div_eq_mul_inv]
  rfl

theorem gauss_apply_real {s : ℝ} (hs : s ≠ 0) (u : ℝ) (x : ℤ) :
    (gauss s u x).toReal = rho s ((x : ℝ) - u) / theta s u := by
  rw [gauss_apply hs, ENNReal.toReal_ofReal (div_nonneg (rho_pos _ _).le (theta_pos' hs u).le)]

end Common.Gauss
