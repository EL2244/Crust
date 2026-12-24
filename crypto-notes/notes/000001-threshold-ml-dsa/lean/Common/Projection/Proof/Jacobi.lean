import Common.Projection.Proof.Cosine

/-! # For the case s >= 2: a shifted Gaussian sum over the integers (Jacobi's formula, in absolute value),
sum_n exp(-pi A n^2 + 2 pi B n) <= A^(-1/2) exp(pi B^2/A) sum_j exp(-(pi/A) j^2), and
sum_k exp(-c k^2) <= 1 + 2 exp(-c0)/(1 - exp(-c0)) for c >= c0 > 0. -/

open scoped BigOperators Real

namespace Common.Projection

lemma gauss_shift_le (A B : ℝ) (hA : 0 < A) :
    Summable (fun n : ℤ => Real.exp (-π * A * (n : ℝ) ^ 2 + 2 * π * B * n)) ∧
    ∑' n : ℤ, Real.exp (-π * A * (n : ℝ) ^ 2 + 2 * π * B * n) ≤
      (A ^ (1 / 2 : ℝ))⁻¹ * Real.exp (π * B ^ 2 / A) * ∑' j : ℤ, Real.exp (-(π / A) * (j : ℝ) ^ 2) := by
  have hπA : 0 < π * A := by positivity
  have hsum : Summable (fun n : ℤ => Real.exp (-π * A * (n : ℝ) ^ 2 + 2 * π * B * n)) := by
    have := (summable_theta_terms hπA one_pos (-(B / A))).mul_left (Real.exp (π * B ^ 2 / A))
    refine this.congr (fun n => ?_)
    rw [← Real.exp_add]; congr 1; field_simp; ring
  refine ⟨hsum, ?_⟩
  have hAre : 0 < (A : ℂ).re := by simpa using hA
  have key := Complex.tsum_exp_neg_quadratic hAre (B : ℂ)
  have hL : ∀ n : ℤ, Complex.exp (-π * (A : ℂ) * (n : ℂ) ^ 2 + 2 * π * (B : ℂ) * n) =
      ((Real.exp (-π * A * (n : ℝ) ^ 2 + 2 * π * B * n) : ℝ) : ℂ) := by
    intro n; rw [Complex.ofReal_exp]; push_cast; ring_nf
  simp_rw [hL] at key
  rw [← Complex.ofReal_tsum] at key
  have hn := congrArg norm key
  rw [Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg (fun _ => (Real.exp_pos _).le))] at hn
  rw [hn, norm_mul]
  have hpow : (A : ℂ) ^ (1 / 2 : ℂ) = ((A ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hA.le]; push_cast; rfl
  have hn1 : ‖(1 : ℂ) / (A : ℂ) ^ (1 / 2 : ℂ)‖ = (A ^ (1 / 2 : ℝ))⁻¹ := by
    rw [hpow, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div]
  rw [hn1, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hterm : ∀ j : ℤ, ‖Complex.exp (-π / (A : ℂ) * ((j : ℂ) + Complex.I * (B : ℂ)) ^ 2)‖ =
      Real.exp (π * B ^ 2 / A) * Real.exp (-(π / A) * (j : ℝ) ^ 2) := by
    intro j
    rw [Complex.norm_exp, ← Real.exp_add]
    congr 1
    have : -π / (A : ℂ) * ((j : ℂ) + Complex.I * (B : ℂ)) ^ 2 =
        (((-(π / A) * ((j : ℝ) ^ 2 - B ^ 2)) : ℝ) : ℂ) + ((-(π / A) * (2 * j * B) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [this, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
    ring
  have hsj : Summable (fun j : ℤ => Real.exp (-(π / A) * (j : ℝ) ^ 2)) := summable_gauss (by positivity)
  have hnorm : Summable (fun j : ℤ => ‖Complex.exp (-π / (A : ℂ) * ((j : ℂ) + Complex.I * (B : ℂ)) ^ 2)‖) := by
    simp_rw [hterm]; exact hsj.mul_left _
  refine (norm_tsum_le_tsum_norm hnorm).trans (le_of_eq ?_)
  simp_rw [hterm]
  exact tsum_mul_left

lemma gsum_le {c c0 : ℝ} (hc0 : 0 < c0) (hc : c0 ≤ c) :
    Summable (fun k : ℤ => Real.exp (-c * (k : ℝ) ^ 2)) ∧
    ∑' k : ℤ, Real.exp (-c * (k : ℝ) ^ 2) ≤ 1 + 2 * (Real.exp (-c0) / (1 - Real.exp (-c0))) := by
  have hcpos : 0 < c := lt_of_lt_of_le hc0 hc
  have hs := summable_gauss hcpos
  refine ⟨hs, ?_⟩
  have hr0 : 0 ≤ Real.exp (-c0) := (Real.exp_pos _).le
  have hr1 : Real.exp (-c0) < 1 := by
    have := Real.exp_lt_exp.mpr (show -c0 < 0 by linarith); simpa using this
  have hle : ∀ n : ℕ, Real.exp (-c * (((n : ℤ) + 1 : ℤ) : ℝ) ^ 2) ≤ Real.exp (-c0) ^ (n + 1) := by
    intro n
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have e : (((n : ℤ) + 1 : ℤ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [e]
    have h1 : ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    have h2 : c0 * ((n : ℝ) + 1) ≤ c * ((n : ℝ) + 1) ^ 2 := by nlinarith
    have e2 : (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 := by push_cast; ring
    rw [e2]; linarith
  have hle' : ∀ n : ℕ, Real.exp (-c * ((-((n : ℤ) + 1) : ℤ) : ℝ) ^ 2) ≤ Real.exp (-c0) ^ (n + 1) := by
    intro n
    have e : ((-((n : ℤ) + 1) : ℤ) : ℝ) ^ 2 = (((n : ℤ) + 1 : ℤ) : ℝ) ^ 2 := by push_cast; ring
    rw [e]; exact hle n
  have hgeo : Summable (fun n : ℕ => Real.exp (-c0) ^ (n + 1)) :=
    (summable_geometric_of_lt_one hr0 hr1).comp_injective (add_left_injective 1)
  have hgsum : ∑' n : ℕ, Real.exp (-c0) ^ (n + 1) = Real.exp (-c0) / (1 - Real.exp (-c0)) := by
    rw [show (fun n : ℕ => Real.exp (-c0) ^ (n + 1)) = (fun n : ℕ => Real.exp (-c0) * Real.exp (-c0) ^ n)
      from funext (fun n => by ring), tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  have hs1 : Summable (fun n : ℕ => Real.exp (-c * (((n : ℤ) + 1 : ℤ) : ℝ) ^ 2)) :=
    Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) hle hgeo
  have hs2 : Summable (fun n : ℕ => Real.exp (-c * ((-((n : ℤ) + 1) : ℤ) : ℝ) ^ 2)) :=
    Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) hle' hgeo
  have hsplit := tsum_of_add_one_of_neg_add_one (f := fun k : ℤ => Real.exp (-c * (k : ℝ) ^ 2)) hs1 hs2
  have t1 := Summable.tsum_le_tsum hle hs1 hgeo
  have t2 := Summable.tsum_le_tsum hle' hs2 hgeo
  rw [hgsum] at t1 t2
  have h0 : Real.exp (-c * ((0 : ℤ) : ℝ) ^ 2) = 1 := by simp
  rw [hsplit, h0]
  linarith

end Common.Projection
