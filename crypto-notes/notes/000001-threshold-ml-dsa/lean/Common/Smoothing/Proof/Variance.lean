import Mathlib
/-! # Gaussian sums over ℤ, written by the variance -/
open scoped Real

namespace Common.Smoothing

theorem summable_exp_neg_sq_int {a : ℝ} (ha : 0 < a) :
    Summable fun n : ℤ => Real.exp (-((n : ℝ) ^ 2 / (2 * a))) := by
  have hnat : Summable fun n : ℕ => Real.exp (-((n : ℝ) ^ 2 / (2 * a))) := by
    have hc : -(2 * a)⁻¹ < 0 := neg_neg_of_pos (by positivity)
    have h := Real.summable_exp_nat_mul_of_ge hc (f := fun n : ℕ => (n : ℝ) ^ 2) fun n => by
      exact_mod_cast Nat.le_self_pow two_ne_zero n
    refine h.congr fun n => ?_
    congr 1
    ring
  refine Summable.of_nat_of_neg ?_ ?_ <;> simpa using hnat

/-- The Gaussian mass of `ℤ` at centre `c` and variance `u`. -/
noncomputable def theta (u c : ℝ) : ℝ := ∑' n : ℤ, Real.exp (-((n : ℝ) - c) ^ 2 / (2 * u))

/-- The Gaussian mass of the dual lattice without 0. -/
noncomputable def eps (u : ℝ) : ℝ :=
  ∑' k : ℤ, if k = 0 then 0 else Real.exp (-(2 * π ^ 2 * u * (k : ℝ) ^ 2))

theorem summable_dual {u : ℝ} (hu : 0 < u) :
    Summable fun k : ℤ => Real.exp (-(2 * π ^ 2 * u * (k : ℝ) ^ 2)) := by
  have ha : 0 < 1 / (4 * π ^ 2 * u) := by positivity
  refine (summable_exp_neg_sq_int ha).congr fun k => ?_
  congr 2
  field_simp
  ring

theorem summable_eps {u : ℝ} (hu : 0 < u) :
    Summable fun k : ℤ => if k = 0 then 0 else Real.exp (-(2 * π ^ 2 * u * (k : ℝ) ^ 2)) := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) (summable_dual hu)
  · split_ifs
    · exact le_rfl
    · exact (Real.exp_pos _).le
  · split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl

theorem eps_nonneg (u : ℝ) : 0 ≤ eps u :=
  tsum_nonneg fun k => by
    split_ifs
    · exact le_rfl
    · exact (Real.exp_pos _).le

theorem eps_anti {u u' : ℝ} (hu : 0 < u) (h : u ≤ u') : eps u' ≤ eps u := by
  refine (summable_eps (hu.trans_le h)).tsum_le_tsum (fun k => ?_) (summable_eps hu)
  split_ifs
  · exact le_rfl
  · apply Real.exp_le_exp.2
    have : 0 ≤ 2 * π ^ 2 * (k : ℝ) ^ 2 := by positivity
    nlinarith

theorem summable_theta {u : ℝ} (hu : 0 < u) (c : ℝ) :
    Summable fun n : ℤ => Real.exp (-((n : ℝ) - c) ^ 2 / (2 * u)) := by
  have h2 : 0 < 2 * u := by positivity
  refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_)
    ((summable_exp_neg_sq_int h2).mul_left (Real.exp (c ^ 2 / (2 * u))))
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have : c ^ 2 / (2 * u) + -((n : ℝ) ^ 2 / (2 * (2 * u))) - -((n : ℝ) - c) ^ 2 / (2 * u)
      = ((n : ℝ) - 2 * c) ^ 2 / (4 * u) := by
    field_simp
    ring
  have h3 : 0 ≤ ((n : ℝ) - 2 * c) ^ 2 / (4 * u) := by positivity
  linarith

/-- Poisson summation. -/
theorem theta_eq_dual {u : ℝ} (hu : 0 < u) (c : ℝ) :
    (theta u c : ℂ) = (√(2 * π * u) : ℝ) *
      ∑' k : ℤ, (Real.exp (-(2 * π ^ 2 * u * (k : ℝ) ^ 2)) : ℂ) *
        Complex.exp (((2 * π * c * k : ℝ) : ℂ) * Complex.I) := by
  have hpos : 0 < 2 * π * u := by positivity
  have h := Complex.tsum_exp_neg_quadratic (a := ((2 * π * u : ℝ) : ℂ))
    (by rw [Complex.ofReal_re]; exact hpos) (Complex.I * c)
  have hsq : ((2 * π * u : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((√(2 * π * u) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hpos.le]
    norm_num
  have hne : ((√(2 * π * u) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hpos).ne'
  have hL : ∀ k : ℤ, Complex.exp (-π * ((2 * π * u : ℝ) : ℂ) * k ^ 2 + 2 * π * (Complex.I * c) * k)
      = (Real.exp (-(2 * π ^ 2 * u * (k : ℝ) ^ 2)) : ℂ) *
        Complex.exp (((2 * π * c * k : ℝ) : ℂ) * Complex.I) := by
    intro k
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hR : ∀ n : ℤ, Complex.exp (-π / ((2 * π * u : ℝ) : ℂ) * (n + Complex.I * (Complex.I * c)) ^ 2)
      = (Real.exp (-((n : ℝ) - c) ^ 2 / (2 * u)) : ℂ) := by
    intro n
    rw [Complex.ofReal_exp]
    congr 1
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    rw [← mul_assoc Complex.I, Complex.I_mul_I]
    push_cast
    field_simp
    ring
  simp_rw [hL, hR] at h
  rw [h, hsq, theta, Complex.ofReal_tsum, ← mul_assoc, mul_one_div_cancel hne, one_mul]

/-- The dual sum is 1 plus a term of size at most `eps u`. -/
theorem norm_dual_sub_one_le {u : ℝ} (hu : 0 < u) (c : ℝ) :
    ‖(∑' k : ℤ, (Real.exp (-(2 * π ^ 2 * u * (k : ℝ) ^ 2)) : ℂ) *
        Complex.exp (((2 * π * c * k : ℝ) : ℂ) * Complex.I)) - 1‖ ≤ eps u := by
  set f : ℤ → ℂ := fun k => (Real.exp (-(2 * π ^ 2 * u * (k : ℝ) ^ 2)) : ℂ) *
    Complex.exp (((2 * π * c * k : ℝ) : ℂ) * Complex.I) with hf
  have hnorm : ∀ k, ‖f k‖ = Real.exp (-(2 * π ^ 2 * u * (k : ℝ) ^ 2)) := by
    intro k
    rw [hf, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have hs : Summable f := Summable.of_norm ((summable_dual hu).congr fun k => (hnorm k).symm)
  have h0 : f 0 = 1 := by simp [hf]
  rw [hs.tsum_eq_add_tsum_ite 0, h0, add_sub_cancel_left]
  have hn : ∀ k : ℤ, ‖if k = 0 then 0 else f k‖ =
      if k = 0 then 0 else Real.exp (-(2 * π ^ 2 * u * (k : ℝ) ^ 2)) := by
    intro k
    split_ifs
    · exact norm_zero
    · exact hnorm k
  refine (norm_tsum_le_tsum_norm ((summable_eps hu).congr fun k => (hn k).symm)).trans ?_
  simp_rw [hn]
  exact le_rfl

/-- Smoothing of `ℤ` at every centre. -/
theorem abs_theta_sub_le {u : ℝ} (hu : 0 < u) (c : ℝ) :
    |theta u c - √(2 * π * u)| ≤ √(2 * π * u) * eps u := by
  have h := norm_dual_sub_one_le hu c
  have h1 : ((theta u c - √(2 * π * u) : ℝ) : ℂ) = (√(2 * π * u) : ℝ) *
      ((∑' k : ℤ, (Real.exp (-(2 * π ^ 2 * u * (k : ℝ) ^ 2)) : ℂ) *
        Complex.exp (((2 * π * c * k : ℝ) : ℂ) * Complex.I)) - 1) := by
    rw [Complex.ofReal_sub, theta_eq_dual hu]
    ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, h1, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  gcongr

theorem theta_le {u : ℝ} (hu : 0 < u) (c : ℝ) : theta u c ≤ √(2 * π * u) * (1 + eps u) := by
  have := (abs_le.1 (abs_theta_sub_le hu c)).2
  linarith

theorem le_theta {u : ℝ} (hu : 0 < u) (c : ℝ) : √(2 * π * u) * (1 - eps u) ≤ theta u c := by
  have := (abs_le.1 (abs_theta_sub_le hu c)).1
  linarith

/-- At centre 0 the bound is met. -/
theorem theta_zero {u : ℝ} (hu : 0 < u) : theta u 0 = √(2 * π * u) * (1 + eps u) := by
  have h := theta_eq_dual hu 0
  simp only [mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one] at h
  rw [← Complex.ofReal_tsum, ← Complex.ofReal_mul, Complex.ofReal_inj,
    (summable_dual hu).tsum_eq_add_tsum_ite 0] at h
  rw [h, eps]
  simp

/-- A closed bound on `eps u`. -/
theorem eps_le {u : ℝ} (hu : 0 < u) :
    eps u ≤ 2 * Real.exp (-(2 * π ^ 2 * u)) / (1 - Real.exp (-(2 * π ^ 2 * u))) := by
  set q := Real.exp (-(2 * π ^ 2 * u)) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by have : 0 < 2 * π ^ 2 * u := by positivity
                                                linarith)
  have hgeo : HasSum (fun n : ℕ => q ^ (n + 1)) (q / (1 - q)) := by
    have := (hasSum_geometric_of_lt_one hq0 hq1).mul_left q
    simpa [pow_succ', div_eq_mul_inv] using this
  let g : ℤ → ℝ := fun k => if k = 0 then 0 else q ^ k.natAbs
  have h1 : HasSum (fun n : ℕ => g n) (q / (1 - q)) := by
    rw [← hasSum_nat_add_iff' 1]
    have hg : (fun n : ℕ => g ((n + 1 : ℕ) : ℤ)) = fun n => q ^ (n + 1) := by
      ext n
      simp only [g, Int.natAbs_natCast]
      rw [if_neg (by omega)]
    rw [hg]
    simpa [g] using hgeo
  have h2 : HasSum (fun n : ℕ => g (-(n + 1))) (q / (1 - q)) := by
    have hg : (fun n : ℕ => g (-(n + 1))) = fun n => q ^ (n + 1) := by
      ext n
      simp only [g]
      rw [if_neg (by omega)]
      congr 1
    rw [hg]
    exact hgeo
  have h3 : HasSum g (q / (1 - q) + q / (1 - q)) := HasSum.of_nat_of_neg_add_one h1 h2
  have h4 : 2 * q / (1 - q) = q / (1 - q) + q / (1 - q) := by ring
  rw [h4]
  refine hasSum_le (fun k => ?_) (summable_eps hu).hasSum h3
  simp only [g]
  split_ifs with hk
  · exact le_rfl
  · rw [hq, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have hk1 : ((k.natAbs : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : ((k.natAbs : ℕ) : ℤ) ≤ k ^ 2 := Int.natAbs_le_self_sq k
      calc ((k.natAbs : ℕ) : ℝ) = (((k.natAbs : ℕ) : ℤ) : ℝ) := (Int.cast_natCast _).symm
        _ ≤ ((k ^ 2 : ℤ) : ℝ) := Int.cast_le.2 this
        _ = (k : ℝ) ^ 2 := by push_cast; ring
    have : 0 < 2 * π ^ 2 * u := by positivity
    nlinarith

set_option exponentiation.threshold 400 in
/-- `eps u ≤ 2^-280` from variance 10 on. -/
theorem eps_le_of_ten_le {u : ℝ} (hu : 10 ≤ u) : eps u ≤ 1 / 2 ^ 280 := by
  have hu0 : 0 < u := by linarith
  refine (eps_le hu0).trans ?_
  set q := Real.exp (-(2 * π ^ 2 * u)) with hq
  have hπ : 3.14 < π := Real.pi_gt_d2
  have h197 : (197 : ℝ) ≤ 2 * π ^ 2 * u := by nlinarith
  have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hq1 : q ≤ 1 / 2 ^ 282 := by
    calc q ≤ Real.exp (-197) := Real.exp_le_exp.2 (by linarith)
      _ = 1 / Real.exp 1 ^ 197 := by
        rw [← Real.exp_nat_mul, Real.exp_neg]; norm_num
      _ ≤ 1 / (2.7 : ℝ) ^ 197 := by gcongr
      _ ≤ 1 / 2 ^ 282 := by norm_num
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq2 : q ≤ 1 / 2 := hq1.trans (by norm_num)
  rw [div_le_iff₀ (by linarith)]
  have : (1 : ℝ) / 2 ^ 280 = 4 * (1 / 2 ^ 282) := by norm_num
  rw [this]
  nlinarith

theorem theta_pos {u : ℝ} (hu : 0 < u) (c : ℝ) : 0 < theta u c :=
  (summable_theta hu c).tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)

end Common.Smoothing
