import QuantumRewinding.FillProcedure
/-! The number of calls of Test. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

/-- With n least, Test applies Rot at most n − 1 ≤ 1 + 3/√τ times. -/
theorem test_calls {τ : ℝ} (hτ : 0 < τ) : ∃ μ n, TestPar τ μ n ∧ (n : ℝ) - 1 ≤ 1 + 3 / √τ := by
  obtain ⟨μ, n0, m0, m1, e, hn⟩ := test_param hτ
  have ex : ∃ n, μ ^ n ≤ Real.exp (-5) := ⟨n0, hn⟩
  refine ⟨μ, Nat.find ex, ⟨m0, m1, e, Nat.find_spec ex⟩, ?_⟩
  have x0 := Real.sqrt_pos.2 hτ
  by_cases c : Nat.find ex ≤ 2
  · have : (Nat.find ex : ℝ) ≤ 2 := by exact_mod_cast c
    have : 0 ≤ 3 / √τ := by positivity
    linarith
  obtain ⟨m, hm⟩ : ∃ m, Nat.find ex = m + 1 := ⟨Nat.find ex - 1, by omega⟩
  have lt := not_le.1 (Nat.find_min ex (show m < Nat.find ex by omega))
  have m2 : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
  rw [hm]; push_cast
  obtain ⟨t, t1, ht⟩ : ∃ t : ℝ, 1 < t ∧ μ = (t ^ 2)⁻¹ :=
    ⟨(√μ)⁻¹, (one_lt_inv₀ (Real.sqrt_pos.2 m0)).2 (by rw [Real.sqrt_lt' one_pos]; linarith), by
      rw [inv_pow, inv_inv, Real.sq_sqrt m0.le]⟩
  have l := Real.log_lt_log (Real.exp_pos _) lt
  rw [Real.log_exp, Real.log_pow, ht, Real.log_inv, Real.log_pow] at l
  have b := Real.le_log_one_add_of_nonneg (x := t - 1) (by linarith)
  rw [show 1 + (t - 1) = t by ring, div_le_iff₀ (by linarith)] at b
  have sx : √τ = (t ^ 2 - 1) / (2 * t) := by
    rw [Real.sqrt_eq_iff_mul_self_eq hτ.le (div_nonneg (by nlinarith) (by linarith))]
    rw [ht] at e
    have : t ≠ 0 := by linarith
    field_simp at e ⊢
    linarith
  push_cast at l
  have k : m * (2 * (t - 1)) ≤ 2.5 * (t + 1) := by
    have := mul_le_mul_of_nonneg_left b (show (0 : ℝ) ≤ m by linarith)
    nlinarith
  have t5 : t ≤ 5 := by nlinarith
  have : (m : ℝ) - 1 ≤ 3 / √τ := by
    rw [le_div_iff₀ x0, sx, ← mul_div_assoc, div_le_iff₀ (by linarith)]
    have k2 : (m - 1) * (t - 1) ≤ 0.25 * t + 2.25 := by linarith
    have := mul_le_mul_of_nonneg_right k2 (show 0 ≤ t + 1 by linarith)
    nlinarith
  linarith
/-- The parameters of Fill exist with J = ⌈log_(5/4)(2N'/ζ)⌉. -/
theorem fillPar_ex {ν ζ N N' : ℝ} (hν : 0 ≤ ν) (ζ0 : 0 < ζ) (ζ1 : ζ ≤ 1) (N1 : 1 ≤ N') (NN : N' ≤ N) :
    ∃ n C, FillPar ν ζ N N' ⌈Real.logb (5 / 4) (2 * N' / ζ)⌉₊ n C := by
  set J := ⌈Real.logb (5 / 4) (2 * N' / ζ)⌉₊ with hJ
  have a : 1 < 2 * N' / ζ := by rw [lt_div_iff₀ ζ0]; linarith
  have J0 : (0 : ℝ) < J := by exact_mod_cast Nat.ceil_pos.2 (Real.logb_pos (by norm_num) a)
  have N0 : 0 < N := by linarith
  obtain ⟨C, hC⟩ := exists_pow_lt_of_lt_one (show 0 < ζ / (6 * J) by positivity) (show (3 / 4 : ℝ) < 1 by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_ge (Real.pi * (ν + 2) / (ζ / (28 * J * N)))
  refine ⟨n + 2, C, hν, ζ0, ζ1, N1, NN, ?_, ?_, by omega, hC.le⟩
  · rw [← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow (by norm_num) (by linarith)]; exact Nat.le_ceil _
  · have p : 0 < ζ / (28 * J * N) := by positivity
    rw [div_le_iff₀ p] at hn
    rw [div_le_iff₀ (by positivity)]; push_cast; nlinarith

end QuantumRewinding
