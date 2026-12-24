import Aggregate.Readers.Statement
/-! # The quantum errors with no call are under 1 -/
noncomputable section
namespace Refine.Flat.Witness
open Aggregate.Iop.Chains
open Aggregate.Registered (one three)

theorem small (N : NumsFR) (h : ℕ) (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 100) (h1 : ((h:ℝ) * (h * N.lam')) ≤ (1 / 1000) ^ 2) (h2 : (N.r2 : ℝ) * h ^ 2 ≤ (1 / 1000) ^ 2) :
    yFR N 0 0 h x 1 1 ^ 2 < 1 := by
  have z : zFR N 0 h ≤ 1 / 100 := by
    unfold zFR
    have a : √((h:ℝ) * (h * N.lam')) ≤ 1 / 1000 := Real.sqrt_le_iff.2 ⟨by norm_num, h1⟩
    have b : √(N.r2 : ℝ) * h ≤ 1 / 1000 := by
      rw [show (h:ℝ) = √((h:ℝ) ^ 2) from (Real.sqrt_sq (by positivity)).symm, ← Real.sqrt_mul' _ (by positivity)]
      exact Real.sqrt_le_iff.2 ⟨by norm_num, h2⟩
    have c : (1:ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
    have d : √(N.r2 : ℝ) * h / √2 ≤ 1 / 1000 := (div_le_self (by positivity) c).trans b
    simp only [Nat.cast_zero, mul_zero, zero_mul, Real.sqrt_zero, add_zero]
    linarith
  have z0 : 0 ≤ zFR N 0 h := by unfold zFR; positivity
  unfold yFR ampFR
  simp only [Nat.cast_zero, mul_zero, zero_mul, Real.sqrt_zero, add_zero, zero_add]
  rw [Real.sq_sqrt (by positivity)]
  nlinarith
set_option exponentiation.threshold 600 in
theorem quantum_small : Aggregate.Flat.quantumError 1 1 0 0 0 < 1 ∧ Aggregate.Flat.digestQuantumError 1 1 0 0 0 < 1 ∧
    Aggregate.Flat3.quantumError 1 1 0 0 0 < 1 ∧ Aggregate.Registered.quantumError three 1 1 0 0 0 < 1 ∧
    Aggregate.Registered.quantumError one 1 1 0 0 0 < 1 := by
  have e3 : Aggregate.Flat3.nums = ⟨1 / 2 ^ 203, 1 / 2 ^ 512, 1 / 2 ^ 384, 2, 400, 2 ^ 26⟩ := rfl
  have r3 : Aggregate.Registered.nums three = ⟨1 / 2 ^ 203, 1 / 2 ^ 512, 1 / 2 ^ 384, 2, 1024, 2 ^ 30⟩ := rfl
  have r1 : Aggregate.Registered.nums one = ⟨1 / 2 ^ 142, 1 / 2 ^ 512, 1 / 2 ^ 256, 2, 1024, 2 ^ 30⟩ := rfl
  have b3 : three.bits = 203 := rfl
  have b1 : one.bits = 142 := rfl
  unfold Aggregate.Flat3.quantumError Aggregate.Registered.quantumError
  rw [e3, r3, r1, b3, b1]
  refine ⟨small _ _ _ ?_ ?_ ?_ ?_, small _ _ _ ?_ ?_ ?_ ?_, small _ _ _ ?_ ?_ ?_ ?_, small _ _ _ ?_ ?_ ?_ ?_,
    small _ _ _ ?_ ?_ ?_ ?_⟩
  all_goals norm_num [Aggregate.Iop.CompileOuter.nums, NumsFR.lam']

end Refine.Flat.Witness
