import Moulin.Proof.Renyi.LpBase

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Nat

namespace Moulin.Proof.Renyi

namespace LpTwo

lemma split (f : ℕ → ℝ) (q : ℕ) :
    ∑ k ∈ range (2 * q + 1), f k = ∑ j ∈ range (q + 1), f (2 * j) + ∑ j ∈ range q, f (2 * j + 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 2 * (q + 1) + 1 = 2 * q + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (fun j => f (2 * j)) (q + 1), sum_range_succ (fun j => f (2 * j + 1)) q,
      show 2 * (q + 1) = 2 * q + 1 + 1 by ring]
    ring

lemma coeff (q j : ℕ) : (2 * q).choose (2 * j) * (2 * j - 1)‼ ≤ (2 * q - 1) ^ j * q.choose j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have a1 := Nat.choose_succ_right_eq (2 * q) (2 * j)
    have a2 := Nat.choose_succ_right_eq (2 * q) (2 * j + 1)
    have a3 := Nat.choose_succ_right_eq q j
    have a4 : (2 * (j + 1) - 1)‼ = (2 * j + 1) * (2 * j - 1)‼ := by
      rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, Nat.doubleFactorial_add_one]
    have e1 : 2 * q - 2 * j = 2 * (q - j) := by omega
    have e2 : 2 * q - (2 * j + 1) ≤ 2 * q - 1 := by omega
    refine Nat.le_of_mul_le_mul_right (c := 2 * (j + 1)) ?_ (by omega)
    calc (2 * q).choose (2 * (j + 1)) * (2 * (j + 1) - 1)‼ * (2 * (j + 1))
        = ((2 * q).choose (2 * j + 1 + 1) * (2 * j + 1 + 1)) * (2 * j + 1) * (2 * j - 1)‼ := by
          rw [a4, show 2 * (j + 1) = 2 * j + 1 + 1 by ring]; ring
      _ = ((2 * q).choose (2 * j + 1) * (2 * j + 1)) * (2 * q - (2 * j + 1)) * (2 * j - 1)‼ := by
          rw [a2]; ring
      _ = ((2 * q).choose (2 * j) * (2 * j - 1)‼) * (2 * (q - j)) * (2 * q - (2 * j + 1)) := by
          rw [a1, e1]; ring
      _ ≤ ((2 * q - 1) ^ j * q.choose j) * (2 * (q - j)) * (2 * q - 1) := by gcongr
      _ = (2 * q - 1) ^ (j + 1) * (q.choose j * (q - j)) * 2 := by ring
      _ = _ := by rw [← a3]; ring

lemma allMom_id : AllMom γ1 fun y => y := fun p hp => memLp_id_gaussianReal' p hp

lemma moment {q : ℕ} (hq : 1 ≤ q) (a b : ℝ) :
    ∫ y, (a + b * y) ^ (2 * q) ∂γ1 ≤ (a ^ 2 + (2 * q - 1) * b ^ 2) ^ q := by
  have e : ∀ y, (a + b * y) ^ (2 * q) = ∑ k ∈ range (2 * q + 1),
      (b ^ k * a ^ (2 * q - k) * ((2 * q).choose k : ℝ)) * y ^ k := fun y => by
    rw [add_comm a, add_pow]; refine sum_congr rfl fun k _ => ?_; ring
  simp_rw [e]
  rw [integral_finsetSum _ fun k _ => ((allMom_id.pow k).const_mul _).integrable]
  simp_rw [integral_const_mul]
  rw [split]
  simp_rw [(herm_moments _).1, (herm_moments _).2]
  rw [add_comm (a ^ 2), add_pow]
  simp only [mul_zero, sum_const_zero, add_zero]
  refine sum_le_sum fun j hj => ?_
  have hc : (((2 * q).choose (2 * j) : ℝ)) * ((2 * j - 1)‼ : ℝ) ≤ (2 * q - 1 : ℝ) ^ j * q.choose j := by
    have := (Nat.cast_le (α := ℝ)).2 (coeff q j)
    push_cast [Nat.cast_sub (show 1 ≤ 2 * q by omega)] at this
    exact this
  have e1 : 2 * q - 2 * j = 2 * (q - j) := by omega
  rw [e1, pow_mul, pow_mul, mul_pow]
  have := mul_le_mul_of_nonneg_left hc (show 0 ≤ (b ^ 2) ^ j * (a ^ 2) ^ (q - j) by positivity)
  nlinarith

end LpTwo

theorem twoPoint : TwoPointSpec := by
  intro q hq a
  have h1 : (0 : ℝ) ≤ 2 * q - 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hn := nrm_pow_nat (μ := γ1) (n := 2 * q) (even_two_mul q) (by omega) fun y => a 0 + a 1 * y
  have hm := LpTwo.moment hq (a 0) (a 1)
  rw [← hn, pow_mul] at hm
  have := (pow_le_pow_iff_left₀ (sq_nonneg _) (by positivity) (by omega)).1 hm
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, pow_one, mul_one, one_pow,
    one_mul, Real.sq_sqrt h1]
  push_cast at this
  exact this

end Moulin.Proof.Renyi
