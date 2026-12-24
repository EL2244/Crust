import Quantum.Proof.RangePlan
/-! # The product of j² / |i² - j²| over j ≠ i -/
noncomputable section
namespace Quantum.Range.Poly
open Finset Nat

theorem low_prod (i : ℕ) : ∀ m t : ℕ, i = m + 1 + t →
    ∏ j ∈ Icc 1 m, (j : ℝ) ^ 2 / |(i : ℝ) ^ 2 - j ^ 2| = m ! ^ 2 * t ! * i ! / ((m + t)! * (i + m)!) := by
  intro m
  induction m with
  | zero =>
    intro t _
    have h1 : (t ! : ℝ) ≠ 0 := by positivity
    have h2 : (i ! : ℝ) ≠ 0 := by positivity
    simp only [zero_add, add_zero, factorial_zero]
    rw [Icc_eq_empty (by omega), prod_empty]; field_simp; simp
  | succ m ih =>
    intro t h
    rw [prod_Icc_succ_top (by omega), ih (t + 1) (by omega)]
    have hi : (i : ℝ) = m + 2 + t := by rw [h]; push_cast; ring
    have e : |(i : ℝ) ^ 2 - ((m + 1 : ℕ) : ℝ) ^ 2| = (t + 1) * (i + m + 1) := by
      rw [abs_of_nonneg] <;> push_cast <;> rw [hi]
      · ring
      · have : (0 : ℝ) ≤ m := by positivity
        have : (0 : ℝ) ≤ t := by positivity
        nlinarith
    rw [e, show m + (t + 1) = m + 1 + t by ring, show i + (m + 1) = i + m + 1 by ring, factorial_succ (i + m),
      factorial_succ m, factorial_succ t]
    push_cast
    field_simp

theorem full_prod (i : ℕ) (hi : 1 ≤ i) (n : ℕ) :
    ∏ j ∈ (Icc 1 (i + n)).erase i, (j : ℝ) ^ 2 / |(i : ℝ) ^ 2 - j ^ 2| = 2 * ((i + n)! ^ 2 / (n ! * (i + n + i)!)) := by
  induction n with
  | zero =>
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    have e : (Icc 1 (m + 1 + 0)).erase (m + 1) = Icc 1 m := by ext j; simp
    rw [e, low_prod (m + 1) m 0 rfl, show m + 1 + 0 + (m + 1) = m + 1 + m + 1 by ring, factorial_succ (m + 1 + m)]
    simp only [add_zero, factorial_zero, factorial_succ m]
    push_cast
    field_simp
    ring
  | succ n ih =>
    have e : (Icc 1 (i + (n + 1))).erase i = insert (i + n + 1) ((Icc 1 (i + n)).erase i) := by ext j; simp; omega
    rw [e, prod_insert (by simp), ih]
    have e2 : |(i : ℝ) ^ 2 - ((i + n + 1 : ℕ) : ℝ) ^ 2| = (n + 1) * (i + n + i + 1) := by
      rw [abs_sub_comm, abs_of_nonneg] <;> push_cast
      · ring
      · have : (0 : ℝ) ≤ i := by positivity
        have : (0 : ℝ) ≤ n := by positivity
        nlinarith
    rw [e2, show i + (n + 1) + i = i + n + i + 1 by ring, show i + (n + 1) = i + n + 1 by ring,
      factorial_succ (i + n + i), factorial_succ (i + n), factorial_succ n]
    push_cast
    field_simp

theorem ratio_le (d : ℕ) : ∀ i n : ℕ, d = i + n → 1 ≤ d →
    (d ! : ℝ) ^ 2 / (n ! * (d + i)!) ≤ Real.exp (-(i ^ 2 / (d + i))) := by
  intro i
  induction i with
  | zero =>
    intro n h _
    obtain rfl : d = n := by omega
    have h1 : (d ! : ℝ) ≠ 0 := by positivity
    simp only [add_zero, cast_zero]
    rw [show (d ! : ℝ) ^ 2 / (d ! * d !) = 1 by field_simp]; simp
  | succ i ih =>
    intro n h hd
    have h0 := ih (n + 1) (by omega) hd
    have hd' : (d : ℝ) = i + 1 + n := by rw [h]; push_cast; ring
    have d1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have i0 : (0 : ℝ) ≤ i := by positivity
    have e : (d ! : ℝ) ^ 2 / (n ! * (d + (i + 1))!) =
        (d ! : ℝ) ^ 2 / ((n + 1)! * (d + i)!) * (-((2 * i + 1) / (d + i + 1)) + 1) := by
      rw [← add_assoc, factorial_succ (d + i), factorial_succ n]
      push_cast
      have : (n : ℝ) + 1 = d - i := by linarith
      rw [this]
      have : (d : ℝ) - i ≠ 0 := by have : (0 : ℝ) ≤ n := by positivity
                                   linarith
      field_simp
      ring
    have pos : 0 ≤ -((2 * i + 1) / (d + i + 1 : ℝ)) + 1 := by
      have : (2 * i + 1) / (d + i + 1 : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (0 : ℝ) ≤ n := by positivity
        linarith
      linarith
    rw [e]
    refine (mul_le_mul h0 (Real.add_one_le_exp _) pos (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have : (i : ℝ) ^ 2 / (d + i + 1) ≤ i ^ 2 / (d + i) := div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have e3 : ((i + 1 : ℕ) : ℝ) ^ 2 / (d + (i + 1 : ℕ)) = i ^ 2 / (d + i + 1) + (2 * i + 1) / (d + i + 1) := by
      push_cast; rw [← add_assoc]; field_simp; ring
    rw [e3]; linarith

theorem beta_le (d i : ℕ) (hi : i ∈ Icc 1 d) :
    ∏ j ∈ (Icc 1 d).erase i, (j : ℝ) ^ 2 / |(i : ℝ) ^ 2 - j ^ 2| ≤ 2 * Real.exp (-(i ^ 2 / (d + i))) := by
  obtain ⟨h1, h2⟩ := mem_Icc.1 hi
  obtain ⟨n, rfl⟩ : ∃ n, d = i + n := ⟨d - i, by omega⟩
  rw [full_prod i h1 n]
  exact mul_le_mul_of_nonneg_left (ratio_le (i + n) i n rfl (by omega)) (by norm_num)
end Quantum.Range.Poly
