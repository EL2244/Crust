import QuantumEngine.SpongePermutationGame
/-! Arithmetic for the second bound of Theorem M(b). -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine.IdealPermModel

open Classical Matrix
theorem root_tail (m n : ℕ) : ∑ j ∈ range n, √((m + j : ℕ) : ℝ) ≤ 2 / 3 * (√((m + n : ℕ) : ℝ) ^ 3 - √(m : ℝ) ^ 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have a := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (m + n))
    have b := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (m + (n + 1)))
    have c : √((m + (n + 1) : ℕ) : ℝ) ^ 2 = √((m + n : ℕ) : ℝ) ^ 2 + 1 := by rw [a, b]; push_cast; ring
    have x0 := Real.sqrt_nonneg ((m + n : ℕ) : ℝ)
    have y0 := Real.sqrt_nonneg ((m + (n + 1) : ℕ) : ℝ)
    generalize √((m + n : ℕ) : ℝ) = x at *
    generalize √((m + (n + 1) : ℕ) : ℝ) = y at *
    have : x = x * (y ^ 2 - x ^ 2) := by rw [c]; ring
    nlinarith [mul_nonneg (sq_nonneg (y - x)) (add_nonneg (add_nonneg y0 y0) x0)]
theorem second {p pc a u a0 u0 : ℝ} {k t₁ t₂ : ℕ} (p0 : 0 ≤ p) (c0 : 0 ≤ pc) (ha : a = √(1.34 * (t₁ + 1) ^ 3 * (p + pc)))
    (hu : u = 1.733 * ∑ j ∈ range (t₂ + 1), √(k * p + (t₁ + j + 1 : ℕ) * pc)) (h0 : a0 = √(1.34 * (t₁ + 1) ^ 3 * p))
    (h1 : u0 = 1.74 * (t₂ + 1) * √(k * p)) :
    a ^ 2 + 6 * a * u + 3 * u ^ 2 ≤ 2 * (a0 ^ 2 + 6 * a0 * u0 + 3 * u0 ^ 2) + 16.1 * ((t₁ + t₂ : ℕ) + 2) ^ 3 * pc ∧
    a0 ^ 2 + 6 * a0 * u0 + 3 * u0 ^ 2 ≤ (2.7 * (t₁ + 1) ^ 3 + 37 * k * (t₂ + 1) ^ 2) * p := by
  have sa : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → √(x + y) ≤ √x + √y := fun {x y} x0 y0 => Real.sqrt_le_iff.2 ⟨by positivity, by
    rw [add_sq, Real.sq_sqrt x0, Real.sq_sqrt y0]; linarith [show 0 ≤ 2 * √x * √y by positivity]⟩
  have cu : ∀ m : ℕ, (√(m : ℝ) ^ 3 * √pc) ^ 2 = m ^ 3 * pc := fun m => by
    rw [mul_pow, ← pow_mul, mul_comm 3 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt c0]
  constructor
  · have a1 : a ≤ a0 + 1.158 * (√((t₁ + 1 : ℕ) : ℝ) ^ 3 * √pc) := by
      rw [ha, h0, mul_add]
      refine (sa (by positivity) (by positivity)).trans (add_le_add le_rfl (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩))
      rw [mul_pow, cu]; push_cast; rw [mul_assoc]; gcongr; norm_num
    have r := mul_le_mul_of_nonneg_right (root_tail (t₁ + 1) (t₂ + 1)) (Real.sqrt_nonneg pc)
    have r0 : 0 ≤ (∑ j ∈ range (t₂ + 1), √((t₁ + 1 + j : ℕ) : ℝ)) * √pc := by positivity
    have u1 : u ≤ u0 + 1.733 * ((∑ j ∈ range (t₂ + 1), √((t₁ + 1 + j : ℕ) : ℝ)) * √pc) := by
      have := sum_le_sum fun j (_ : j ∈ range (t₂ + 1)) => (sa (x := k * p) (y := (t₁ + j + 1 : ℕ) * pc) (by positivity)
        (by positivity)).trans_eq (by rw [Real.sqrt_mul (Nat.cast_nonneg (t₁ + j + 1)), Nat.add_right_comm])
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_mul, Nat.cast_succ] at this
      rw [hu, h1]; linarith [show 0 ≤ ((t₂ : ℝ) + 1) * √(k * p) by positivity]
    have z := cu (t₁ + 1 + (t₂ + 1))
    rw [mul_assoc 16.1, show ((t₁ + t₂ : ℕ) + 2 : ℝ) = (t₁ + 1 + (t₂ + 1) : ℕ) by push_cast; ring, ← z]
    rw [mul_assoc, sub_mul] at r
    have x0 : 0 ≤ √((t₁ + 1 : ℕ) : ℝ) ^ 3 * √pc := by positivity
    have b0 : 0 ≤ a := ha ▸ Real.sqrt_nonneg _
    have b1 : 0 ≤ u := by rw [hu]; positivity
    have b2 : 0 ≤ a0 := h0 ▸ Real.sqrt_nonneg _
    have b3 : 0 ≤ u0 := by rw [h1]; positivity
    clear ha hu h0 h1 z cu sa
    generalize √((t₁ + 1 : ℕ) : ℝ) ^ 3 * √pc = x at *
    generalize √((t₁ + 1 + (t₂ + 1) : ℕ) : ℝ) ^ 3 * √pc = w at *
    generalize (∑ j ∈ range (t₂ + 1), √((t₁ + 1 + j : ℕ) : ℝ)) * √pc = y at *
    have s := pow_le_pow_left₀ (by positivity) (show 1.158 * x + 1.733 * y ≤ 1.158 * w by linarith) 2
    linarith [pow_le_pow_left₀ b0 a1 2, pow_le_pow_left₀ b1 u1 2, mul_le_mul a1 u1 b1 (by positivity), sq_nonneg w, sq_nonneg x,
      sq_nonneg (a0 + u0 - 3 * (1.158 * x + 1.733 * y)), mul_nonneg b2 b3, sq_nonneg u0, mul_nonneg b2 x0]
  · have e1 : a0 ^ 2 = 1.34 * (t₁ + 1) ^ 3 * p := h0 ▸ Real.sq_sqrt (by positivity)
    have e2 : u0 ^ 2 = 1.74 ^ 2 * (t₂ + 1) ^ 2 * (k * p) := by rw [h1, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    linarith [sq_nonneg (a0 - 3 * u0), show (0 : ℝ) ≤ (t₁ + 1) ^ 3 * p by positivity, show (0 : ℝ) ≤ (t₂ + 1) ^ 2 * (k * p) by positivity]

end QueryEngine.IdealPermModel
