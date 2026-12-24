import Model.Smooth.Vec
set_option linter.unusedSectionVars false
namespace Sm
open Lean.Grind Sig Sig.Exp
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo tsum

theorem tangent_pow {x l : ℝ} (hx : 0 ≤ x) (hl : 0 ≤ l) (n : Nat) :
    ((n : ℝ) + 1) * l ^ n * x ≤ x ^ (n + 1) + (n : ℝ) * l ^ (n + 1) := by
  induction n with
  | zero => rw [Semiring.pow_succ, Semiring.pow_zero, Semiring.pow_zero, Noise.cast_zero]; grind
  | succ n ih =>
    have mono : 0 ≤ (x - l) * (x ^ (n + 1) - l ^ (n + 1)) := by
      rcases Std.le_total (a := x) (b := l) with h | h
      · have a := pow_le_pow_left' hx h (n + 1)
        have := Noise.mul_nonneg' (a := l - x) (b := l ^ (n + 1) - x ^ (n + 1)) (by grind) (by grind)
        grind
      · have a := pow_le_pow_left' hl h (n + 1)
        exact Noise.mul_nonneg' (by grind) (by grind)
    have k := Noise.mul_le_left hl ih
    rw [Noise.cast_add, Noise.cast_one, Semiring.pow_succ x (n + 1), Semiring.pow_succ l (n + 1)]
    rw [Semiring.pow_succ l n] at *
    generalize x ^ (n + 1) = X at *
    generalize l ^ n = L at *
    grind

theorem tangent_ratio {x y l : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hl : 0 ≤ l) (n : Nat) :
    ((n : ℝ) + 1) * l ^ n * x ≤ x ^ (n + 1) / y ^ n + (n : ℝ) * l ^ (n + 1) * y := by
  have iy := Noise.inv_pos' hy
  have my := Field.mul_inv_cancel (a := y) (by grind)
  have t := tangent_pow (x := x * y⁻¹) (Noise.mul_nonneg' hx (by grind)) hl n
  have k := Noise.mul_le_left (c := y) (by grind) t
  have e : x ^ (n + 1) / y ^ n = y * (x * y⁻¹) ^ (n + 1) := by
    have p := Noise.pow_mul_inv_pow (a := y) (by grind) n
    have h0 : y ^ n ≠ 0 := by have := Noise.pow_pos' hy n; grind
    have q : (y ^ n)⁻¹ = y⁻¹ ^ n := by
      have := Field.mul_inv_cancel h0
      generalize (y ^ n)⁻¹ = a at *
      generalize y⁻¹ ^ n = b at *
      generalize y ^ n = c at *
      calc a = (c * b) * a := by rw [p, Semiring.one_mul]
        _ = (c * a) * b := by grind
        _ = b := by rw [this, Semiring.one_mul]
    rw [Field.div_eq_mul_inv, q, CommSemiring.mul_pow, Semiring.pow_succ y⁻¹ n]
    generalize y⁻¹ ^ n = b at *
    generalize x ^ (n + 1) = X at *
    generalize y⁻¹ = j at *
    grind
  rw [e]
  generalize (x * y⁻¹) ^ (n + 1) = Z at *
  generalize l ^ n = L at *
  generalize l ^ (n + 1) = L' at *
  generalize y⁻¹ = j at *
  have e2 : y * (((n : ℝ) + 1) * L * (x * j)) = ((n : ℝ) + 1) * L * x * (y * j) := by grind
  rw [e2, my] at k
  grind

end Sm
