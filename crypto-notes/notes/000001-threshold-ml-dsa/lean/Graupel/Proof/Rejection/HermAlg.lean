import Graupel.Proof.Rejection.HermSpec

open Polynomial Finset
open scoped Nat

namespace Mldsa.LawG

lemma derivative_hermite_succ' (k : ℕ) :
    derivative (hermite (k + 1)) = C ((k : ℤ) + 1) * hermite k := by
  induction k with
  | zero => simp
  | succ n ih =>
    have h2 : derivative (derivative (hermite (n + 1))) = C ((n : ℤ) + 1) * derivative (hermite n) := by
      rw [ih]; simp
    rw [hermite_succ (n + 1), derivative_sub, derivative_mul, derivative_X, h2, ih, hermite_succ n]
    simp only [map_add, map_natCast, map_one, Nat.cast_add, Nat.cast_one]
    ring

lemma He_zero' (x : ℝ) : He' 0 x = 1 := by simp [He']
lemma He_one' (x : ℝ) : He' 1 x = x := by simp [He']
lemma He_succ_succ' (k : ℕ) (x : ℝ) : He' (k + 2) x = x * He' (k + 1) x - (k + 1 : ℝ) * He' k x := by
  unfold He'
  rw [hermite_succ (k + 1), derivative_hermite_succ']
  simp

lemma He_succ' (k : ℕ) (x : ℝ) : He' (k + 1) x = x * He' k x - (k : ℝ) * He' (k - 1) x := by
  cases k with
  | zero => simp [He_zero', He_one']
  | succ n => simpa using He_succ_succ' n x

theorem herm_rec : HermSpec.Rec := ⟨He_zero', He_one', He_succ_succ'⟩

theorem herm_deriv : HermSpec.Deriv := by
  intro k x
  have := Polynomial.hasDerivAt_aeval (hermite (k + 1)) x
  rw [derivative_hermite_succ'] at this
  have e : (aeval x (C ((k : ℤ) + 1) * hermite k) : ℝ) = (k + 1 : ℝ) * He' k x := by simp [He']
  rw [e] at this
  exact this

theorem herm_parity : HermSpec.Parity := by
  intro k x
  induction k using Nat.twoStepInduction with
  | zero => simp [He_zero']
  | one => simp [He_one']
  | more n h0 h1 => rw [He_succ_succ', He_succ_succ', h0, h1]; ring

end Mldsa.LawG
