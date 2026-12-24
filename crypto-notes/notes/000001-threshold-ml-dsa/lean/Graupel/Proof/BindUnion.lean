import Graupel.Proof.BindCount
noncomputable section
namespace Graupel.Proof.Bind
open Classical Finset Graupel.Reshare.Range
open Common (unif each mean ind)
open scoped ENNReal

theorem nat_pow_le {a : ℕ} {e : ℝ} (h : (a : ℝ) ≤ 2 ^ e) (k : ℕ) : ((a ^ k : ℕ) : ℝ≥0∞) ≤ 2 ^ (e * k) := by
  have := nat_le_ennreal (x := 1) (by rwa [mul_one])
  rw [ENNReal.ofReal_one, mul_one] at this
  rw [Nat.cast_pow, ENNReal.rpow_mul, ENNReal.rpow_natCast]
  exact pow_le_pow_left' this k
theorem mul_le_rpow {x y : ℝ≥0∞} {a b : ℝ} (hx : x ≤ 2 ^ a) (hy : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) := by
  rw [ENNReal.rpow_add _ _ (by simp) (by simp)]; exact mul_le_mul' hx hy
theorem chance_never {α : Type} (p : PMF α) {E : α → Prop} (h : ∀ x, ¬ E x) (c : ℝ≥0∞) : chance p E ≤ c := by
  simp [chance, h]

end Graupel.Proof.Bind
