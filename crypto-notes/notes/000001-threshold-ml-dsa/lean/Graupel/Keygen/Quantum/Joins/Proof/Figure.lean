import Graupel.Keygen.Quantum.Joins.Statement.Late
import Graupel.Keygen.Quantum.Proof.Figures
/-! # The size of the two roots -/
namespace Graupel.Keygen.Quantum.Joins
theorem figure : Figure := fun q d k M x a b c e x0 => by
  obtain ⟨r, s⟩ := Late.figure q d k M a b c e
  have r0 : 0 ≤ Late.root q d k M := by simp only [Late.root, Late.gains, Common.Gains.quantum, smallRange]; positivity
  have s0 : 0 ≤ Late.extra q d k M := by simp only [Late.extra, Late.gains, Common.Gains.quantum]; positivity
  unfold raised
  generalize Late.root q d k M = r' at *
  generalize Late.extra q d k M = s' at *
  have one (y : ℝ) (y0 : 0 ≤ y) : (√(y + s') + r') ^ 2 ≤ (1 + 1 / 2 ^ 20) * y + 1 / 2 ^ 160 := by
    have sq := Real.sq_sqrt (add_nonneg y0 s0)
    have rr : r' ^ 2 ≤ (1 / 2 ^ 91) ^ 2 := pow_le_pow_left₀ r0 r 2
    nlinarith [sq_nonneg (√(y + s') / 2 ^ 10 - 2 ^ 10 * r')]
  have := one x x0
  have := one 0 le_rfl
  rw [zero_add] at this
  linarith
end Graupel.Keygen.Quantum.Joins
