import Pingo.Witness.Signs.Shaped

/-! # Pingo: parts whose rests move a nonce by little -/
noncomputable section
namespace Pingo.Honest.Keyed.Coded
open Aimed
/-- `κ` is zero, or it is a constant of at least 5,000 and the rest is one constant of at most `1/512`. -/
def Small (D : ℤ) (x : Part) : Prop :=
  x.kappa = 0 ∨ Level x ∧ 5000 ≤ x.kappa 0 ∧ ∃ n, Scores.scaledRest D x = lone n ∧ 512 * |n| ≤ D
end Pingo.Honest.Keyed.Coded
