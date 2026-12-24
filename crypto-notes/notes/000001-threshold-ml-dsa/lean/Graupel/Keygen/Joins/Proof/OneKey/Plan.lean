import Graupel.Keygen.Joins.Statement.OneKey
/-! # A later game that uses the KEM keys again: the step back -/
noncomputable section
namespace Graupel.Keygen.Links.Joins.OneKey
open Common Common.Channels _root_.Graupel.Keygen.Joins
def Back : Prop := ∀ T N C R (J : Joint (Program.setup T N C R)) (α K₀ P : Type) (κ : Capsule K₀) (σ : Slots)
  (F : Opener κ σ P J.late.Hist α) [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] party G H (B : Ideal.Adversary (ideal F party G H)),
  let B' : Ideal.Adversary (holding F party G H) := retold (X := ideal F party G H) id (fun _ => id) B
  Ideal.chance T N C (ideal F party G H) B ≤ back party G B + Ideal.chance T N C (holding F party G H) B' ∧
    ∀ qH M, Ideal.Counted B qH M → Ideal.Counted B' qH M
end Graupel.Keygen.Links.Joins.OneKey
