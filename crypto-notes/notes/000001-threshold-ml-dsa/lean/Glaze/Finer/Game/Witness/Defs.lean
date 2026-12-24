import Glaze.Finer.Game.Statement.Honest
-- A copy of `Glaze.Game.Witness.Defs` for cells of 11 bits and more signers.
/-! # Glaze: a rotation and a dealer for the witnesses -/
noncomputable section
namespace Glaze.Game.Witness
open Common hiding Vec
open Finset

/-- The rotation that turns nothing. -/
def still : Rotation := ⟨Unit, pure (), fun _ => .refl ℝ _, fun _ i j => if i = j then 2 ^ 40 else 0⟩
/-- A constant `κ`. -/
def flat : Fin 128 → ℤ := fun t => if t = 0 then 2000 else 0
/-- The dealer that tests whole shares with a constant `κ`, and whose check is the key check itself on the sets of the list `L`. -/
def dealer (ρ : Row) (L : Finset (Party ρ) → Prop) : Dealer ρ where
  cut _ _ _ := 0
  shape _ := flat
  pass d := ∀ S, #S = ρ.T' → L S → ∀ i ∈ S, (ρ.checked ((d.heldBy i).share S i - 0) flat).Passes 49 44.76 0.0159925
  listed := L

end Glaze.Game.Witness
