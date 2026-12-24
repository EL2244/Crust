import Glaze.Centred.Game.Statement.Honest
-- A copy of `Glaze.Game.Witness.Defs` for lists of rows, files and three widths.
/-! # Glaze: a rotation and a dealer for the witnesses -/
noncomputable section
namespace Glaze.Game.Witness
open Common hiding Vec
open Finset

/-- The rotation that turns nothing. -/
def still : Rotation := ⟨Unit, pure (), fun _ => .refl ℝ _, fun _ i j => if i = j then 2 ^ 40 else 0⟩
/-- A constant `κ`. -/
def flat : Fin 128 → ℤ := fun t => if t = 0 then 2000 else 0
/-- The dealer that tests whole shares with a constant `κ`, and whose check is the key check itself on the list `L`, for the rows `size`. -/
def dealer (ρ : Row) (L : Finset (Party ρ) → ℕ → Prop) (size : ℕ → Size := fun _ => ρ.size) : Dealer ρ where
  cut _ _ _ := 0
  shape _ _ := flat
  pass d := ∀ S r, #S = (size r).T' → L S r → ∀ i ∈ S, ((ρ.sized (size r)).checked ((d.heldBy i).share S i - 0) flat).Passes 49 44.76 0.0159925
  listed := L
  size := size

end Glaze.Game.Witness
