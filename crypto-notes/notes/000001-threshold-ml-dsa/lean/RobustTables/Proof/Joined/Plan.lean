import RobustTables.Statement.Joined.Game

/-! # Joined accounts: the plan of the proof

* `Forms*` proves the claims on the first claim, on `Δ` and on soundness, by the proofs for plain statements with the new first claim.
* `View*` proves the view of joined accounts in the same way.
* `Rows*` shows that the joined rows have the values of the rows for single elements, and counts rows and products.
* `Cleared` proves the claim on entries under an honest coordinator.
* `Game/*` proves the claims on the game from the view, the affine form of `Δ` and the rows for single elements. -/
namespace RobustTables.Groups
open RobustTools

/-- `Δ` is affine: the first half of `JoinedDelta`. -/
def DeltaAffine : Prop := ∀ (G : Checks) (S : Statement G) (t : G.Talk) (c : G.Rg), G.Ok → Checks.Straight (spread S) → Affine (G.forms c) (delta S t c)
/-- The first part reads no first claim, and a plain statement is its own spread. -/
def FirstPart : Prop := ∀ G : Checks, (∀ (S : Statement G) h, part S [] h = Checks.part (spread S) [] h) ∧ ∀ S : G.Statement, spread (fun c => lone (S c)) = S

theorem spread_lone {η K : Type} [CommRing K] (x : Claim η K) : (lone x).spread = x := by
  simp [lone, Grouped.spread, Row.spread, List.map_map, Function.comp_def]
theorem own_lone {η K : Type} [CommRing K] (x : Claim η K) : (lone x).own = x := by
  simp [lone, Grouped.own, List.map_map, Function.comp_def]
theorem firstPart : FirstPart := fun _ => ⟨fun _ _ => rfl, fun S => funext fun c => spread_lone (S c)⟩

end RobustTables.Groups
