import Refine.Frazil.Proof.Tables.Levers.Shaped
/-! # The masses of the deeper tables -/
namespace Refine.Frazil.Tables.Proof
open Aeneas Aeneas.Std Rust Finset
open _root_.MoulinTables.Run.Rows (weight)

/-- The masses of rows, of cells, and of the 17 own rows in both halves. -/
def rowMass (l : List ℕ) (a t m : ℕ) : ℕ := (l.zipIdx.map fun x => if x.1 = m then weight t (x.2 / 2 ^ a) else 0).sum
def cellMass (l : List (ℕ × ℕ)) (t m : ℕ) : ℕ := (l.zipIdx.map fun x => (if x.2 = m then x.1.1 else 0) + if x.1.2 = m then 2 ^ t - x.1.1 else 0).sum
def halfAt (own halves : List ℕ) (a : ℕ) (β : Bool) (G y : ℕ) : ℕ := if y = 0 ∧ β then halves[G]! else own[2 ^ a * G + y]!
def ownMass (own halves : List ℕ) (a : ℕ) (β : Bool) (m : ℕ) : ℕ :=
  ∑ G ∈ range 17, ∑ y ∈ range (2 ^ a), if halfAt own halves a β G y = m then weight 17 G else 0
/-- The test on masses, for a + 2 bits and s + 17 rows. -/
def MassOk (a s : ℕ) (x : Listing) : Prop := let n := 2 ^ (a + 2) - 1
  ∑ m ∈ range (n + 1), rowMass (nats x.2.2.1) (a + 1) s m = 2 ^ (a + 1 + s) ∧
  ∑ m ∈ range (n + 1), cellMass (pairs x.2.2.2.2) (s + 16) m = 2 ^ (a + 2 + (s + 16)) ∧
  (∀ β, ∀ G < 17, ∀ y < 2 ^ a, halfAt (nats x.1) (nats x.2.1) a β G y < n + 1) ∧
  ∀ m < n + 1, cellMass (pairs x.2.2.2.2) (s + 16) m =
    rowMass (nats x.2.2.1) (a + 1) s m + 2 ^ s * (ownMass (nats x.1) (nats x.2.1) a false m + ownMass (nats x.1) (nats x.2.1) a true m)
instance (a s x) : Decidable (MassOk a s x) := by unfold MassOk; infer_instance
theorem masses_ok : ∀ l ∈ [wholeLists, halfLists, smallWholeLists, smallHalfLists], ∀ x ∈ l.zipIdx, MassOk (2 + x.2) (35 + 12 * x.2) x.1 := by
  decide +kernel

end Refine.Frazil.Tables.Proof
