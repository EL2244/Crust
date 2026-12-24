import LowerBounds.Joint.Witness.Shares
/-! # An attempt with a uniform key -/
namespace LowerBounds.Joint.Witness
open Finset

/-- In each finite abelian group and for each box, some attempt has a uniform key in the group that shifts the response by itself, and it passes
with the share of the box in the group. -/
theorem pair_built (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (box : Finset G) :
    ∃ L : LocalPair G G Unit, (∀ a, 0 < L.key a ∧ L.shift a = a) ∧ L.box = box ∧ L.rate * Fintype.card G = box.card :=
  have h : IsProb fun _ : G => (1 / Fintype.card G : ℝ) := ⟨fun _ => by positivity, by simp⟩
  ⟨uniformPair _ h id box, fun _ => ⟨by simp [uniformPair, Fintype.card_pos], rfl⟩, rfl, (uniform_pair_tight _ h id box (·.1)).2⟩

end LowerBounds.Joint.Witness
