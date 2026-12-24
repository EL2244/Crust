import Glaze.Proof.OneView
import Glaze.Witness.Verifiers

/-! # One signer that checks all other proofs: a release, and why replies in honest names must be bound -/
noncomputable section
namespace Glaze.Witness
open Finset Glaze

/-- Three cheaters among four members, with true lists. -/
def alone := sceneOf {0, 1, 2} id (entriesOf 3 4) 6 fun _ j => if j = 0 then 0 else 1

/-- **A release.** The one honest member checks the three other proofs, all premises of `OneView` hold, and its total is
true. -/
theorem alone_meets : alone.cheaters.card = 3 ∧ alone.Honest ∧ alone.Sound ∧ alone.OwnPairs 3 ∧ alone.Passes (4 - 1) 3 ∧
    alone.TotalAt 3 := by
  have own : alone.OwnPairs 3 := fun j hj h => ownStatement _ _ _ _ _ 3 j hj h
  have pass : alone.Passes (4 - 1) 3 := (passes_iff _ _ _ _ _ _ _).2 (by decide)
  refine ⟨by decide, honest _ _ _ _ _, sound _ _ _ _ _, own, pass,
    Proof.oneView 4 _ _ _ _ _ alone (honest _ _ _ _ _) (sound _ _ _ _ _) 3 (by decide) own pass rfl fun h => h.1 ?_⟩
  show (entriesOf 3 4).off.1 = 0
  decide

/-- No cheater. The list is false at the place of member 0, and replies in honest names are accepted unread. -/
def unbound : Scene 4 F7 Unit Unit Unit (View 4 F7 Unit Unit Unit) :=
  { sceneOf ∅ id (entriesOf 3 4) 3 (fun _ j => if j = 0 then 4 else 1) with accepts := fun _ _ => True }

/-- **Control: replies in honest names.** Without `OwnPairs`, member 3 passes all checks on a false total. -/
theorem own_pairs_needed : unbound.Honest ∧ unbound.Sound ∧ unbound.Passes (4 - 1) 3 ∧
    unbound.linkAt 3 = (unbound.entriesAt 3).link (unbound.tossAt 3) ∧
    ¬ Fits (unbound.entriesAt 3).off (unbound.tossAt 3) ∧ ¬ unbound.TotalAt 3 := by
  refine ⟨fun _ _ => rfl, fun _ _ j hj => absurd hj (notMem_empty j), ⟨?_, ?_, ?_, fun _ _ => trivial⟩, rfl,
    fun h => h.1 ?_, ?_⟩
  · show (entriesOf 3 4).pair two 3 (if (3 : ZMod 4) = 0 then 4 else 1) = (entriesOf 3 4).pair two 3 1
    rw [if_neg (by decide)]
  · show ∑ j, ((entriesOf 3 4).pair two j (if j = 0 then 4 else 1)).2 = (entriesOf 3 4).link two
    decide
  · show ∑ j, ((entriesOf 3 4).pair two j (if j = 0 then 4 else 1)).1 = 3
    decide
  · show (entriesOf 3 4).off.1 = 0
    decide
  · rintro ⟨θ, h1, -, h3, -⟩
    have e : θ = fun _ => 1 := funext fun j => h1 j (notMem_empty j)
    rw [e] at h3
    revert h3
    show ∑ j, ((entriesOf 3 4).pair two j (if j = 0 then 4 else 1)).1 ≠ ∑ _j : ZMod 4, (1 : F7) + 3
    decide

end Glaze.Witness
