import ExactSeeds.Joined.Witness.SetupMet
import ExactSeeds.Joined.Proof.Deploy
/-! # One deployment among nine holders -/
noncomputable section
namespace ExactSeeds.Joined.Witness
open Classical Finset Function Common

/-- The set-up among nine holders, written for no corrupt holder. -/
def deployment (b : Bool) : Deployment (nine b) :=
  let plus : SeedEngine.Sets (Fin 9) 4 := ⟨{0, 1, 2, 3}, by decide⟩
  ⟨runs b ∅ plus (empty_subset _), setup b ∅ plus (empty_subset _)⟩
/-- **One deployment meets the premises,** at the ring sizes of the design for all counts within the caps. Under each pair of sets
its inputs name a batch whose 32 attempts carry kept parts. -/
theorem deployed_met (b : Bool) : (deployment b).Ok (q ^ 11) ∧ (∀ n, Capped n → Sized (deployment b).J 256 n) ∧
    ∀ C U, C ⊆ U.1 → ∀ A new n, ∃ x r, ((deployment b).under C U A).request x new (fun _ => some n) = some r ∧
      r.attempts = (List.range 32).map fun i => ((n, i), (new, i)) := by
  have ok : (deployment b).Ok (q ^ 11) := ⟨runs_fits .., fun _ => setup_fits ..⟩
  refine ⟨ok, fun n h => ⟨fun A => ⟨(setup_rings ..).1, (setup_rings ..).2, le_of_eq_of_le ?_ h.batch.1, h.batch.2.1, h.batch.2.2.1,
    h.batch.2.2.2, (by decide : 10 ≤ 2 ^ 32)⟩, ⟨runs_sized .., h.runs⟩, rfl, (by decide : 4 ≤ 12)⟩, fun C U within A new n => ?_⟩
  · exact congrArg (n.batch.hashes + · * n.batch.steps) (by decide : 2 + (Fintype.card (Fin 9) + 1) * SeedEngine.parts 28 = 4062)
  · obtain ⟨r, e, z⟩ := carried_met b ∅ ⟨{0, 1, 2, 3}, by decide⟩ (empty_subset _) A 0 0 0 new n
    exact ⟨_, r, ((((Proof.deploys _ _ _ ok).1 C U within).2.1 A).2.2 _ _ _).trans e, z⟩
end ExactSeeds.Joined.Witness
