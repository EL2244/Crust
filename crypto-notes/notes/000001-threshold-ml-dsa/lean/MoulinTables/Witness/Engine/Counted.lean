import MoulinTables.Witness.Engine.Deployed
import MoulinTables.Proof.Engine.Circuits

/-! # The rows, with counted circuits -/
noncomputable section
namespace MoulinTables.Run.Witness
open Common Finset SeedEngine Frame
open MoulinCores (bits)
open MoulinTables.Witness (large)

/-- The circuits of `CircuitsCounted`. -/
def counted : Gates :=
  ⟨circuitsCounted.1.choose, circuitsCounted.2.1.choose, circuitsCounted.2.2.choose,
    circuitsCounted.1.choose_spec.1, circuitsCounted.2.1.choose_spec.1, circuitsCounted.2.2.choose_spec.1⟩
/-- **All premises hold together,** with counted circuits, on one slot and on nine, in one deployment for all pairs of sets. -/
theorem joined_rows : ∀ κ ∈ [1, 9], ∃ F : Frame large, (F.wide.Counted 55 70 60 ∧ F.narrow.Counted 63 95 70 ∧ F.kit.Counted) ∧ Sized F ∧
    Fintype.card F.R.Slot = κ ∧ ∀ read, ∃ plan, Deployment.Ok (F := F) ⟨plan, read⟩ (2 ^ 256) (bits 256) ∧
      ∀ (C : Finset large.Party) (C' : Sets large.Party large.f), C ⊆ C'.1 → Joined (Deployment.rules C C' ⟨plan, read⟩) (2 ^ 256) (bits 256) := by
  have cnt {F : Frame large} (a : F.wide = counted.wide ∧ F.narrow = counted.narrow ∧ F.kit = counted.kit) :
      F.wide.Counted 55 70 60 ∧ F.narrow.Counted 63 95 70 ∧ F.kit.Counted := by
    rw [a.1, a.2.1, a.2.2]
    exact ⟨circuitsCounted.1.choose_spec.2, circuitsCounted.2.1.choose_spec.2, circuitsCounted.2.2.choose_spec.2⟩
  intro κ h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · obtain ⟨F, a, b, c, d⟩ := deployed_one counted
    exact ⟨F, cnt a, b, c, fun read => (d read).imp fun _ ok => ⟨ok, (deploys _ _ _ _ _ ok).1⟩⟩
  · obtain ⟨F, a, b, c, d⟩ := deployed_nine counted
    exact ⟨F, cnt a, b, c, fun read => (d read).imp fun _ ok => ⟨ok.1, (deploys _ _ _ _ _ ok.1).1⟩⟩

end MoulinTables.Run.Witness
