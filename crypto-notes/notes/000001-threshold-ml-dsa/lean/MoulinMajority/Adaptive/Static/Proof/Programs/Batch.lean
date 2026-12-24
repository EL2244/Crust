-- Counterpart under static corruption: `MoulinMajority.Proof.Programs.Batch`.
import MoulinMajority.Adaptive.Static.Proof.Programs.BatchReads
import MoulinMajority.Adaptive.Static.Proof.Programs.BatchUses
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Prog
open Classical Finset Shared.Games Moulin.Proof

theorem shapeBatch : ShapeBatch := by
  intro r y K live hK4 hK hl
  exact ⟨(uses_batching r _ K live hK).mono (by norm_num) le_rfl (by omega) le_rfl (fun _ => le_rfl) fun _ h => h,
    reads_batching r y K live hK4 hl⟩
end MoulinMajority.Adaptive.Prog
