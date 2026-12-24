-- Counterpart under static corruption: `MoulinHelped.Proof.Programs.Batch`.
import MoulinHelped.Adaptive.Static.Proof.Programs.BatchReads
import MoulinHelped.Adaptive.Static.Proof.Programs.BatchUses
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Prog
open Classical Finset Shared.Games Moulin.Proof

theorem shapeBatch : ShapeBatch := by
  intro r y K live hK4 hK hl
  exact ⟨(uses_batching r _ K live hK).mono (by norm_num) le_rfl (by omega) le_rfl (fun _ => le_rfl) fun _ h => h,
    reads_batching r y K live hK4 hl⟩
end MoulinHelped.Adaptive.Prog
