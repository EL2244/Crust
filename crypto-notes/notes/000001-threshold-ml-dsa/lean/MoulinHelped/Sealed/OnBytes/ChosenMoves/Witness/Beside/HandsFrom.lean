import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.Beside.HandsAll
/-! # The move beside a corrupt member: HandsFrom -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Moved.Witness
open MoulinHelped.Witness hiding keyReplies2 keyReplies2_nonce make_ok_trio2 th trio trio2_card trio2_inj trio2_le trio2_union trio_ok
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
theorem make_ok_trio2 : (Task.keygen 0 : Task (trio 2)).Ok :=
  ⟨subset_rfl, ⟨⟨0, by decide⟩, by decide⟩, by show (trio 2).threshold 0 ≤ #((trio 2).members 0); rw [trio2_card]; rfl, trivial⟩
end MoulinHelped.Moved.Witness
