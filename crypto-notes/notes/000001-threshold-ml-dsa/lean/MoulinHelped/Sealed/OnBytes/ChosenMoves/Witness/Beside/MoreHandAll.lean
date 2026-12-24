import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.Beside.StoresScript
/-! # The move beside a corrupt member: MoreHandAll -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Moved.Witness.More
open MoulinHelped.Witness hiding keyReplies2 keyReplies2_nonce make_ok_trio2 th trio trio2_card trio2_inj trio2_le trio2_union trio_ok
open MoulinHelped.Witness.More hiding th_ok
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
variable {g : Oracles} {key : KeyInfo}
theorem th_ok (h : key.committee = 0) : (th key).Ok := by
  refine ⟨by show (trio 2).members 0 ⊆ (trio 2).members key.committee; rw [h],
    make_ok_trio2.2.1, ?_, ?_⟩
  · show (trio 2).threshold key.committee ≤ #((trio 2).members 0); rw [trio2_card]; rfl
  · exact ⟨by simp [h], rfl, ⟨⟨3, by decide⟩, by decide⟩⟩
end MoulinHelped.Moved.Witness.More
