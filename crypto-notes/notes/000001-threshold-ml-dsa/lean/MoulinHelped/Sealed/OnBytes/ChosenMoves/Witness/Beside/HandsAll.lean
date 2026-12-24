import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.Beside.Steps
/-! # The move beside a corrupt member: HandsAll -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Moved.Witness
open MoulinHelped.Witness hiding keyReplies2 keyReplies2_nonce make_ok_trio2 th trio trio2_card trio2_inj trio2_le trio2_union trio_ok
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
abbrev th (key : KeyInfo) : Task (trio 2) := .reshare ((trio 2).members 0) key 1
theorem trio2_union : (trio 2).members 0 ∪ (trio 2).members 1 = univ := by decide
theorem trio2_card : #((trio 2).members 0) = 3 := by decide
end MoulinHelped.Moved.Witness
