import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.Beside.WalkReply
/-! # The move beside a corrupt member: WalkAll -/
open MoulinMajority.Approvals
noncomputable section
namespace MoulinMajority.Moved.ByteMove.Hand.Walk
open MoulinMajority.ByteMove
open MoulinMajority.ByteMove.Hand hiding Early' Fits Has KeyRun Kind Late' Plain Sc Sit Tri act all_rounds at' commonOf handB handB_entry handOf handOwn handP handSc handW hand_blank hand_ok heard keyRun_zero listOf list_blank listed lvl lvl_next lvl_other lvl_out lvl_self member_hand outOf out_zero ownOf privateOf rosterOf sumOf tH tK
open MoulinMajority.ByteMove.Hand.Walk hiding First Shape audits_plain bytesAt cands_plain common_eq csAt cs_keys cutOf cut_eq find_eq find_seats handed_eq heard_eq listed_eq listed_first listed_late lone mem_act mem_ps pieceAt private_eq ps_find shape sort0 sort1 spreads st
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Byte
open MoulinMajority.Approvals (Path Does hashOf keyOf)
open MoulinMajority.Linking.Keep (openRest short_parts)
def st (n : Fin 6) : Sit := n
theorem sort0 : (Tri.members 0).sort (· ≤ ·) = [st 0, st 1, st 2] := by
  rw [show Tri.members 0 = [st 0, st 1, st 2].toFinset by decide]; exact (List.toFinset_sort _ (by decide)).2 (by decide)
theorem sort1 : (Tri.members 1).sort (· ≤ ·) = [st 3, st 4, st 5] := by
  rw [show Tri.members 1 = [st 3, st 4, st 5].toFinset by decide]; exact (List.toFinset_sort _ (by decide)).2 (by decide)
end MoulinMajority.Moved.ByteMove.Hand.Walk
