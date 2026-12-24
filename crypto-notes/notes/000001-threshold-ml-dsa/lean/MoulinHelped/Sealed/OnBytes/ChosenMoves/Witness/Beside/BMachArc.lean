import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.Beside.BMachTable
/-! # The move beside a corrupt member: BMachArc -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Moved.ByteMove.Hand.Mach
open MoulinHelped.ByteMove
open MoulinHelped.ByteMove.Hand hiding Early' Fits Has KeyRun Kind Late' Plain Sc Sit Tri act all_rounds at' commonOf handB handB_entry handD handKey handOf handOwn handP handSc handW hand_blank hand_ok heard keyRun_zero listOf list_blank listed lvl lvl_next lvl_other lvl_out lvl_self member_hand outOf out_zero ownOf privateOf rosterOf sumOf tH tK
open MoulinHelped.ByteMove.Hand.Mach hiding act_tK e3 e3_of gs2 on_zero_iff pad_zero point_e3 prf2 seatAt serve_pad serve_spot spot_zero
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinHelped.ByteMove.Wit
open MoulinHelped.Witness hiding keyReplies2 keyReplies2_nonce make_ok_trio2 th trio trio2_card trio2_inj trio2_le trio2_union trio_ok
open MoulinHelped.Moved.Witness
open MoulinHelped.ByteMove.Hand (kit machTab side machs_vwalk_bind namedOf)
open MoulinHelped.Moved.ByteMove.Hand (Tri Sit Plain act tK tH)
theorem on_zero_iff (j : Sit) : j ∈ Tri.members 0 ↔ j.val < 3 := by
  simp only [Setup.members, mem_filter, mem_univ, true_and]; show j.val / 3 = 0 ↔ _; omega
theorem e3_of {j : Sit} (hj : j ∈ Tri.members 0) : e3 ⟨j.val, (on_zero_iff j).1 hj⟩ = j := rfl
theorem point_e3 (a : Fin 3) : Tri.point (e3 a) = a.val + 1 := by
  show a.val % 3 + 1 = _; have := a.2; omega
theorem act_tK : act tK = Tri.members 0 := by simp [act, Task.parties, Task.receivers]
end MoulinHelped.Moved.ByteMove.Hand.Mach
