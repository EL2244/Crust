import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.Beside.HandsBAll
/-! # The move beside a corrupt member: ScriptKey -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Moved.ByteMove.Hand.Script
open MoulinHelped.ByteMove
open MoulinHelped.ByteMove.Hand hiding Early' Fits Has KeyRun Kind Late' Plain Sc Sit Tri act all_rounds at' commonOf handB handB_entry handD handKey handOf handOwn handP handSc handW hand_blank hand_ok heard keyRun_zero listOf list_blank listed lvl lvl_next lvl_other lvl_out lvl_self member_hand outOf out_zero ownOf privateOf rosterOf sumOf tH tK
open MoulinHelped.ByteMove.Hand.Script hiding At Kind ListTight Local S0 SumTight Tight Wk alike_own at_succ check_at depthOf done_at earlyB early_of entry_out fit_congr fitted_local hand_deal keys_alike lateB late_congr late_of listOf_eq listOf_out list_one list_zero next_eq on0 out_eq plainOf plain_of stage_at sumForm sumOf_eq tight_at van_padded walk_at wholeB whole_early whole_late widths wk_bind wk_fitted wk_keying wk_listing wk_require wk_spread wk_tagList
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Core
open MoulinHelped.Witness hiding keyReplies2 keyReplies2_nonce make_ok_trio2 th trio trio2_card trio2_inj trio2_le trio2_union trio_ok
open MoulinHelped.Moved.Witness
open MoulinHelped.ByteMove.Run.Script (fol_done)
variable {t : Task Tri}
def wholeB (t : Task Tri) (a b : ℕ → Sit → Message Tri) (n : ℕ) : Sit → Message Tri := if n < passAt t then a n else b (n - passAt t)
theorem whole_early {a b} (n) (u : n < passAt t) : wholeB t a b n = a n := if_pos u
theorem whole_late {a b} (n) : wholeB t a b (passAt t + n) = b n := by rw [wholeB, if_neg (by omega), Nat.add_sub_cancel_left]
theorem entry_out (k : Kind t) {T δ r N κ} {B : ℕ → Sit → Message Tri} (zero : ∀ j c, c ∈ Tri.corrupt → T j c = 0 ∧ T c j = 0) (hB : B 1 = earlyB t T δ r 1) (long : 1 < N) {j : Sit} (hj : j ∈ Tri.members 0)
    (done : Witness.after t j (L t T δ r N) = .done (κ j)) :
    (entryAt t T δ r [] (N - 1) j (κ j)).out = outOf t (plainOf T) (dithOf t δ) B κ j := by
  rw [out_eq k hB hj done]
  simp only [entryAt, show N - 1 + 1 = N by omega, own_ge_twoC t T δ r zero long j k.k]
  simp [passedAfter, k.side]
theorem late_congr {g B q₀ N A q} {own own' : Sit → OutputShares} (e : ∀ j ∈ act t, own j = own' j) (h : Late' t g B own q₀ N A q) :
    Late' t g B own' q₀ N A q := fun j hj => by
  obtain ⟨a, b⟩ := h j hj
  exact ⟨a, fun n u => let ⟨m, k, x, y, z⟩ := b n u; ⟨m, k, x, by rw [← e j hj]; exact y, z⟩⟩
end MoulinHelped.Moved.ByteMove.Hand.Script
namespace MoulinHelped.Moved.ByteMove.Hand
open MoulinHelped.ByteMove
open MoulinHelped.ByteMove.Hand hiding Early' Fits Has KeyRun Kind Late' Plain Sc Sit Tri act all_rounds at' commonOf handB handB_entry handD handKey handOf handOwn handP handSc handW hand_blank hand_ok heard keyRun_zero listOf list_blank listed lvl lvl_next lvl_other lvl_out lvl_self member_hand outOf out_zero ownOf privateOf rosterOf sumOf tH tK
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Core
open MoulinHelped.Witness hiding keyReplies2 keyReplies2_nonce make_ok_trio2 th trio trio2_card trio2_inj trio2_le trio2_union trio_ok
open MoulinHelped.Moved.Witness
open MoulinHelped.ByteMove.Hand.Script hiding At Kind ListTight Local S0 SumTight Tight Wk alike_own at_succ check_at depthOf done_at earlyB early_of entry_out fit_congr fitted_local hand_deal keys_alike lateB late_congr late_of listOf_eq listOf_out list_one list_zero next_eq on0 out_eq plainOf plain_of stage_at sumForm sumOf_eq tight_at van_padded walk_at wholeB whole_early whole_late widths wk_bind wk_fitted wk_keying wk_listing wk_require wk_spread wk_tagList
open MoulinHelped.Moved.ByteMove.Hand.Script
open MoulinHelped.ByteMove.Run.Script (fol_done)
end MoulinHelped.Moved.ByteMove.Hand
