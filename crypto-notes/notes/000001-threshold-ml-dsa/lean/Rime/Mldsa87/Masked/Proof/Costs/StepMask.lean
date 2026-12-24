import Rime.Mldsa87.Masked.Proof.Costs.Plan
import Rime.Mldsa87.Masked.Proof.Sessions.CountWorks
import Rime.Mldsa87.Proof.Costs.StepBase
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Costs
open Classical Function Shared.Games Common Rime.Mldsa87.Costs Rime.Mldsa87.MaskedForm.Masked
variable {ρ : Row} {W : World ρ.n}
theorem masked_settles {c : Ask (setting ρ W) (Masked.Point ρ W) → Bool} {b : ℕ} (g a room) (x : Masked.Req ρ W) (l)
    (h : Law.Calls c Masked.offer b) :
    Settles c room b (Share.work ρ) (rankOf l.other) (Masked.step g a room x l) (rankOf ·.2.1.other) (·.2.2) := by
  have u := calls_any (Share.calls_signer g a room x l) c
  obtain ⟨o, other⟩ := l
  cases x with
  | offer =>
    simp only [Masked.step] at u ⊢
    split_ifs with e
    · exact settles_offer e (calls_add (m := 0) h fun _ => trivial) (leaves_then fun _ => ⟨rfl, rfl⟩)
    · exact settles_idle rfl rfl
  | commit u₀ salt =>
    simp only [Masked.step] at u ⊢
    split_ifs at u ⊢ with e
    · refine settles_busy u (leaves_then fun v => ?_) (.inr e.2.2)
      split_ifs
      · exact leaves_then fun _ => (paid_token e.2.1 e.2.2 (Nat.le_add_left ..)).1
      · exact (paid_token e.2.1 e.2.2 (Nat.le_add_right ..)).2
    · exact settles_idle rfl rfl
  | reveal u₀ S cms sealed ctx M =>
    rcases other with _ | ⟨k, _ | c'⟩
    · exact settles_idle rfl rfl
    · simp only [Masked.step] at u ⊢
      split_ifs at u ⊢ with e
      · have gone : Paid (G := setting ρ W) room 2 0 [] := paid_drop rfl rfl one_le_two
        refine settles_busy u (leaves_then fun v => ?_) (.inl one_le_two)
        split_ifs
        · refine leaves_then fun mu => leaves_then fun ct => ?_
          show Paid _ _ _ _
          cases room.bind ct
          exacts [gone, paid_drop rfl rfl le_rfl]
        · exact gone
      · exact settles_idle rfl rfl
    · exact settles_idle rfl rfl
  | sign u₀ sd =>
    rcases other with _ | ⟨k, _ | c'⟩
    · exact settles_idle rfl rfl
    · exact settles_idle rfl rfl
    · simp only [Masked.step] at u ⊢
      split_ifs at u ⊢ with e
      · refine settles_busy u (leaves_then fun o => ?_) (.inl le_rfl)
        split_ifs
        · refine leaves_then fun p => ?_
          split_ifs
          · exact leaves_then fun _ => leaves_then fun _ => leaves_then fun _ => paid_drop rfl rfl le_rfl
          · exact paid_drop rfl rfl le_rfl
        · exact paid_drop rfl rfl le_rfl
      · exact settles_idle rfl rfl
theorem maskedSettles : MaskedSettles := fun ρ W g a room x l => by
  refine ⟨?_, masked_settles g a room x l Share.calls_offer, masked_settles g a room x l fun _ _ => ⟨le_rfl, fun _ => trivial⟩⟩
  cases x
  case offer =>
    simp only [Masked.step]
    split_ifs
    · exact calls_add (m := 0) Share.calls_offer fun _ => trivial
    · trivial
  all_goals exact Share.calls_signer g a room _ l
end Rime.Mldsa87.MaskedForm.Costs
