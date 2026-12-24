import Rime.Proof.Costs.Plan
import Rime.Proof.Costs.StepBase
import Rime.Proof.OpenSessions.Work
open Common.Hop Rime.Open
noncomputable section
namespace Rime.Costs
open Classical Function Shared.Games Common Rime.Open
variable {ℓ : Line} {W : World ℓ.n}
theorem open_settles {c : Ask (setting ℓ W) (Open.Point ℓ W) → Bool} {b : ℕ} (g a room) (x : Open.Req ℓ W) (l)
    (h : Law.Calls c (Open.offer g a) b) :
    Settles c room b (Sess.work ℓ) (rankOf l.other) (Open.step g a room x l) (rankOf ·.2.1.other) (·.2.2) := by
  have u := calls_any (Sess.works ℓ W g a room x l) c
  obtain ⟨o, other⟩ := l
  cases x with
  | offer =>
    simp only [Open.step] at u ⊢
    split_ifs with e
    · exact settles_offer e.2 (calls_add (m := 0) h fun _ => trivial) (leaves_then fun _ => ⟨rfl, rfl⟩)
    · exact settles_idle rfl rfl
  | commit u₀ salt S =>
    rcases o with _ | ⟨f, u'⟩
    · exact settles_idle rfl rfl
    · simp only [Open.step] at u ⊢
      split_ifs at u ⊢ with e
      · refine settles_busy u (leaves_then fun v => ?_) (.inr e.2.2.2)
        split_ifs
        · exact leaves_then fun _ => (paid_token e.2.2.1 e.2.2.2 (Nat.le_add_left ..)).1
        · exact (paid_token e.2.2.1 e.2.2.2 (Nat.le_add_right ..)).2
      · exact settles_idle rfl rfl
  | reveal u₀ pick cms sealed ctx M =>
    rcases other with _ | ⟨k, _ | c'⟩
    · exact settles_idle rfl rfl
    · simp only [Open.step] at u ⊢
      split_ifs at u ⊢ with e
      · have gone : Paid (G := setting ℓ W) room 2 0 [] := paid_drop rfl rfl one_le_two
        refine settles_busy u (leaves_then fun v => ?_) (.inl one_le_two)
        split_ifs
        · refine leaves_then fun mu => leaves_then fun ct => ?_
          split_ifs
          · refine leaves_then fun rnd => ?_
            show Paid _ _ _ _
            cases W.identity.sign _ _ _ rnd
            exacts [gone, paid_drop rfl rfl le_rfl]
          · exact gone
        · exact gone
      · exact settles_idle rfl rfl
    · exact settles_idle rfl rfl
  | sign u₀ sd sig =>
    rcases other with _ | ⟨k, _ | c'⟩
    · exact settles_idle rfl rfl
    · exact settles_idle rfl rfl
    · simp only [Open.step] at u ⊢
      split_ifs at u ⊢ with e
      · refine settles_busy u (leaves_then fun o => ?_) (.inl le_rfl)
        split_ifs
        · exact leaves_then fun _ => leaves_then fun _ => leaves_then fun _ => leaves_then fun _ => paid_drop rfl rfl le_rfl
        · exact paid_drop rfl rfl le_rfl
      · exact settles_idle rfl rfl
theorem offer_own (g a) : Law.Calls (fun | .own _ | .pair .. => true | _ => false) (Open.offer g a : Open.Z ℓ W _) 1 := by
  have h (x : Open.Point ℓ W) : Law.Calls (fun | .own _ | .pair .. => true | _ => false) (Open.H x : Open.Z ℓ W _) 0 :=
    ⟨le_rfl, fun _ => trivial⟩
  unfold Open.offer
  refine calls_le (n := 0) (m := 1) (calls_sample _) (fun f => calls_le (n := 1) (m := 0) ?_ (fun s => calls_le (n := 0) (m := 0) ?_
    (fun _ => Law.calls_map.2 (h _)) le_rfl) le_rfl) le_rfl
  · exact calls_le (n := 0) (m := 1) (h _) (fun _ => calls_add (m := 0) (calls_one _) fun _ => trivial) le_rfl
  · exact Law.calls_mono (calls_each (n := 0) fun k => calls_add (m := 0) (h _) fun _ => calls_add (m := 0) (h _) fun _ => trivial) (by simp)
theorem openSettles : OpenSettles := fun ℓ W g a room x l => by
  refine ⟨?_, open_settles g a room x l (Law.calls_mono (Sess.calls_offer g a) (by omega)), open_settles g a room x l (offer_own g a)⟩
  cases x
  case offer =>
    simp only [Open.step]
    split_ifs
    · exact calls_le (Sess.calls_offer g a) (fun _ => calls_pure (n := 0) _) (by simp [costOpen]; omega)
    · trivial
  all_goals exact Sess.works ℓ W g a room _ l
end Rime.Costs
