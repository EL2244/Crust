import Refine.MoulinMajorityFull.Proof.PartyCountedCalls
import Refine.MoulinMajorityFull.Proof.PartyQ
open Common
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games
open Aeneas.Std (Result)
open Refine.MoulinMajorityFull.PartyQ (Msg msg_trans)

variable {B W : Type}
theorem grow_of {s s' : SignerQ B W} (hc : s'.calls = s.calls) (hm : s'.party.messages = s.party.messages)
    (hs : s'.party.started ≤ s.party.started + 1) (hms : s'.messages = s.messages) : Grow s s' :=
  ⟨hc, hs, 0, fun _ e => .inl (hm ▸ e), fun _ e => .inl (hms ▸ e)⟩
theorem grow_congr {s0 s1 s' : SignerQ B W} (hc : s1.calls = s0.calls) (hm : s1.party.messages = s0.party.messages)
    (hs : s1.party.started = s0.party.started) (hms : s1.messages = s0.messages) (g : Grow s1 s') : Grow s0 s' := by
  obtain ⟨c, st, a, gm, gs⟩ := g
  exact ⟨c.trans hc, hs ▸ st, a, fun d e => hm ▸ gm d e, fun d e => hms ▸ gs d e⟩

theorem msg_spend (q : PartyQ (DutyQ B W) B ApprovalsQ) (t : Asked) (new : Bool) : Msg q (q.spend t new) := by
  unfold PartyQ.spend; split
  · exact ⟨rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl⟩

theorem grow_openRun (run : RunQ (DutyQ B W) B) (rd : AdmitReads) (X : Tables) (q : PartyQ (DutyQ B W) B ApprovalsQ)
    (task : Bytes) (new : Bool) :
    OkKeeps (fun y => y.2.messages = q.messages ∧ y.2.started ≤ q.started + 1) (q.openRun run rd X task new) := by
  unfold PartyQ.openRun
  split
  · next e q1 heq => have h1 := PartyQ.msg_sound q; rw [heq] at h1; exact okKeeps_pure ⟨h1.1, h1.2 ▸ Nat.le_succ _⟩
  · next q1 heq =>
    have h1 := PartyQ.msg_sound q; rw [heq] at h1
    dsimp only
    split
    · next t place need _ =>
      have h2 := msg_trans h1 (msg_spend q1 t new)
      refine okKeeps_bind' (PartyQ.msg_begin run _ _ _) fun y hy => ?_
      obtain ⟨r, x, m⟩ := y
      have h3 : m.messages = q.messages ∧ m.started ≤ q.started + 1 := ⟨hy.1.trans h2.1, by rw [hy.2, h2.2]⟩
      rcases x with e | y
      · exact okKeeps_pure h3
      · cases y
        all_goals first | exact okKeeps_pure h3 | exact okKeeps_fail _
    · exact okKeeps_pure ⟨h1.1, h1.2 ▸ Nat.le_succ _⟩

theorem started_frame (s : SignerQ B W) (task : Bytes) (x : Except EndQ (ℕ × Bytes)) :
    (s.started task x).2.calls = s.calls ∧ (s.started task x).2.messages = s.messages ∧
      (s.started task x).2.party = s.party := by
  unfold SignerQ.started; split
  · exact ⟨rfl, rfl, rfl⟩
  · dsimp only; split <;> split <;> exact ⟨rfl, rfl, rfl⟩

theorem grow_startOn (run : RunQ (DutyQ B W) B) (rd : AdmitReads) (X : Tables) (s : SignerQ B W) (task : Bytes)
    (new : Bool) : OkKeeps (fun y => Grow s y.2) (s.startOn run rd X task new) := by
  unfold SignerQ.startOn
  split
  · next e m heq => have h1 := PartyQ.msg_sound s.party; rw [heq] at h1; exact okKeeps_pure (grow_msg _ h1)
  · next m heq =>
    have h1 := PartyQ.msg_sound s.party; rw [heq] at h1
    refine okKeeps_bind' (grow_openRun run rd X m task new) fun y hy => okKeeps_pure ?_
    obtain ⟨fc, fm, fmem⟩ := started_frame ({ s with party := y.2 } : SignerQ B W) task y.1
    exact grow_of fc (by rw [fmem]; exact hy.1.trans h1.1) (by rw [fmem]; exact hy.2.trans (by rw [h1.2])) fm

variable (X : Tables) (s : SignerQ B W)
theorem grow_word (x : Public) : OkKeeps (fun y => Grow s y.2) (Words.word X s x) := by
  unfold Words.word
  split
  · unfold Words.approveKey
    split
    · split
      · exact okKeeps_ok (grow_of rfl rfl (Nat.le_succ _) rfl)
      · exact okKeeps_fail _
    · exact okKeeps_ok (grow_refl _)
  · refine okKeeps_ite ?_
    unfold Words.approve
    repeat' split
    all_goals first | exact okKeeps_ok (grow_refl _) | exact okKeeps_ok (grow_enter _ _ _ _ _)
  · unfold Words.vouch
    repeat' split
    all_goals first | exact okKeeps_ok (grow_refl _) | exact okKeeps_ok (grow_enter _ _ _ _ _)
  · unfold Words.withdraw
    split
    · exact okKeeps_ok (grow_refl _)
    · exact okKeeps_ok (grow_takeBack _ _)
  · exact okKeeps_ok (grow_takeBack _ _)
  · exact okKeeps_ok (grow_takeBack _ _)
  · refine okKeeps_ite ?_
    unfold Words.resharing
    repeat' split
    all_goals exact okKeeps_ok (grow_refl _)
  · refine okKeeps_ite ?_
    unfold Words.joining
    repeat' (first | split | dsimp only)
    all_goals exact okKeeps_ok (grow_refl _)
  · exact okKeeps_ok (grow_refl _)

omit X s in
theorem counted_call (p : QParts B W) (X : Tables) (x : Public) (box : Box) (s : SignerQ B W) (h : s.Counted) :
    OkKeeps (fun y => y.2.Counted) (s.call p X x box) := by
  unfold SignerQ.call
  split
  · exact okKeeps_fail _
  have key : ∀ s', Grow ({ s with party := { s.party with host := s.party.host.enter box }, calls := s.calls + 1 } :
      SignerQ B W) s' → s'.Counted := fun s' g => counted_of_grow h (grow_congr rfl rfl rfl rfl g)
  try dsimp only
  split
  · exact okKeeps_mono (grow_startOn _ _ _ _ _ _) fun y g => key _ g
  · exact okKeeps_mono (grow_startOn _ _ _ _ _ _) fun y g => key _ g
  · exact okKeeps_mono (grow_openOnline X (p.ops X) (p.run X) _ _ _) fun y g => key _ g
  · exact okKeeps_mono (grow_step _ _ _ _ _ _) fun y g => key _ g
  · exact okKeeps_mono (grow_showRun _ _ _) fun y g => key _ g
  · exact okKeeps_pure (key _ (grow_endRun _ _))
  · exact okKeeps_mono (grow_word X _ _) fun y g => key _ g
end Refine.MoulinMajorityFull
