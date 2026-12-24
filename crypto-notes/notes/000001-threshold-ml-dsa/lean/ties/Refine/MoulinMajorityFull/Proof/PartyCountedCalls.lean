import Refine.MoulinMajorityFull.Proof.PartyCalls
import Refine.MoulinMajorityFull.Proof.PartyCounted
import Refine.MoulinMajorityFull.Proof.PartyWords
open Common
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games
open Aeneas.Std (Result)
open Refine.MoulinMajorityFull.PartyQ (Msg msg_trans)

variable {B W : Type}
def Grow (s s' : SignerQ B W) : Prop :=
  s'.calls = s.calls ∧ s'.party.started ≤ s.party.started + 1 ∧ ∃ a : Dig,
    (∀ d, s'.party.messages d = true → s.party.messages d = true ∨ d = a) ∧
    ∀ d, (s'.messages d).isSome → (s.messages d).isSome ∨ d = a

theorem grow_refl (s : SignerQ B W) : Grow s s :=
  ⟨rfl, Nat.le_succ _, fun _ => 0, fun _ h => .inl h, fun _ h => .inl h⟩
theorem grow_party (s : SignerQ B W) {m : PartyQ (DutyQ B W) B ApprovalsQ} (hm : m.messages = s.party.messages)
    (hs : m.started ≤ s.party.started + 1) : Grow s { s with party := m } :=
  ⟨rfl, hs, fun _ => 0, fun _ h => .inl (hm ▸ h), fun _ h => .inl h⟩
theorem grow_msg (s : SignerQ B W) {m : PartyQ (DutyQ B W) B ApprovalsQ} (h : Msg s.party m) : Grow s { s with party := m } :=
  grow_party s h.1 (h.2 ▸ Nat.le_succ _)
theorem grow_after (s : SignerQ B W) {m : PartyQ (DutyQ B W) B ApprovalsQ} (h : Msg s.party m) {s' : SignerQ B W}
    (g : Grow { s with party := m } s') : Grow s s' := by
  obtain ⟨c, st, a, hm, hs⟩ := g
  exact ⟨c, h.2 ▸ st, a, fun d e => h.1 ▸ hm d e, hs⟩

theorem grow_enter (X : Tables) (s : SignerQ B W) (nm : Dig) (m : Bytes) (hd : Option Bytes) :
    Grow s (Words.enter X s nm m hd) := by
  refine ⟨rfl, Nat.le_succ _, Words.approval X nm m, fun d e => ?_, fun d e => ?_⟩
  · by_cases c : d = Words.approval X nm m
    · exact .inr c
    · left; simpa [Words.enter, Function.update_of_ne c] using e
  · by_cases c : d = Words.approval X nm m
    · exact .inr c
    · left; simpa [Words.enter, Function.update_of_ne c] using e

theorem grow_takeBack (s : SignerQ B W) (A : Dig → Prop) : Grow s (Words.takeBack s A) := by
  refine ⟨rfl, Nat.le_succ _, 0, fun d e => .inl ?_, fun d e => .inl ?_⟩
  · simp only [Words.takeBack, Bool.and_eq_true] at e; exact e.1
  · simp only [Words.takeBack] at e; split at e
    · simp at e
    · exact e

theorem grow_online (X : Tables) (ops : ReadyOps B W) (run : RunQ (DutyQ B W) B) (s : SignerQ B W) (b : ℕ)
    (rid tries message : Bytes) : OkKeeps (fun y => Grow s y.2.2) (SignerQ.online X ops run s b rid tries message) := by
  unfold SignerQ.online
  split
  · exact okKeeps_pure (grow_refl _)
  · split
    · exact okKeeps_pure (grow_refl _)
    · dsimp only
      split
      · exact okKeeps_fail _
      · exact okKeeps_pure (grow_refl _)
      · refine okKeeps_bind' (PartyQ.msg_begin run _ _ _) fun y hy => ?_
        obtain ⟨r, x, m⟩ := y
        rcases x with e | y
        · exact okKeeps_pure (grow_party _ hy.1 (le_of_eq hy.2))
        · exact okKeeps_pure (grow_party _ hy.1 (le_of_eq hy.2))

theorem grow_openOnline (X : Tables) (ops : ReadyOps B W) (run : RunQ (DutyQ B W) B) (s : SignerQ B W) (h : ℕ × ℕ)
    (o : Bytes) : OkKeeps (fun y => Grow s y.2) (SignerQ.openOnline X ops run s h o) := by
  unfold SignerQ.openOnline
  split
  · next e m heq => have h1 := PartyQ.msg_sound s.party; rw [heq] at h1; exact okKeeps_pure (grow_msg _ h1)
  · next m heq =>
    have h1 := PartyQ.msg_sound s.party; rw [heq] at h1
    dsimp only
    split
    · split
      · split
        · refine okKeeps_bind' (grow_online X ops run _ _ _ _ _) fun y hy => ?_
          obtain ⟨x, r, s'⟩ := y
          have h2 := grow_after s h1 hy
          rcases x with e | y
          · exact okKeeps_pure h2
          · cases y
            all_goals first | exact okKeeps_pure h2 | exact okKeeps_fail _
        · exact okKeeps_pure (grow_msg _ h1)
      · exact okKeeps_pure (grow_msg _ h1)
    · exact okKeeps_pure (grow_msg _ h1)

theorem grow_step (run : RunQ (DutyQ B W) B) (s : SignerQ B W) (h : ℕ × ℕ) (c p : Bytes) (f : ℕ) :
    OkKeeps (fun y => Grow s y.2) (SignerQ.step run s h c p f) := by
  unfold SignerQ.step
  split
  · exact okKeeps_pure (grow_refl _)
  · exact okKeeps_map' (PartyQ.msg_step run _ _ _) fun _ hy => grow_msg _ hy

theorem grow_showRun (run : RunQ (DutyQ B W) B) (s : SignerQ B W) (h : ℕ × ℕ) :
    OkKeeps (fun y => Grow s y.2) (SignerQ.showRun run s h) := by
  unfold SignerQ.showRun
  split
  · exact okKeeps_pure (grow_refl _)
  · exact okKeeps_map' (PartyQ.msg_showEnd run _ _) fun _ hy => grow_msg _ hy

theorem grow_endRun (s : SignerQ B W) (h : ℕ × ℕ) : Grow s (SignerQ.endRun s h).2 := by
  unfold SignerQ.endRun; split
  · exact grow_refl _
  · exact grow_msg _ (PartyQ.msg_dropSteps _ _)

theorem counted_of_grow {s s' : SignerQ B W} (h : s.Counted) (g : Grow { s with calls := s.calls + 1 } s') :
    s'.Counted := by
  obtain ⟨c, st, a, hm, hs⟩ := g
  obtain ⟨h1, ⟨S, hS, hSf⟩, ⟨T, hT, hTf⟩⟩ := h
  simp only at c st hm hs
  refine ⟨by omega, ⟨insert a S, ?_, fun d e => ?_⟩, ⟨insert a T, ?_, fun d e => ?_⟩⟩
  · rw [c]; exact (Finset.card_insert_le _ _).trans (by omega)
  · rcases hm d e with e' | e'
    · exact Finset.mem_insert_of_mem (hSf d e')
    · exact e' ▸ Finset.mem_insert_self _ _
  · rw [c]; exact (Finset.card_insert_le _ _).trans (by omega)
  · rcases hs d e with e' | e'
    · exact Finset.mem_insert_of_mem (hTf d e')
    · exact e' ▸ Finset.mem_insert_self _ _
end Refine.MoulinMajorityFull
