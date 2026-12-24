import Refine.MoulinMajorityFull.Proof.PartyAdmit
import Refine.MoulinMajorityFull.Proof.PartyCalls
import Refine.MoulinMajorityFull.Proof.PartyTakes
import Refine.MoulinMajorityFull.Proof.PartyWords
/-! # The committees that a process holds pass the code's test

A start gives a state with Takes, and each call keeps it. -/
open Common Refine.MoulinMajorityFull.Words
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games
open Aeneas.Std (Result)
open Refine.MoulinMajorityFull.PartyQ (Same same_refl same_trans)

/-- Each committee that an approval of a resharing holds passes Committee::from_bytes. -/
def ApprovalsQ.Take (X : Tables) (a : ApprovalsQ) : Prop :=
  (∀ p e, a.old p = some e → committeeTakes X e.1) ∧
    ∀ p e, a.new p = some e → committeeTakes X e.1.old ∧ committeeTakes X e.1.new
/-- The committee of the process and those of its approvals pass Committee::from_bytes. -/
def SignerQ.Takes {B W : Type} (X : Tables) (s : SignerQ B W) : Prop :=
  committeeTakes X s.party.committee ∧ s.party.approvals.Take X

variable {B W : Type}

theorem takes_of_same {X : Tables} {s s' : SignerQ B W} (h : s.Takes X) (e : Same s.party s'.party) : s'.Takes X := by
  obtain ⟨e1, e2⟩ := e
  exact ⟨e1 ▸ h.1, e2 ▸ h.2⟩

theorem take_spend {X : Tables} {a : ApprovalsQ} (h : a.Take X) (t : Asked) (new : Bool) : (a.spend t new).Take X := by
  unfold ApprovalsQ.spend
  split
  · next p _ =>
    split
    · refine ⟨h.1, fun p' e he => ?_⟩
      by_cases hp : p' = p
      · subst hp; simp only [Function.update_self, Option.map_eq_some_iff] at he
        obtain ⟨e0, h0, rfl⟩ := he; exact h.2 p' e0 h0
      · simp only [Function.update_of_ne hp] at he; exact h.2 p' e he
    · refine ⟨fun p' e he => ?_, h.2⟩
      by_cases hp : p' = p
      · subst hp; simp only [Function.update_self, Option.map_eq_some_iff] at he
        obtain ⟨e0, h0, rfl⟩ := he; exact h.1 p' e0 h0
      · simp only [Function.update_of_ne hp] at he; exact h.1 p' e he
  · exact h

theorem same_online (X : Tables) (ops : ReadyOps B W) (run : RunQ (DutyQ B W) B) (s : SignerQ B W) (b : ℕ)
    (rid tries message : Bytes) : OkKeeps (fun y => Same s.party y.2.2.party) (SignerQ.online X ops run s b rid tries message) := by
  unfold SignerQ.online
  split
  · exact okKeeps_pure (same_refl _)
  · split
    · exact okKeeps_pure (same_refl _)
    · dsimp only
      split
      · exact okKeeps_fail _
      · exact okKeeps_pure (same_refl _)
      · refine okKeeps_bind' (PartyQ.same_begin run _ _ _) fun y hy => ?_
        obtain ⟨r, x, m⟩ := y
        have h := same_trans (⟨rfl, rfl⟩ : Same s.party _) hy
        rcases x with e | y
        · exact okKeeps_pure h
        · exact okKeeps_pure (same_trans h ⟨rfl, rfl⟩)

theorem same_openOnline (X : Tables) (ops : ReadyOps B W) (run : RunQ (DutyQ B W) B) (s : SignerQ B W) (h : ℕ × ℕ)
    (o : Bytes) : OkKeeps (fun y => Same s.party y.2.party) (SignerQ.openOnline X ops run s h o) := by
  unfold SignerQ.openOnline
  split
  · next e m heq => have h1 := PartyQ.same_sound s.party; rw [heq] at h1; exact okKeeps_pure h1
  · next m heq =>
    have h1 := PartyQ.same_sound s.party; rw [heq] at h1
    dsimp only
    split
    · split
      · split
        · refine okKeeps_bind' (same_online X ops run _ _ _ _ _) fun y hy => ?_
          obtain ⟨x, r, s'⟩ := y
          have h2 := same_trans h1 hy
          rcases x with e | y
          · exact okKeeps_pure h2
          · cases y
            all_goals first | exact okKeeps_pure h2 | exact okKeeps_fail _
        · exact okKeeps_pure h1
      · exact okKeeps_pure h1
    · exact okKeeps_pure h1

theorem same_step (run : RunQ (DutyQ B W) B) (s : SignerQ B W) (h : ℕ × ℕ) (c p : Bytes) (f : ℕ) :
    OkKeeps (fun y => Same s.party y.2.party) (SignerQ.step run s h c p f) := by
  unfold SignerQ.step
  split
  · exact okKeeps_pure (same_refl _)
  · exact okKeeps_map' (PartyQ.same_step run _ _ _) fun _ hy => hy

theorem same_showRun (run : RunQ (DutyQ B W) B) (s : SignerQ B W) (h : ℕ × ℕ) :
    OkKeeps (fun y => Same s.party y.2.party) (SignerQ.showRun run s h) := by
  unfold SignerQ.showRun
  split
  · exact okKeeps_pure (same_refl _)
  · exact okKeeps_map' (PartyQ.same_showEnd run _ _) fun _ hy => hy

theorem same_endRun (s : SignerQ B W) (h : ℕ × ℕ) : Same s.party (SignerQ.endRun s h).2.party := by
  unfold SignerQ.endRun; split
  · exact same_refl _
  · exact PartyQ.same_dropSteps _ _
end Refine.MoulinMajorityFull
