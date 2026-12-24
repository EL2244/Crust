import Refine.MoulinMajorityFull.Proof.PartyQ
import Refine.MoulinMajorityFull.Proof.PartyTakesCalls
open Common Refine.MoulinMajorityFull.Words
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games
open Aeneas.Std (Result)
open Refine.MoulinMajorityFull.PartyQ (Same same_refl same_trans)

variable {B W : Type}

def PartyQ.Takes {D : Type} (X : Tables) (q : PartyQ D B ApprovalsQ) : Prop :=
  committeeTakes X q.committee ∧ q.approvals.Take X

theorem mtakes_of_same {D : Type} {X : Tables} {q q' : PartyQ D B ApprovalsQ} (h : q.Takes X)
    (e : Same q q') : q'.Takes X := by
  obtain ⟨e1, e2⟩ := e
  exact ⟨e1 ▸ h.1, e2 ▸ h.2⟩

theorem mtakes_spend {D : Type} {X : Tables} {q : PartyQ D B ApprovalsQ} (h : q.Takes X) (t : Asked)
    (new : Bool) : (q.spend t new).Takes X := by
  unfold PartyQ.spend
  split
  · exact h
  · split
    · exact ⟨h.1, take_spend h.2 t new⟩
    · exact h

theorem mtakes_openRun (run : RunQ (DutyQ B W) B) (rd : AdmitReads) (X : Tables) (q : PartyQ (DutyQ B W) B ApprovalsQ)
    (h : q.Takes X) (task : Bytes) (new : Bool) :
    OkKeeps (fun y => y.2.Takes X) (q.openRun run rd X task new) := by
  unfold PartyQ.openRun
  split
  · next e q1 heq => have h1 := PartyQ.same_sound q; rw [heq] at h1; exact okKeeps_pure (mtakes_of_same h h1)
  · next q1 heq =>
    have h1 := PartyQ.same_sound q; rw [heq] at h1
    have h2 := mtakes_of_same h h1
    dsimp only
    split
    · next t place need _ =>
      refine okKeeps_bind' (PartyQ.same_begin run _ _ _) fun y hy => ?_
      obtain ⟨r, x, m⟩ := y
      have h3 := mtakes_of_same (mtakes_spend h2 t new) hy
      rcases x with e | y
      · exact okKeeps_pure h3
      · cases y
        all_goals first | exact okKeeps_pure h3 | exact okKeeps_fail _
    · exact okKeeps_pure h2

theorem started_party (s : SignerQ B W) (task : Bytes) (x : Except EndQ (ℕ × Bytes)) :
    (s.started task x).2.party = s.party := by
  unfold SignerQ.started; split
  · rfl
  · dsimp only; split <;> split <;> rfl

theorem takes_startOn (run : RunQ (DutyQ B W) B) (rd : AdmitReads) (X : Tables) (s : SignerQ B W) (h : s.Takes X)
    (task : Bytes) (new : Bool) : OkKeeps (fun y => y.2.Takes X) (s.startOn run rd X task new) := by
  unfold SignerQ.startOn
  split
  · next e m heq => have h1 := PartyQ.same_sound s.party; rw [heq] at h1; exact okKeeps_pure (takes_of_same h h1)
  · next m heq =>
    have h1 := PartyQ.same_sound s.party; rw [heq] at h1
    have hm : m.Takes X := mtakes_of_same h h1
    refine okKeeps_bind' (mtakes_openRun run rd X m hm task new) fun y hy => okKeeps_pure ?_
    show SignerQ.Takes X (({ s with party := y.2 } : SignerQ B W).started task y.1).2
    unfold SignerQ.Takes; rw [started_party]; exact hy

theorem takes_fromStored {X : Tables} {d old rep : Bytes} {x : MoulinMajority.Approvals.Report} (e : Words.fromStored X d = some (old, x, rep)) :
    committeeTakes X old := by
  unfold Words.fromStored at e
  split at e
  · split at e
    · split at e
      · split at e
        · cases e; assumption
        · cases e
      · cases e
    · cases e
  · cases e

theorem take_update_old {X : Tables} {a : ApprovalsQ} (h : a.Take X) (p : Dig × Dig) (r : Bytes) (n : ℕ)
    (hr : committeeTakes X r) : ({ a with old := Function.update a.old p (some (r, n)) } : ApprovalsQ).Take X := by
  refine ⟨fun p' e he => ?_, h.2⟩
  by_cases hp : p' = p
  · subst hp; simp only [Function.update_self, Option.some.injEq] at he; subst he; exact hr
  · simp only [Function.update_of_ne hp] at he; exact h.1 p' e he
theorem take_update_new {X : Tables} {a : ApprovalsQ} (h : a.Take X) (p : Dig × Dig) (j : JoinQ) (n : ℕ)
    (hj : committeeTakes X j.old ∧ committeeTakes X j.new) :
    ({ a with new := Function.update a.new p (some (j, n)) } : ApprovalsQ).Take X := by
  refine ⟨h.1, fun p' e he => ?_⟩
  by_cases hp : p' = p
  · subst hp; simp only [Function.update_self, Option.some.injEq] at he; subst he; exact hj
  · simp only [Function.update_of_ne hp] at he; exact h.2 p' e he

variable (X : Tables) (s : SignerQ B W) (h : s.Takes X)
include h

theorem takes_approveKey : OkKeeps (fun y => y.2.Takes X) (Words.approveKey X s) := by
  unfold Words.approveKey
  repeat' split
  all_goals first | exact okKeeps_ok h | exact okKeeps_fail _

theorem takes_approve (d c m : Bytes) : OkKeeps (fun y => y.2.Takes X) (Words.approve X s d c m) := by
  unfold Words.approve
  repeat' split
  all_goals exact okKeeps_ok h

theorem takes_vouch (rb : Bytes) : OkKeeps (fun y => y.2.Takes X) (Words.vouch X s rb) := by
  unfold Words.vouch
  repeat' split
  all_goals exact okKeeps_ok h

theorem takes_withdraw (c m : Bytes) : OkKeeps (fun y => y.2.Takes X) (Words.withdraw X s c m) := by
  unfold Words.withdraw
  repeat' split
  all_goals exact okKeeps_ok h

theorem takes_withdrawVouches : OkKeeps (fun y => y.2.Takes X) (Words.withdrawVouches X s) :=
  okKeeps_ok (takes_of_same h ⟨rfl, rfl⟩)

theorem takes_unvouch (rb : Bytes) : OkKeeps (fun y => y.2.Takes X) (Words.unvouch X s rb) :=
  okKeeps_ok (takes_of_same h ⟨rfl, rfl⟩)

theorem takes_resharing (d new : Bytes) (runs : ℕ) : OkKeeps (fun y => y.2.Takes X) (resharing X s d new runs) := by
  unfold resharing
  split
  · exact okKeeps_ok h
  · split
    · exact okKeeps_ok h
    · next hn =>
      split
      · exact okKeeps_ok h
      · split
        · exact okKeeps_ok h
        · split
          · exact okKeeps_ok h
          · exact okKeeps_ok ⟨h.1, take_update_old h.2 _ _ _ (not_not.1 hn).1⟩

theorem takes_joining (d new : Bytes) (runs : ℕ) : OkKeeps (fun y => y.2.Takes X) (Words.joining X s d new runs) := by
  unfold Words.joining
  split
  · exact okKeeps_ok h
  · next old x rep hd =>
    have hold := takes_fromStored hd
    split
    · exact okKeeps_ok h
    · next hn =>
      have hnew := (not_not.1 hn).1
      split
      · exact okKeeps_ok h
      · split
        · exact okKeeps_ok h
        · split
          · exact okKeeps_ok h
          · split
            · exact okKeeps_ok h
            · try dsimp only
              split
              · split
                · exact okKeeps_ok h
                · exact okKeeps_ok ⟨h.1, take_update_new h.2 _ _ _ ⟨hold, hnew⟩⟩
              · exact okKeeps_ok ⟨h.1, take_update_new h.2 _ _ _ ⟨hold, hnew⟩⟩

theorem takes_word (x : Public) : OkKeeps (fun y => y.2.Takes X) (Words.word X s x) := by
  unfold Words.word
  split
  all_goals first
    | exact takes_approveKey X s h | exact takes_approve X s h _ _ _ | exact takes_vouch X s h _
    | exact takes_withdraw X s h _ _ | exact takes_withdrawVouches X s h | exact takes_unvouch X s h _
    | exact takes_resharing X s h _ _ _ | exact takes_joining X s h _ _ _ | exact okKeeps_ok h
    | exact okKeeps_ite (takes_approve X s h _ _ _) | exact okKeeps_ite (takes_resharing X s h _ _ _)
    | exact okKeeps_ite (takes_joining X s h _ _ _)
omit h

theorem takes_call (p : QParts B W) (x : Public) (box : Box) (h : s.Takes X) :
    OkKeeps (fun y => y.2.Takes X) (s.call p X x box) := by
  have h' : SignerQ.Takes X { s with party := { s.party with host := s.party.host.enter box }, calls := s.calls + 1 } := h
  unfold SignerQ.call
  split
  · exact okKeeps_fail _
  try dsimp only
  split
  · exact takes_startOn _ _ _ _ h' _ _
  · exact takes_startOn _ _ _ _ h' _ _
  · exact okKeeps_mono (same_openOnline X (p.ops X) (p.run X) _ _ _) fun y hy => takes_of_same h' hy
  · exact okKeeps_mono (same_step _ _ _ _ _ _) fun y hy => takes_of_same h' hy
  · exact okKeeps_mono (same_showRun _ _ _) fun y hy => takes_of_same h' hy
  · exact okKeeps_pure (takes_of_same h' (same_endRun _ _))
  · exact takes_word X _ h' _
end Refine.MoulinMajorityFull
