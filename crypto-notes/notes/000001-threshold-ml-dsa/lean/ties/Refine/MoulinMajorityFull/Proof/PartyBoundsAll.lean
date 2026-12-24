import Refine.MoulinMajorityFull.Proof.PartyBounds
import Refine.MoulinMajorityFull.Proof.PartyTakesAll
open Common Refine.MoulinMajorityFull.SignerQ.PartyQ
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games
open Aeneas.Std (Result)
open Refine.MoulinMajorityFull.PartyQ (Bounded InRange)

variable {B W : Type}

theorem bounded_of_maps {D J J' : Type} {q : PartyQ D B J} {q' : PartyQ D B J'} (h : q.Bounded)
    (hs : q'.started = q.started) (hw : ∀ r, (q'.waiting r).isSome → (q.waiting r).isSome)
    (hv : ∀ r, (q'.phases r).isSome → (q.phases r).isSome) (hr : ∀ r, (q'.ready r).isSome → (q.ready r).isSome) :
    q'.Bounded := by
  refine ⟨hs ▸ h.1, fun r e => ?_, fun r e => ?_, fun r e => ?_⟩
  · have := h.2.1 r (hw r e); exact ⟨this.1, hs ▸ this.2⟩
  · have := h.2.2.1 r (hv r e); exact ⟨this.1, hs ▸ this.2⟩
  · have := h.2.2.2 r (hr r e); exact ⟨this.1, hs ▸ this.2⟩

section
variable (X : Tables) (s : SignerQ B W) (h : s.party.Bounded)
include h

theorem bounded_takeBack (A : Dig → Prop) : (Words.takeBack s A).party.Bounded := by
  refine bounded_of_maps h rfl (fun r e => ?_) (fun _ e => e) (fun _ e => e)
  simp only [Words.takeBack] at e
  split at e
  · split at e
    · simp at e
    · exact e
  · exact e

theorem bounded_word (x : Public) : OkKeeps (fun y => y.2.party.Bounded) (Words.word X s x) := by
  unfold Words.word
  split
  all_goals first
    | (unfold Words.approveKey; repeat' split) <;> first | exact okKeeps_ok h | exact okKeeps_fail _
    | (refine okKeeps_ite ?_; (unfold Words.approve; repeat' split) <;> exact okKeeps_ok h)
    | (unfold Words.vouch; repeat' split) <;> exact okKeeps_ok h
    | (unfold Words.withdraw; repeat' split) <;> first | exact okKeeps_ok h | exact okKeeps_ok (bounded_takeBack s h _)
    | exact okKeeps_ok (bounded_takeBack s h _)
    | (refine okKeeps_ite ?_; (unfold Words.resharing; repeat' split) <;> exact okKeeps_ok h)
    | (refine okKeeps_ite ?_
       unfold Words.joining
       split
       · exact okKeeps_ok h
       · split
         · exact okKeeps_ok h
         · split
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
                     · exact okKeeps_ok h
                   · exact okKeeps_ok h)
    | exact okKeeps_ok h
end

theorem bounded_spend {D : Type} {q : PartyQ D B ApprovalsQ} (h : q.Bounded) (t : Asked) (new : Bool) :
    (q.spend t new).Bounded := by
  unfold PartyQ.spend; split
  · exact h
  · split <;> exact h

theorem bounded_openRun (run : RunQ (DutyQ B W) B) (rd : AdmitReads) (X : Tables) (q : PartyQ (DutyQ B W) B ApprovalsQ)
    (h : q.Bounded) (task : Bytes) (new : Bool) : OkKeeps (fun y => y.2.Bounded) (q.openRun run rd X task new) := by
  unfold PartyQ.openRun
  split
  · next e q1 heq => have h1 := PartyQ.bounded_sound h; rw [heq] at h1; exact okKeeps_pure h1
  · next q1 heq =>
    have h1 := PartyQ.bounded_sound h; rw [heq] at h1
    dsimp only
    split
    · next t place need _ =>
      refine okKeeps_bind' (PartyQ.bounded_begin run (bounded_spend h1 t new) none _) fun y hy => ?_
      obtain ⟨r, x, m⟩ := y
      rcases x with e | y
      · exact okKeeps_pure hy.1
      · cases y
        all_goals first | exact okKeeps_pure hy.1 | exact okKeeps_fail _
    · exact okKeeps_pure h1

theorem bounded_startOn (run : RunQ (DutyQ B W) B) (rd : AdmitReads) (X : Tables) (s : SignerQ B W) (h : s.party.Bounded)
    (task : Bytes) (new : Bool) : OkKeeps (fun y => y.2.party.Bounded) (s.startOn run rd X task new) := by
  unfold SignerQ.startOn
  split
  · next e m heq => have h1 := PartyQ.bounded_sound h; rw [heq] at h1; exact okKeeps_pure h1
  · next m heq =>
    have h1 := PartyQ.bounded_sound h; rw [heq] at h1
    refine okKeeps_bind' (bounded_openRun run rd X m h1 task new) fun y hy => okKeeps_pure ?_
    show (({ s with party := y.2 } : SignerQ B W).started task y.1).2.party.Bounded
    rw [started_party]; exact hy

theorem bounded_setReady {D J : Type} {q : PartyQ D B J} (h : q.Bounded) {b : ℕ} (hb : (q.ready b).isSome) (rb : B) :
    ({ q with ready := Function.update q.ready b (some rb) } : PartyQ D B J).Bounded :=
  ⟨h.1, h.2.1, h.2.2.1, fun r e => by
    by_cases c : r = b
    · subst c; exact h.2.2.2 r hb
    · simp only [Function.update_of_ne c] at e; exact h.2.2.2 r e⟩
theorem bounded_setOnline {D J : Type} {q : PartyQ D B J} (h : q.Bounded) {r : ℕ} (hr : q.InRange r) (a : Dig) :
    ({ q with phases := Function.update q.phases r (some a) } : PartyQ D B J).Bounded :=
  ⟨h.1, h.2.1, fun r' e => by
    by_cases c : r' = r
    · subst c; exact hr
    · simp only [Function.update_of_ne c] at e; exact h.2.2.1 r' e, h.2.2.2⟩
theorem bounded_prune {D J : Type} {q : PartyQ D B J} (h : q.Bounded) : (prune q).Bounded := by
  refine bounded_of_maps h rfl (fun _ e => e) (fun r e => ?_) (fun _ e => e)
  simp only [prune] at e
  split at e
  · exact e
  · simp at e

theorem bounded_online (X : Tables) (ops : ReadyOps B W) (run : RunQ (DutyQ B W) B) (s : SignerQ B W) (h : s.party.Bounded)
    (b : ℕ) (rid tries message : Bytes) :
    OkKeeps (fun y => y.2.2.party.Bounded) (SignerQ.online X ops run s b rid tries message) := by
  unfold SignerQ.online
  split
  · exact okKeeps_pure h
  · next rb hrb =>
    split
    · exact okKeeps_pure h
    · dsimp only
      split
      · exact okKeeps_fail _
      · exact okKeeps_pure h
      · next w rb' _ =>
        have hm := bounded_setReady h (by rw [hrb]; rfl) rb'
        refine okKeeps_bind' (PartyQ.bounded_begin run hm (some b) _) fun y hy => ?_
        obtain ⟨r, x, m⟩ := y
        rcases x with e | y
        · exact okKeeps_pure hy.1
        · exact okKeeps_pure (bounded_prune (bounded_setOnline hy.1 hy.2 _))

theorem bounded_openOnline (X : Tables) (ops : ReadyOps B W) (run : RunQ (DutyQ B W) B) (s : SignerQ B W)
    (h : s.party.Bounded) (hd : ℕ × ℕ) (o : Bytes) :
    OkKeeps (fun y => y.2.party.Bounded) (SignerQ.openOnline X ops run s hd o) := by
  unfold SignerQ.openOnline
  split
  · next e m heq => have h1 := PartyQ.bounded_sound h; rw [heq] at h1; exact okKeeps_pure h1
  · next m heq =>
    have h1 := PartyQ.bounded_sound h; rw [heq] at h1
    dsimp only
    split
    · split
      · split
        · refine okKeeps_bind' (bounded_online X ops run _ h1 _ _ _ _) fun y hy => ?_
          obtain ⟨x, r, s'⟩ := y
          rcases x with e | y
          · exact okKeeps_pure hy
          · cases y
            all_goals first | exact okKeeps_pure hy | exact okKeeps_fail _
        · exact okKeeps_pure h1
      · exact okKeeps_pure h1
    · exact okKeeps_pure h1

theorem bounded_signer_step (run : RunQ (DutyQ B W) B) (s : SignerQ B W) (h : s.party.Bounded) (hd : ℕ × ℕ)
    (c p : Bytes) (f : ℕ) : OkKeeps (fun y => y.2.party.Bounded) (SignerQ.step run s hd c p f) := by
  unfold SignerQ.step
  split
  · exact okKeeps_pure h
  · exact okKeeps_map' (PartyQ.bounded_step run h _ _) fun _ hy => hy

theorem bounded_showRun (run : RunQ (DutyQ B W) B) (s : SignerQ B W) (h : s.party.Bounded) (hd : ℕ × ℕ) :
    OkKeeps (fun y => y.2.party.Bounded) (SignerQ.showRun run s hd) := by
  unfold SignerQ.showRun
  split
  · exact okKeeps_pure h
  · exact okKeeps_map' (PartyQ.bounded_showEnd run h _) fun _ hy => hy

theorem bounded_endRun (s : SignerQ B W) (h : s.party.Bounded) (hd : ℕ × ℕ) : (SignerQ.endRun s hd).2.party.Bounded := by
  unfold SignerQ.endRun; split
  · exact h
  · exact PartyQ.bounded_dropSteps h _

theorem bounded_fresh (X : Tables) (hs : Host) (roster : Bytes) : (SignerQ.fresh X hs roster : SignerQ B W).party.Bounded :=
  ⟨by simp [SignerQ.fresh], fun _ e => by simp [SignerQ.fresh] at e, fun _ e => by simp [SignerQ.fresh] at e,
    fun _ e => by simp [SignerQ.fresh] at e⟩

theorem bounded_call (p : QParts B W) (X : Tables) (x : Public) (box : Box) (s : SignerQ B W) (h : s.party.Bounded) :
    OkKeeps (fun y => y.2.party.Bounded) (s.call p X x box) := by
  have h' : ({ s with party := { s.party with host := s.party.host.enter box }, calls := s.calls + 1 } :
    SignerQ B W).party.Bounded := h
  unfold SignerQ.call
  split
  · exact okKeeps_fail _
  try dsimp only
  split
  · exact bounded_startOn _ _ _ _ h' _ _
  · exact bounded_startOn _ _ _ _ h' _ _
  · exact bounded_openOnline X (p.ops X) (p.run X) _ h' _ _
  · exact bounded_signer_step _ _ h' _ _ _ _
  · exact bounded_showRun _ _ h' _
  · exact okKeeps_pure (bounded_endRun _ h' _)
  · exact bounded_word X _ h' _
end Refine.MoulinMajorityFull
