import Refine.MoulinMajorityFull.Proof.ClaimTie
import Refine.MoulinMajorityFull.Proof.LocalCode
import Refine.MoulinMajorityFull.Proof.PartyParts
open moulin_majority_full.participant
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Classical
namespace SoundStart

def mapRes : core.result.Result runs.Done End → core.result.Result (DoneQ batch.Ready) EndQ
  | .Ok d => .Ok (Parts.doneQ d) | .Err e => .Err (Parts.endQ e)

theorem mapRun_ok {c : Rel.Code} {l : Line} {t : core.result.Result runs.Done End} {L : Line}
    (h : c l = ok (t, L)) : Parts.mapRun c l = ok (mapRes t, L) := by
  unfold Parts.mapRun
  rw [h, map_eq_pure_bind, bind_tc_ok]
  cases t <;> rfl

theorem endKind_q {r0 : core.result.Result runs.Done End} {e : Halt} (h : endKind r0 e) :
    endKindQ (mapRes r0) e := by
  rcases r0 with d | y
  · exact h.elim
  · cases y with
    | Failed t => cases t <;> exact h
    | _ => exact h

theorem meets_mapRun_q {X : Tables} {β : Type} {R : core.result.Result runs.Done End → Line → β → Prop}
    {c : Rel.Code} {P : Prg β} {l : Line} (h : Meets X id endKind (c l) P l R) :
    Meets X id endKindQ (Parts.mapRun c l) P l (fun r L b => ∃ r0, R r0 L b ∧ r = mapRes r0) := by
  intro hp
  have h' := h hp
  revert h'
  generalize exec X P.run l = ex
  rcases ex with ⟨(b | hh) | _ | _, l'⟩
  · rintro ⟨t, L, e, hl, hk⟩; exact ⟨_, L, mapRun_ok e, hl, endKind_q hk⟩
  · rintro ⟨t, L, e, hl, hR⟩; exact ⟨_, L, mapRun_ok e, hl, t, hR, rfl⟩
  · intro f hout; obtain ⟨t, L, e, hl, hh, hk⟩ := f hout; exact ⟨_, L, mapRun_ok e, hl, hh, endKind_q hk⟩
  · intro _; trivial
end SoundStart
end Refine.MoulinMajorityFull
