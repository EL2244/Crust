import Refine.MoulinMajorityFull.Proof.PartyRefOnline
import Refine.MoulinMajorityFull.Proof.PartyRefRunsCalls
noncomputable section
namespace Refine.MoulinMajorityFull.RefOnline
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Classical

theorem sound_fst {D B J : Type} (q : PartyQ D B J) : q.sound.1 = .ok () ∨ q.sound.1 = .error .source := by
  unfold PartyQ.sound; split <;> simp

theorem endQ_source (e : End) (h : Parts.endQ e = .source) : e = .Source := by
  cases e with
  | Failed t => cases t <;> simp [Parts.endQ] at h
  | _ => first | rfl | simp [Parts.endQ] at h

theorem stepIs_eq {st : participant.Step} {sq : StepQ} (h : RefRuns.StepIs st sq) : sq = stepOf st := by
  cases st <;> cases sq <;> simp_all [RefRuns.StepIs, stepOf]

variable (X : MoulinMajority.Rust.Ext)

theorem soundRef : SoundRef X := by
  intro p q h
  refine spec_mono (RefRuns.sound_ref X (show RefRuns.MIs X p q from h)) fun z hz => ?_
  obtain ⟨hr, hm⟩ := hz
  refine ⟨?_, ?_, hm⟩
  · have hq := sound_fst q
    revert hr hq
    generalize z.1 = zr
    generalize q.sound.1 = qr
    intro hr hq
    rcases hq with rfl | rfl
    · cases zr with
      | Ok a => simp
      | Err e => simp [RefRuns.ResIs] at hr
    · cases zr with
      | Ok a => simp [RefRuns.ResIs] at hr
      | Err e => simp
  · have hq := sound_fst q
    revert hr hq
    generalize z.1 = zr
    generalize q.sound.1 = qr
    intro hr hq
    rcases hq with rfl | rfl
    · cases zr with
      | Ok a => exact .inl rfl
      | Err e => simp [RefRuns.ResIs] at hr
    · cases zr with
      | Ok a => simp [RefRuns.ResIs] at hr
      | Err e => exact .inr (by rw [endQ_source e hr])

theorem dropRef : DropRef X := fun p q r h hn =>
  RefRuns.drop_steps_ref X (show RefRuns.MIs X p q from h) r hn

theorem beginRef (hf : RefRuns.DutyFun X) : BeginRef X := by
  intro p q b dq d h hd hn y hy
  refine spec_mono (RefRuns.begin_ref X hf (show RefRuns.MIs X p q from h) b hd hn hy) fun z hz => ?_
  obtain ⟨hr, hm⟩ := hz
  refine ⟨?_, hm⟩
  revert hr
  generalize z.1 = zr
  obtain ⟨n, x, m⟩ := y
  intro hr
  cases zr with
  | Ok v =>
    cases x with
    | ok sq => obtain ⟨run, st⟩ := v; exact ⟨hr.1, congrArg _ (stepIs_eq hr.2)⟩
    | error _ => simp [RefRuns.ResIs] at hr
  | Err e =>
    cases x with
    | ok _ => simp [RefRuns.ResIs] at hr
    | error e' => exact congrArg _ hr.symm
end Refine.MoulinMajorityFull.RefOnline
