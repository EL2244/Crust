import Gyre.Async.Proof.Model.DealingWit
import Gyre.Async.Witness.Control.EndsBase

namespace Gyre.Async

namespace Wit

def moveE (σ : St) : Sd := ⟨⟨0, .reshare, committee2, 8, 1, [some 0, some 1, some 2]⟩, (keyedE σ).chain⟩

def keyedPhases : List (St → List Ac) :=
  [fun σ => (each fun a => [.approve a (.task .reshare 8 (some (keyedE σ)) committee2 committee2)]) ++
      reading (.opn (moveE σ)) ++ each fun a => [.loc a (.join (moveE σ))]] ++
  dealing moveE ++ giving moveE 3 ++ deciding moveE .fix (fun σ => .fix (moveE σ) (acksOf σ (moveE σ))) ++
  opening moveE .pub

def keyedTest (σ : St) : Bool :=
  keyB σ (moveE σ) .pub && decide ((moveE σ).hd.kind = .reshare ∧ (moveE σ).fromBlank = false) &&
    σ.procs.any fun x => (x.openedAt (moveE σ) .pub).any fun xs => decide (xs.headD 0 = keygenS1)

theorem keyed_run : playK (ctxE false plan0) (Faults.only .openKeyed) (keygenPhasesE ++ resharePhasesE ++ keyedPhases)
    State.init (fun σ => noLuckIn (ctxE false plan0) σ && keyedTest σ) = true := by
  rw [BoxD.playK_steps]; decide +kernel

theorem keyed_none {σ : St} {s : Sd} (hk : s.hd.kind = .reshare) (hb : s.fromBlank = false) (pub : Pub ℕ Z) :
    ¬ (ctxE false plan0).Prescribed Faults.none σ s .pub pub := by
  intro h
  have := h.2.2.2.2.1
  rw [Ctx.hasStep_none] at this
  simp [Ctx.steps, ctxE, circE, hk, hb] at this

theorem keyHidden_needs_blank : (ctxE false plan0).Fails (Faults.only .openKeyed) (fun σ =>
    (ctxE false plan0).KeyHidden Faults.none σ) := by
  refine fails_of_run goodE preFreeE keyed_run fun σ h => ?_
  simp only [keyedTest, Bool.and_eq_true, decide_eq_true_eq] at h
  exact not_keyHidden_of_sent h.1.1 (keyed_none h.1.2.1 h.1.2.2)

end Wit

end Gyre.Async
