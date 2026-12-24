import Gyre.Async.Proof.Lemmas.WitDrop
import Gyre.Async.Witness.Control.EndsLive
import Gyre.Async.Witness.Control.EndsVoided
import Gyre.Async.Witness.Model.Turns

namespace Gyre.Async

namespace Wit

theorem attemptsInTurn_needs_unvoided : (ctxE false planVoided).Fails (Faults.only .openVoided)
    ((ctxE false planVoided).AttemptsInTurn Faults.none) :=
  fails_of_drop goodE preFreeE (ps := toSignE ++ voidedPhases)
    (t := fun σ => turnB (ctxE false planVoided) σ fun s η pub st r =>
      decide (st = .psi r) && (ctxE false planVoided).voidAttempt s η (valsAt pub.vals) r)
    (by rw [playDrop_each]; decide +kernel) (fun _ _ => rfl) fun _ h => not_attemptsInTurn h fun s η pub st r hq hT => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
      exact absurd (hT.2.2.2.2.1 hq.1) (by simp [hq.2])

theorem attemptsInTurn_needs_live : (ctxE false planDead).Fails (Faults.only .runNotLive)
    ((ctxE false planDead).AttemptsInTurn Faults.none) :=
  fails_of_drop goodE preFreeE (ps := toSignE ++ livePhases)
    (t := fun σ => turnB (ctxE false planDead) σ fun s η pub st r =>
      decide (st = .w 0) && !(ctxE false planDead).liveAttempt s η (valsAt pub.vals) r)
    (by rw [playDrop_each]; decide +kernel) (fun _ _ => rfl) fun _ h => not_attemptsInTurn h fun s η pub st r hq hT => by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hq
      exact absurd hT.2.1 (by simp [hq.2])

def planBeyond : Plan := ⟨fun r => decide (r = 4), fun _ => false, fun _ => true⟩

theorem attemptsInTurn_needs_planned : (ctxE false planBeyond).Fails (Faults.only .runPastCount)
    ((ctxE false planBeyond).AttemptsInTurn Faults.none) :=
  fails_of_drop goodE preFreeE (ps := toSignE ++ [fun σ => [ar 0 (.showPts (ssE σ) (.w 4))]])
    (t := fun σ => turnB (ctxE false planBeyond) σ fun s η _ st r =>
      decide (st = .w 4) && decide ((ctxE false planBeyond).circ.nattempts s η ≤ r))
    (by rw [playDrop_each]; decide +kernel) (fun _ _ => rfl) fun _ h => not_attemptsInTurn h fun s η pub st r hq hT => by
      have k := hT.2.1
      simp only [Ctx.liveAttempt, Bool.and_eq_true, decide_eq_true_eq] at hq k
      omega

end Wit

end Gyre.Async
