import Gyre.Async.Proof.Lemmas.WitDrop
import Gyre.Async.Witness.Control.EndsRejected
import Gyre.Async.Witness.Model.Turns

namespace Gyre.Async

namespace Wit

theorem attemptsInTurn_needs_accepted : (ctxE false planRejected).Fails (Faults.only .showRejected)
    ((ctxE false planRejected).AttemptsInTurn Faults.none) :=
  fails_of_drop goodE preFreeE (ps := toSignE ++ rejectedPhases)
    (t := fun σ => turnB (ctxE false planRejected) σ fun s η pub st r =>
      decide (st = .lam r) && !(ctxE false planRejected).acceptedAttempt s η (valsAt pub.vals) r)
    (by rw [playDrop_each]; decide +kernel) (fun _ _ => rfl) fun _ h => not_attemptsInTurn h fun s η pub st r hq hT => by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hq
      have e := (hT.2.2.2.2.2 hq.1).1
      simp [Ctx.firstAccepted, hq.2] at e

end Wit

end Gyre.Async
