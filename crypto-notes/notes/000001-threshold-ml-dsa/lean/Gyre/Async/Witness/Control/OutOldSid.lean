import Gyre.Async.Proof.Model.DealingWit
import Gyre.Async.Witness.Control.EndsKeyed
import Gyre.Async.Witness.Control.EndsOldSid

namespace Gyre.Async

namespace Wit

def staleAcks : List (St → List Ac) :=
  [fun σ => (each fun a => [.approve a (.task .reshare 8 (some (keyedE σ)) committee2 committee2)]) ++
      reading (.opn (moveE σ)) ++ each fun a => [.loc a (.join (moveE σ))],
    fun σ => each fun a => [.loc a (.deal (.deal (moveE σ) 1 ((keys (a + 3)).take 3) [(a + 1) % 3 + 1]))]] ++
  (dealing moveE).drop 1 ++ deciding moveE .fix (fun σ => .fix (moveE σ) (acksAll σ (hsE σ))) ++
  opening moveE .coms ++ showing moveE committee2

def staleShape (σ : St) : Bool :=
  (madeOut σ (moveE σ)).any fun o => ((ctxE false plan0).readShare 0 o 1).any fun sh =>
    decide (sh.length = o.body.chunks) && binaryOpenings sh && !(ctxE false plan0).sharePass Faults.none o 1 sh

theorem stale_run : playK (ctxE false plan0) (Faults.only .fixOldSid) (keygenPhasesE ++ resharePhasesE ++ staleAcks)
    State.init (fun σ => noLuckIn (ctxE false plan0) σ && (badReadB (ctxE false plan0) σ 1 && staleShape σ)) = true := by
  rw [BoxD.playK_steps]; decide +kernel

theorem outputsTrue_needs_ownAcks : (ctxE false plan0).Fails (Faults.only .fixOldSid)
    ((ctxE false plan0).OutputsTrue Faults.none) :=
  fails_of_run goodE preFreeE stale_run fun _ h => not_outputsTrue bitsOkE (Bool.and_eq_true_iff.1 h).1

end Wit

end Gyre.Async
