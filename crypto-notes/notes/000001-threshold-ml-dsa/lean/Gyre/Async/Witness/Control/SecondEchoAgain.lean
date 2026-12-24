import Gyre.Async.Witness.Control.SecondTwoProofs

namespace Gyre.Async

namespace Fallback

open Gyre.Async.Wit

def secondProof : List (St → List Ac) :=
  upToTwo ++ sendAll ++
    [fun _ => each fun a => [fromFour a (.proof (.pre 0) (withMasked 0)), ar a (.proofEcho late (.pre 0) 2 4)],
      fun _ => [ar 0 (.proofHold late (.pre 0) 2 4), ar 0 (.endsShow late (.pre 0) 2 4),
        fromFour 1 (.proof (.pre 0) (withMasked 1)), fromFour 2 (.proof (.pre 0) (withMasked 1))]]

def secondEcho : List (St → List Ac) :=
  [fun _ => [ar 1 (.proofEcho late (.pre 0) 2 4), ar 2 (.proofEcho late (.pre 0) 2 4),
      fromFour 1 (.proofEcho (.pre 0) 2 4 (withMasked 1))],
    fun _ => [ar 1 (.proofHold late (.pre 0) 2 4), ar 1 (.endsShow late (.pre 0) 2 4)]]

def echoPair : Faults := fun g => Faults.only .actAgain g || Faults.only .keepLast g

def heldBy (σ : St) (a : ℕ) : Bool :=
  (σ.procs[a]?).any fun x => decide (Fact.proofHeld late (.pre 0) 2 4 (withMasked a) ∈ x.mem)

theorem heldBy_sound {σ : St} {a : ℕ} (h : heldBy σ a = true) :
    σ.Had (.proofHeld late (.pre 0) 2 4 (withMasked a)) := by
  obtain ⟨x, hx, h⟩ := (Option.any_eq_true _ _).1 h
  exact ⟨x, List.mem_of_getElem? hx, of_decide_eq_true h⟩

theorem oneProof_needs_oneEcho : ctxP.Fails echoPair State.OneProof ∧
    ctxP.Fails echoPair (ctxP.PointsTrue Faults.none) ∧ ctxP.Fails echoPair (ctxP.KeyHidden Faults.none) := by
  have h : playK ctxP echoPair (secondProof ++ secondEcho) State.init (fun σ => noLuckIn ctxP σ &&
      ((heldBy σ 0 && heldBy σ 1) && (twiceTest 4 σ && isKey σ (fromSplit σ 2 1)))) = true := by
    decide +kernel
  refine ⟨fails_of_run goodP preFreeP h fun σ k hO => ?_, fails_of_run goodP preFreeP h fun σ k => ?_,
    fails_of_run goodP preFreeP h fun σ k => ?_⟩ <;> simp only [Bool.and_eq_true] at k
  · exact absurd (hO.1 _ _ _ _ _ _ (heldBy_sound k.1.1) (heldBy_sound k.1.2)) (by decide)
  · exact (twice_fails k.2.1).1
  · exact (twice_fails k.2.1).2

end Fallback

end Gyre.Async
