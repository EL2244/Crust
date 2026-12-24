import Gyre.Async.Proof.Model.DealingWit
import Gyre.Async.Witness.Control.KingsWeights

namespace Gyre.Async

namespace Control

namespace Kings

open Gyre.Async.Wit

def zeroPart (σ : St) (a : ℕ) : Ac :=
  fromOne a (.part (.pre 0) [(ctxL.trueParts Faults.none sid (pubOn (dealOf σ)) (.pre 0) 1 (a + 2)).headD 0 -
    (valsAt σ 0).getD (a + 1) 0])

def heldDg (σ : St) : Digest ℕ Z := ⟨sid, dealOf σ, .pre 0, [7, 0, 0, 0]⟩

def heldSum (σ : St) : Z := weighted (weights [7, 0, 0, 0]) (valsAt σ 0)

def heldCheck (σ : St) : Proof ℕ Z :=
  ctxL.checkOn Faults.none sid (pubOn (dealOf σ)) (.pre 0) 1 (heldDg σ) (ctxL.truePt sid 1)

def unheldTake : List (St → List Ac) :=
  [fun σ => (each fun a => [kg a .part]) ++ [zeroPart σ 0, zeroPart σ 1],
    fun _ => [kg 0 .kingSum, kg 1 .kingSum],
    fun σ => each fun a => [fromOne a (.sums (.pre 0) (if a = 0 then [heldSum σ, 0] else [7, 0])), kg a .digestEcho],
    fun σ => [1, 2].flatMap fun a => [fromOne a (.digest (heldDg σ)), kg a .digestHold, kg a .check,
      fromOne a (.check (.pre 0) (heldCheck σ))],
    fun σ => [1, 2].flatMap fun a => [1, 3, 4].flatMap fun j => [ar a (.proofEcho sid (.pre 0) 1 j),
      fromOne a (.proofEcho (.pre 0) 1 j (((σ.procs[1]?).bind fun x => x.firstProof sid (.pre 0) 1 j).getD (heldCheck σ)))],
    fun σ => ([1, 2].flatMap fun a => [1, 3, 4].flatMap fun j =>
        [ar a (.proofHold sid (.pre 0) 1 j), ar a (.endsShow sid (.pre 0) 1 j)]) ++
      [fromOne 0 (.check (.pre 0) (heldCheck σ))] ++ [1, 3, 4].map fun j =>
        fromOne 0 (.proofEcho (.pre 0) 1 j (((σ.procs[1]?).bind fun x => x.firstProof sid (.pre 0) 1 j).getD
          (heldCheck σ))),
    fun σ => ([1, 3, 4].flatMap fun j => [ar 0 (.proofHold sid (.pre 0) 1 j),
        fromOne 0 (.ends (.pre 0) 1 j (ctxL.endsOn Faults.none sid (pubOn (dealOf σ)) (.pre 0) 1 j
          (((σ.procs[1]?).bind fun x => x.heldProof sid (.pre 0) 1 j).getD (heldCheck σ)) (ctxL.truePt sid 1)))]),
    fun _ => ([1, 3, 4].map fun j => ar 0 (.endsDec sid (.pre 0) 1 j [1, 3, 4])) ++
      [ar 0 (.take sid (.pre 0) [1, 3, 4]), .loc 0 (.out (.give sid 1))]]

theorem pointsTrue_needs_heldSums :
    ctxL.Fails (fun g => Faults.only .takeSumsUnheld g || Faults.only .checkAnyDigest g || Faults.only .holdUnechoed g)
      (ctxL.PointsTrue Faults.none) ∧
    ctxL.Fails (fun g => Faults.only .takeSumsUnheld g || Faults.only .checkAnyDigest g || Faults.only .holdUnechoed g)
      (ctxL.DecodedTrue Faults.none) :=
  fails_both goodL preFreeL (fun _ => rfl) (ps := proved [2, 3] ++ unheldTake)
    (by rw [BoxD.playK_steps]; decide +kernel)

end Kings

end Control

end Gyre.Async
