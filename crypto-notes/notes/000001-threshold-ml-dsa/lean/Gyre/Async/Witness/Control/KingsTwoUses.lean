import Gyre.Async.Witness.Control.KingsMasked

namespace Gyre.Async

namespace Control

namespace Kings

open Gyre.Async.Wit

def barePartH (F : Faults) (σ : St) (D : Stmts ℕ Z) (k v : ℕ) : Option Z :=
  fromPosition σ 2 fun pay => match pay with
    | .part _ xs => some (xs.getD k 0 - ctxH.padAt F sid (.pre 0) (ctxH.trueKey Faults.none sid D) 2 v (1, 2))
    | _ => none

def readsDifference (F : Faults) (σ : St) : Bool :=
  onHeldDeal σ fun D => (barePartH F σ D 0 0).any fun a => (barePartH F σ D 1 3).any fun b =>
    decide (-34 * (b - a) = pointH D 2 3 - pointH D 2 0)

def indexRun : List (St → List Ac) := unprovedH ++ [fun _ => [kg 0 .part]]

theorem padIndex_leak : ctxH.Fails (Faults.only .padSameIndex) (ctxH.PairsHidden Faults.none) :=
  fails_of_run goodH preFreeH (ps := indexRun)
    (t := fun σ => sentOff ctxH σ && readsDifference (Faults.only .padSameIndex) σ) (by decide +kernel)
    fun σ h => not_hidden_off preFreeH rfl σ (Bool.and_eq_true_iff.1 h).1

def splitSums : List (St → List Ac) :=
  unprovedH ++ summingH ++
    [fun _ => each fun a => [fromOne a (.sums (.pre 0) [if a = 0 then 1 else 0, 0]), kg a .digestEcho],
      fun σ => (each fun a => ((σ.procs[a]?).bind (·.echoedDigest sid (.pre 0))).toList.map fun dg =>
        fromOne a (.digest dg)) ++ [1, 2].flatMap fun a => [kg a .digestHold, kg a .check]]

def checkSent (σ : St) (h : ℕ) : Option (Proof ℕ Z) :=
  fromPosition σ h fun pay => match pay with
    | .check _ pf => some pf
    | _ => none

def readsTwoDigests (σ : St) : Bool :=
  onHeldDeal σ fun D => (checkSent σ 2).any fun p2 => (checkSent σ 3).any fun p3 => (checkSent σ 4).any fun p4 =>
    p3.dg.any fun dg => decide (weightsOf p2 3 - weightsOf p3 3 ≠ 0 ∧
      3 * p2.ts.headD 0 - (ctxH.chkOn Faults.none sid (pubOn D) (.pre 0) 1 dg (ctxH.truePt sid 1) +
        3 * p3.ts.headD 0 - p4.ts.headD 0) = 3 * (weightsOf p2 3 - weightsOf p3 3) * pointH D 2 3)

theorem fails_two {F : Faults} {last : List Ac} (h : playK ctxH F (splitSums ++ [fun _ => last]) State.init
    (fun σ => noLuckIn ctxH σ && (twoDigests σ && readsTwoDigests σ)) = true) :
    ctxH.Fails F (ctxH.PairsHidden Faults.none) :=
  fails_of_run goodH preFreeH h fun σ k => not_hidden_two rfl σ (Bool.and_eq_true_iff.1 k).1

theorem heldDigest_leak : ctxH.Fails (Faults.only .checkUnheld) (ctxH.PairsHidden Faults.none) :=
  fails_two (last := [kg 0 .check]) (by decide +kernel)

theorem echoHash_leak : ctxH.Fails (Faults.only .digestAnyEcho) (ctxH.PairsHidden Faults.none) :=
  fails_two (last := [kg 0 .digestHold, kg 0 .check]) (by decide +kernel)

theorem digestCount_leak : ctxH.Fails (Faults.only .digestHoldShort) (ctxH.PairsHidden Faults.none) :=
  fails_two (last := [kg 0 .digestHold, kg 0 .check]) (by decide +kernel)

end Kings

end Control

end Gyre.Async
