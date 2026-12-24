import Gyre.Async.Witness.Control.KingsList
import Gyre.Async.Witness.Control.KingsRun

namespace Gyre.Async

namespace Control

namespace Kings

open Gyre.Async.Wit

theorem pairsHidden_needs_padIndex : ctxL.Fails (Faults.only .padSameIndex) (ctxL.PairsHidden Faults.none) :=
  fails_of_run goodL preFreeL (ps := unproved [2, 3] ++ [fun _ => [kg 0 .part]]) (t := sentOff ctxL)
    (by decide +kernel) (not_hidden_off preFreeL rfl)

def dealOf (σ : St) : Stmts ℕ Z := ((σ.procs[0]?).bind fun x => Ctx.gateDeal Faults.none x sid 1).getD []

def valsAt (σ : St) (j : ℕ) : List Z := ctxL.stepVals Faults.none sid (pubOn (dealOf σ)) (.pre 0) (ctxL.truePt sid j)

def summing : List (St → List Ac) :=
  [fun σ => (each fun a => [kg a .part]) ++ [0, 1].map fun a => fromOne a (.part (.pre 0)
      (ctxL.partVals Faults.none sid (.pre 0) [1, 2, 3] (a + 2) 1 [0, 0, 0, 0]
        (ctxL.trueKey Faults.none sid (dealOf σ)))),
    fun _ => [kg 0 .kingSum, kg 1 .kingSum]]

def lastSums (s0 s3 : St → Z) : St → List Ac := fun σ =>
  each fun a => [fromOne a (.sums (.pre 0) [s0 σ, s3 σ]), kg a .digestEcho]

def fixedSum (σ : St) : Z := weighted (weights []) (valsAt σ 0)

def sumOf (σ : St) (k : ℕ) : Z := (((σ.procs[2]?).bind (·.vecOf sid k (20, some (.pre 0), 1, 0))).getD []).headD 0

theorem pointsTrue_needs_hashedSums : ctxL.Fails (Faults.only .weightsNoSums) (ctxL.PointsTrue Faults.none) ∧
    ctxL.Fails (Faults.only .weightsNoSums) (ctxL.DecodedTrue Faults.none) :=
  fails_both goodL preFreeL (fun _ => rfl) (ps := unproved [2, 3] ++ summing ++
    [lastSums (fun σ => fixedSum σ - 2 * sumOf σ 2 - 3 * sumOf σ 3) fun _ => 0, checking,
      fun σ => taking (fixedSum σ) [1, 2, 3, 4] σ]) (by decide +kernel)

def otherCheck (σ : St) : Pay ℕ Z :=
  .check (.pre 0) (ctxL.checkOn Faults.none sid (pubOn (dealOf σ)) (.pre 0) 1 ⟨sid, dealOf σ, .pre 0, []⟩
    (ctxL.truePt sid 1))

def standing : List (St → List Ac) :=
  [fun _ => each fun a => [1, 2, 3].map fun j => ar a (.proofEcho sid (.pre 0) 1 j),
    fun _ => each fun a => [1, 2, 3].flatMap fun j =>
      [ar a (.proofHold sid (.pre 0) 1 j), ar a (.endsShow sid (.pre 0) 1 j)],
    fun _ => ([1, 2, 3].map fun j => ar 0 (.endsDec sid (.pre 0) 1 j [2, 3, 4])) ++
      [ar 0 (.take sid (.pre 0) [1, 2, 3]), .loc 0 (.out (.give sid 1))]]

theorem pointsTrue_needs_oneDigestTest :
    ctxL.Fails (fun g => Faults.only .checkAnyDigest g || Faults.only .echoAnyDigest g) (ctxL.PointsTrue Faults.none) ∧
    ctxL.Fails (fun g => Faults.only .checkAnyDigest g || Faults.only .echoAnyDigest g)
      (ctxL.DecodedTrue Faults.none) :=
  fails_both goodL preFreeL (fun _ => rfl) (ps := proved [2, 3] ++ summing ++
    [lastSums (fun σ => (valsAt σ 0).getD 0 0 - 3 * (valsAt σ 1).getD 0 0 + 3 * weighted (weights []) (valsAt σ 1))
        fun σ => (valsAt σ 0).getD 3 0 - 3 * (valsAt σ 1).getD 3 0,
      fun σ => checking σ ++ each fun a => [fromOne a (otherCheck σ)]] ++ standing) (by decide +kernel)

end Kings

end Control

end Gyre.Async
