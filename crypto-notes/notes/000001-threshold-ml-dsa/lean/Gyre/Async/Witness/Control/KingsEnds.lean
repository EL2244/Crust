import Gyre.Async.Witness.Control.KingsDigest
import Gyre.Async.Witness.Control.KingsMasked

namespace Gyre.Async

namespace Control

namespace Kings

open Gyre.Async.Wit

def heldH : List (St → List Ac) :=
  summingH ++ [fun _ => each fun a => [fromOne a (.sums (.pre 0) [0, 0]), kg a .digestEcho],
    fun _ => each fun a => [kg a .digestHold]]

def endsSent (σ : St) (h j : ℕ) : Option (List Z) :=
  fromPosition σ h fun pay => match pay with
    | .ends _ _ j' xs => if j' = j then some xs else none
    | _ => none

def keyH (D : Stmts ℕ Z) : Z := wireH D 0 0 0 * wireH D 0 0 1

def readsEnds (σ : St) (h j : ℕ) (pf : Proof ℕ Z) : Bool :=
  onHeldDeal σ fun D => (endsSent σ h j).any fun e =>
    let ζ := zeta j pf
    decide (ζ ≠ 0 ∧ ((h : Z) * ζ * wireH D 1 0 1 - e.getD 0 0) *
      ((h : Z) * ζ * wireH D 1 0 0 - (e.getD 1 0 - weightsOf pf 3 * e.getD 0 0)) =
        (ζ * ((h : Z) - 1)) * (ζ * ((h : Z) - 1)) * keyH D)

def provingTwo : List (St → List Ac) :=
  [fun _ => [kg 0 .check], fun _ => each fun a => [ar a (.proofEcho sid (.pre 0) 1 2)],
    fun _ => [ar 1 (.proofHold sid (.pre 0) 1 2), ar 1 (.endsShow sid (.pre 0) 1 2)]]

theorem proved_leak : ctxH.Fails (Faults.only .proofInAnyStep) (ctxH.PairsHidden Faults.none) :=
  fails_of_run goodH preFreeH (ps := unprovedH ++ heldH ++ provingTwo)
    (t := fun σ => sentOff ctxH σ && (checkAt σ 0).any (readsEnds σ 3 2)) (by decide +kernel)
    fun σ h => not_hidden_off preFreeH rfl σ (Bool.and_eq_true_iff.1 h).1

def proofOfOne (σ : St) (u : Z) : Proof ℕ Z := ⟨(σ.procs[0]?).bind (·.heldDigest sid (.pre 0)), [], [u], [0, 0]⟩

def twoProofs : List (St → List Ac) :=
  provedH ++ heldH ++
    [fun σ => each fun a => [fromOne a (.check (.pre 0) (proofOfOne σ (if a = 0 then 1 else 2))),
      ar a (.proofEcho sid (.pre 0) 1 1), fromOne a (.proofEcho (.pre 0) 1 1 (proofOfOne σ (if a = 0 then 1 else 2)))],
    fun _ => [1, 2].flatMap fun a => [ar a (.proofHold sid (.pre 0) 1 1), ar a (.endsShow sid (.pre 0) 1 1)]]

def unmasked (ζ2 ζ3 a φ e2 e3 : Z) : Z :=
  2 * (ζ2 - ζ3) * φ - (2 * (1 - ζ3) * (e2 - ((1 - ζ2) * a + ζ2 * φ)) - (1 - ζ2) * (e3 - ((1 - ζ3) * a + ζ3 * φ)))

def readsTwoProofs (σ : St) : Bool :=
  onHeldDeal σ fun D => (endsSent σ 2 1).any fun e2 => (endsSent σ 3 1).any fun e3 =>
    let ζ2 := zeta 1 (proofOfOne σ 1)
    let ζ3 := zeta 1 (proofOfOne σ 2)
    let w := weightsOf (proofOfOne σ 1) 3
    let y := unmasked ζ2 ζ3 (wireH D 1 7 0) (wireH D 1 0 1) (e2.getD 0 0) (e3.getD 0 0)
    let g := unmasked ζ2 ζ3 (wireH D 1 7 1) (wireH D 1 0 0 + w * wireH D 1 0 1) (e2.getD 1 0) (e3.getD 1 0)
    decide (2 * (ζ2 - ζ3) ≠ 0 ∧ y * (g - w * y) = 2 * (ζ2 - ζ3) * (2 * (ζ2 - ζ3)) * keyH D)

theorem proofCount_leak : ctxH.Fails (Faults.only .proofHoldShort) (ctxH.PairsHidden Faults.none) :=
  fails_of_run goodH preFreeH
    (ps := twoProofs ++ [fun _ => [ar 0 (.proofHold sid (.pre 0) 1 1), ar 0 (.endsShow sid (.pre 0) 1 1)]])
    (t := fun σ => twoEnds σ && readsTwoProofs σ) (by decide +kernel)
    fun σ h => not_hidden_ends rfl σ (Bool.and_eq_true_iff.1 h).1

end Kings

end Control

end Gyre.Async
