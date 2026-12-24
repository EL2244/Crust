import Potluck.Spec.TightStatement
import Faest.QProof.IcmForgeNum
open Faest

/-- With the values of `Tight.Generic`, `Tight.bound` exceeds 1/2 one bit above the figures of `Tight.Numbers`. -/
theorem tight_numbers_sharp (s : ParamSet) (T b) :
    let C := faest s T b
    let q : Nat := 2 ^ (if C.P.lam = 128 then 51 else if C.P.lam = 192 then 82 else 113)
    let generic (p : Rat) : Rat := (64 * p ^ 2 + 8 * 2 ^ 86) / 2 ^ C.P.lam
    1 / 2 < 44 * C.P.lam * (generic ((if C.P.lam = 128 then 16 else 30) * q) + Quantum.stat C q 0)
      + 20 * (64 + 3) ^ 2 * (generic q + 1 / 2 ^ 45) := by
  simp only [Quantum.stat, show (faest s T b).P = s.params from rfl]; clear T; cases s <;> decide +kernel

section
open Ctx QI.Forge

/-- The bound of `QLevelsIdeal` on strong forgeries, with `k` times the value of the row for A1. -/
def scaledA1 (k : Rat) (C : Ctx) (r : QRow) (q qs : Nat) : Rat :=
  let om (ε : Rat) := omega C rtUp (qBudget q qs) qs r.eta (2 ^ 20 / 2 ^ C.P.lam) (1 + 1 / 2 ^ 10) (muV C q qs)
    (k * r.adv r.lf C.P.lam q) ε (1 / 2 ^ C.P.lam)
  let W := om (ccE true C (qBudget q qs) qs + if C.P.em then injV C q qs else C.qEpsAmb rtUp (qBudget q qs) qs)
  C.qEpsColl rtUp (qBudget q qs) qs + match r.game with
  | .rand => (W + 2 * (q : Rat) * rtUp (qs / 2 ^ C.P.lam) * om 0) ^ 2
  | .det => (W + rtUp q * om 0) ^ 2
  | .once => (W + 2 * (q : Rat) * rtUp ((1 : Nat) / 2 ^ C.P.lam)) ^ 2

/-- In the first three rows the value assumed for A1 is the main term: without it the bound is below 1/64. The rows also hold with
9/8 of it, which covers the term in `p²` of `QIdealPRG` at `p = 29 q` (FAEST-EM: if `c = 0`), as 64 · 29² / 3 ≤ 9/8 · 2^14. -/
theorem a1_leads (s : ParamSet) : let C := faest s (tab0 _) false
    (qRows.take 3).all (fun r => (r.logQ C.P.lam).all fun e =>
      let v (k : Rat) := scaledA1 k C r (2 ^ e) (2 ^ 64)
      decide (v 0 ≤ 1 / 64 ∧ 20 * v 0 ≤ v 1 ∧ v (9 / 8) ≤ 1 / 2)) ∧ (64 * 29 ^ 2 / 3 : Rat) ≤ 9 / 8 * 2 ^ 14 := by
  cases s <;> decide +kernel

end
