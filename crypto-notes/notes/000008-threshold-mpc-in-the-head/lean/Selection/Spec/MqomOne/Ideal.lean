import Selection.Spec.Mqom.Ideal
import Selection.Spec.MqomOne.Scheme
/-! # The ideal-cipher bound for one tree (`simulators:mqom` (b)) -/
namespace Selection.MqomOne
open Faest Selection.Mqom
variable {P : Params}

/-- Calls of `Rec` on the nodes of one session. -/
def nodeCalls (P : Params) : Nat := 6 * leafCount P - 1

/-- On `qp` sessions, `D` makes at most `q` calls of the cipher under keys whose last bit is 0. -/
def Budget (D : (scheme P).Distinguisher) (qp q : Nat) : Prop :=
  ∀ pk l, l.length = qp → (D pk l).AtMost (S := O P) Call.counts q

def advZkIdeal (H : Hashes P) (qp : Nat) (D : (scheme P).Distinguisher) : Rat :=
  icm fun E => (scheme P).advZk ((cipherIn H).fns E) sim qp D

def IdealBound : Prop := ∀ P (H : Hashes P) (ν qp q : Nat) D, Budget D qp q →
  let qE := q + genCalls P + qp * nodeCalls P
  let bound : Rat := 2 * ν * qE / 2 ^ 128 +
    choose qp (ν + 1) / 2 ^ (104 * ν) + qp ^ 2 * (P.tau * (depth P + 5)) / 2 ^ 232
  advZkIdeal H qp D ≤ bound ∧ -advZkIdeal H qp D ≤ bound

/-- The budget counts both directions of the cipher under keys that end in 0, and nothing else. -/
def BudgetCounts : Prop := ∀ P (c : Mqom.Call) q,
  Budget (P := P) (fun _ _ => .query c fun _ => .pure true) 0 q ↔
    match c with | .enc k _ | .dec k _ => k.val.msb ∨ 1 ≤ q | .hash .. => True

end Selection.MqomOne
