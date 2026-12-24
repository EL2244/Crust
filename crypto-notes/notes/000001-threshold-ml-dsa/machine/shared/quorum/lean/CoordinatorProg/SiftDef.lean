import MoulinProg.LPolyC
import CoordinatorProg.SiftCode
import Coordinator.Decode
/-! Rows of values in arrays. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open Fields MM Threshold.Lang Threshold.Moulin Lean.Grind Classical
variable {p : Nat} [FermatPrime p]

/-- Row k of a holds the first n values of the entry of X[k]. -/
abbrev Grid (a : Vec) (X : List Place) (n : Nat) (e : Place → List (Zp p)) : Prop := IsV a (X.length * n) fun z => (e X[z / n]!).getD (z % n) 0
/-- The first d + 1 rows of a and points of x give the family c. -/
def Found (pt : Place → Zp p) (d n : Nat) (c : Zp p → List (Zp p)) (a x : Vec) : Prop :=
  d < x.size ∧ (d + 1) * n ≤ a.size ∧ ∃ G e, Distinct pt G ∧ G.length = d + 1 ∧ IsPts (slice x 0 (d + 1)) pt G ∧ Grid (slice a 0 ((d + 1) * n)) G n e ∧
    ∀ y, c y = tab n fun t => interp pt G (fun i => (e i).getD t 0) y
end Threshold.JPf
