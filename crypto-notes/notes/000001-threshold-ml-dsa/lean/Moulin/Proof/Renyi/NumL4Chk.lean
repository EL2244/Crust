import Mathlib

open Finset
open scoped Nat

namespace Moulin.Proof.Renyi.Num.L4

def T30 : Finset (ℕ × ℕ) := (Icc 1 1 ×ˢ range 10).filter fun x => 2 * x.1 ≤ x.2
def T12 : Finset (ℕ × ℕ) := (Icc 1 8 ×ˢ range 17).filter fun x => 2 * x.1 ≤ x.2 ∧ (2 ≤ x.1 ∨ 10 ≤ x.2)
def T6 : Finset (ℕ × ℕ) := (Icc 1 15 ×ˢ Icc 17 31).filter fun x => 2 * x.1 ≤ x.2

end Moulin.Proof.Renyi.Num.L4
