import Quantum.Proof.RangePlan
/-! # The products of the nodes for small degrees, by computation -/
namespace Quantum.Range.Poly
open Finset

/-- The whole numbers whose inverses are the nodes. -/
def rr (D i : ℕ) : ℕ := 2 * D ^ 3 / (3 * i ^ 2)

theorem small : ∀ D < 26, ∀ i ∈ Icc 1 (D - 1),
    ∏ _j ∈ (Icc 1 (D - 1)).erase i, rr D i ≤ 2 * ∏ j ∈ (Icc 1 (D - 1)).erase i, Nat.dist (rr D j) (rr D i) := by
  decide +kernel
end Quantum.Range.Poly
