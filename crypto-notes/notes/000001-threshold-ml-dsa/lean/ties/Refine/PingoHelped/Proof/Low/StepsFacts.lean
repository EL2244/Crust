import Refine.Pingo.Proof.Steps.Facts
import Refine.PingoHelped.Proof.Low.NamesLengths
/-! # Sizes of a row -/
noncomputable section
namespace Refine.PingoHelped
theorem row_facts {d r} (h : OnRow d r) : r.f + 1 ≤ r.active ∧ r.active ≤ r.T ∧ 5 ≤ r.T ∧ r.T ≤ 17 ∧ r.N ≤ 25 :=
  (by decide : ∀ r ∈ PingoHelped.rows, r.f + 1 ≤ r.active ∧ r.active ≤ r.T ∧ 5 ≤ r.T ∧ r.T ≤ 17 ∧ r.N ≤ 25) r h.2
end Refine.PingoHelped
