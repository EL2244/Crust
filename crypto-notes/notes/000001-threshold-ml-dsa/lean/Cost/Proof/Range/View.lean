import Cost.Proof.Range.Cert
import Cost.Proof.Range.Shared
/-! # Settings that share the sizes of a form -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Range
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
variable {F : Form}
/-- What the layers ask of a move, and what they get: spare lots show short vectors. -/
def Fit {G : Setting} (W : ℕ) (y : Move G) : Prop := Neat y ∧ (code y).size ≤ W
def Shows {G : Setting} : (y : Move G) → y.Reply → Prop | .ask _ _ .spares, r => ∀ v ∈ r, ∀ i b, Little 24 (v i b).2.1 | _, _ => True
/-- The test for queries, on the code of a move. -/
abbrev isQuery : Code := ap .sub (.num 2) .fst
theorem tells_query {G : Setting} (y : Move G) : Tells (code y) y.isHash isQuery := by
  have t (j : ℕ) (v : Val) (b : Bool) (h : j < 4) (e : 2 ≤ j ↔ ¬ b) : Tells (pair (num j) v) b isQuery :=
    ⟨num (2 - j), Nat.size 2 + 1 + 1 + 1 + (Nat.size 2 + j.size + 1) + 1, rfl, by
      have := Nat.size_le.2 (show j < 2 ^ 2 from h); rw [show Nat.size 2 = 2 by decide]; omega, by rw [← e, num.injEq]; omega⟩
  cases y <;> exact t _ _ _ (by simp) (by simp [Move.isHash])
end Cost.Range
