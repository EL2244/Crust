import Rime.Mldsa87.Proof.Figures.NumSpec
import Rime.Mldsa87.Stamped.Statement
import Rime.Witness.Live.Spec
/-! # The stamped form: witnesses under the bound

The worlds have toy primitives, and the wins come by luck on the oracles. The opening sampler is a table. So the
witnesses show that no premise is empty, and no more. -/
noncomputable section
namespace Rime.Mldsa87.Bound
open Classical Finset Shared.Games Common Rime.Mldsa87.Stamped
/-- passRate is above 0 at each row, so no bound divides by 0. -/
def Passes : Prop := ∀ e ∈ Num.table, ∀ W, 0 < Box.passRate (setting e.row W)
/-- At each row, for each gadget, each δ above 0 and each s from 10 on, some allowed choice takes the row's order and
widths and a sampler within δ of its laws that serves all cells of positive mass. -/
def Chosen : Prop := ∀ e ∈ Num.table, ∀ (gad : Mat → Cols e.row) (δ s : ℝ), 0 < δ → 10 ≤ s →
  ∃ (n : ℕ) (x : Choice e.row (Fin (n + 1))), x.Ok ∧ x.a = e.high ∧ x.w.one = e.one ∧ x.w.two = e.two ∧ x.s = s ∧ x.O.gad = gad ∧
    1 / 2 ^ 13 ≤ x.O.share ∧ x.O.far ≤ δ ∧ x.O.farSum ≤ δ ∧ x.O.lost = 0
/-- At 2 of 3 and 2 of 2, one adversary meets the hypotheses of Counted and Quantum and wins both games with a chance
above 0. -/
def Met : Prop := ∀ z ∈ Rime.Live.sizes, ∃ e ∈ Num.table, e.row.t = z.1 ∧ e.row.n = z.2.1 ∧
  ∃ (W : World e.row.n) (C' : PieceSet (setting e.row W)) (ld : Fin e.row.n) (n : ℕ) (x : Choice e.row (Fin (n + 1)))
    (A : Foe (signer e.row W)) (h N : ℕ), #W.C = z.2.2 ∧ 1 ≤ W.qG ∧ 1 ≤ W.qS ∧ Fit C' ld ∧ x.Ok ∧ A.Caps Call.isOra 1 1 1 h ∧
    (∀ i, Law.Calls Call.isOra (A.shadow i) (h + 1)) ∧ Sends Call.isOra A.shadow N ∧
    growth W (.counted (h + 1)) N ≤ 8 * x.s ^ 2 ∧ growth W (.looks 1 1 h) N ≤ 8 * x.s ^ 2 ∧
    0 < (four e.row W).chance A.shadow ∧ 0 < (zero e.row W).chance A.shadow
/-- The witnesses together. -/
def Witnesses : Prop := Passes ∧ Chosen ∧ Met
end Rime.Mldsa87.Bound
