import Potluck.Spec.ThresholdStatement
import Potluck.Spec.SingleClosed
/-!
# The threshold protocol is unforgeable, in the random oracle model

This composes `ThresholdStatement.lean` with `SingleStatement.lean`; the proof is in `Potluck/Main.lean`.
Key generation and the box are ideal, and here the box calls the random oracle. The assumption terms are
those of `preBoundWith`, for the explicit reductions.
-/
namespace Faest

/-- Every statistical term, for `Q` queries to each hash and to the PRF. -/
def Group.epsAll (G : Group) (Q : Nat) (q : Group.Budget) : Rat :=
  (if G.C.P.em then 11 else 27) * (Q + (q.round1 + q.round2) + 1024 * (q.sign + q.presign + 1) : Nat) / 2 ^ G.C.P.lam

/-- Existential and strong unforgeability, under single use and adaptive corruption. -/
def ThresholdUnforgeable : Prop := ForAllGroups fun G A q =>
  ∀ (strong : Bool) (Q : Nat) (η : Rat),
    G.C.TablesOK → q.sign + q.presign ≤ 2 ^ 64 → (∀ tag, q.hash tag ≤ Q) → q.prf ≤ Q → 0 ≤ η →
    probROM (G.game strong A) ≤ G.C.preBoundWith strong (G.reduction A) η (G.epsAll Q q)

end Faest
