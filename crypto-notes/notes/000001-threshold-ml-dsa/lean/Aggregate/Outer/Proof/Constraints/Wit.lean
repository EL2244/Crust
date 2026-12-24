import Aggregate.Outer.Statement.FieldInstances
/-! # Coefficients for a witness of the outer constraint system

This module defines `good`, the coefficients with which four matrices read the statement's word 0 in the witness of Outer/Proof/Verifier/Wit.lean. -/

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop
namespace Front

open Aggregate.Iop.Fields

/-- `good j x` is the coefficient with which matrix `j` reads the statement's word 0 at row `x`. It is 1 for matrices 0, 1
and 2 at row 1 (a row with xg = 0) and row 16 (a row with xg = 1), and 0 in every other case, so matrix 3 is zero. -/
noncomputable def good (j : Fin 4) (x : ℕ) : E4 := if j ≠ 3 ∧ (x = 1 ∨ x = 16) then 1 else 0

end Front
end Aggregate.Iop
