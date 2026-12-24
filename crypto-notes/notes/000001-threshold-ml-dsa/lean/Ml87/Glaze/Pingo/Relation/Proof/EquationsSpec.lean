import Common.Oracle
import Ml87.Common.Dist
import Ml87.Glaze.Pingo.Scores.Proof.ShellsSpec
-- A copy of `Pingo.Relation.Statement.Equations`, cut to what is used here, with no constant changed.
/-! # A self-adjoint element from its first half

This is a tool for the proofs on the precision of the printed programs (`Game/Proof/Fixed/CentreKey`), and no claim of Glaze reads it, while those of `Ml87/Pingo` do. -/
noncomputable section
namespace Pingo.Relation
open Finset

variable {R : Type} [CommRing R]

/-- A self-adjoint element of `R[X]/(X^256 + 1)` with the given coefficients 0 to 127: coefficient `256 - t` is the negative
of coefficient `t`, and coefficient 128 is zero. -/
def whole (κ : Fin 128 → R) (m : Fin 256) : R :=
  if h : m.val < 128 then κ ⟨m, h⟩ else if h' : 128 < m.val then -κ ⟨256 - m, by omega⟩ else 0

end Pingo.Relation
