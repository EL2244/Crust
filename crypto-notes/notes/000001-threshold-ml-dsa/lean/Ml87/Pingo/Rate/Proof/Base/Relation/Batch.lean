import Ml87.Glaze.Common.Tools.RingConj
import Ml87.Pingo.Rate.Statement.Shape
-- A copy of `Pingo.Relation.Proof.Batch`, cut to what is used here.
/-! # The adjoint of an integer element is its conjugate -/
noncomputable section
namespace Pingo.Relation
open Finset Coin Scores Common.Negacyclic
variable {R : Type} [CommRing R]

theorem adjoint_eq (c : Fin 256 → ℤ) : (fun k => (adjoint c k : R)) = conj fun k => (c k : R) := funext fun k => by
  simp only [adjoint, conj]; split_ifs <;> simp

end Pingo.Relation
