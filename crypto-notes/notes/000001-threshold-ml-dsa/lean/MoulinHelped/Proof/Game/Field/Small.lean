import MoulinHelped.Model.MacField
import MoulinHelped.Proof.Game.Field
/-! # The field of degree 4 over F_P of the MACs of the fast phase: X^4 - 7 is irreducible -/
open MoulinMajority.Check
noncomputable section
namespace MoulinHelped.MacField
open Classical Finset Polynomial
open Common (q Fq)
open Moulin.Engine (nth)

instance : Fact (Irreducible (X ^ 4 - C 7 : Moulin.Fp[X])) :=
  ⟨two_pow_irreducible no_root 1⟩
end MoulinHelped.MacField
