import MoulinMajority.Model.Field
/-! # The extension of degree 16 over the field of P elements

X^16 - 7 is irreducible modulo the 44-bit prime P, so F_P[X]/(X^16 - 7) is a
field. -/
open MoulinMajority.Check
noncomputable section
namespace MoulinMajority
open Classical Finset Polynomial
open Common (q Fq)
open Moulin.Engine (nth)

namespace ResharingField
instance : Fact (Irreducible (X ^ 16 - C 7 : Moulin.Fp[X])) :=
  ⟨two_pow_irreducible no_root 3⟩
end ResharingField

end MoulinMajority
