import Model.Sign.Sample
import Model.Sign.Lift
namespace Sig
open Lean.Grind NP
attribute [local irreducible] sumTo

theorem nu_coeff (g : Nat → Int) (c : NP Int) (s : Nat → NP Int) (i j : Nat) :
    (nu g c s i).coeff j = 2 * g i * (c * s i).coeff j := by
  rw [nu, Semiring.mul_assoc, coeff, C_mul_f]; rfl

end Sig
