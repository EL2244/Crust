import Gyre.Async.Statement.Circuit.Base
/-! # The key values that key generation opens

Key generation makes trits from fresh values `a`. It opens `a a - l` and the cubes, and then it opens t = A s1 + s2.
The protocol splits these calls over two sessions. Key generation opens the values of the trits toward a blank output.
The resharing from that output then opens t on the output's values s1 and s2.

This module names s1 and s2 as key generation builds them, so that a game can give the blank output these values. -/
open Common

noncomputable section
namespace Gyre.Async.Arith
namespace Forms

variable {S : Type} [AddCommGroup S] [Module Fq S] [One S]

/-- Computes s1 and s2 as key generation builds them from the fresh values `a`, their squares `a2` and the opened cubes
`cube`, over 5,640 places.

The function asks `passing` for 5,632 places whose cube is nonzero. If these places exist, it derives a trit at each
of them. With s equal to the cube raised to the power 1862315, the trit is 1898495⁻¹ times (s⁻¹ `a` − s⁻² `a2`). Each
coefficient is 3 times trit 2c plus trit 2c + 1. Coefficients 0 to 1279 form s1, and coefficients 1280 to 2815 form
the 6 · 256 entries of s2.

If fewer places pass, the function returns `none`, and the result of key generation is then `none` as well. -/
def keyOf (a a2 : Fin 5640 → S) (cube : Fin 5640 → Fq) : Option (Vec 5 S × Vec 6 S) :=
  (passing 5632 (cube · ≠ 0)).map fun place =>
    let trit (i : ℕ) : S := let s := nth cube (place i) ^ 1862315
      (1898495 : Fq)⁻¹ • (s⁻¹ • nth a (place i) - s⁻¹ ^ 2 • nth a2 (place i))
    let coef (c : ℕ) : S := 3 • trit (2 * c) + trit (2 * c + 1)
    (fun c => coef c, fun c : Fin (6 * 256) => coef (1280 + c))

end Forms
end Gyre.Async.Arith
