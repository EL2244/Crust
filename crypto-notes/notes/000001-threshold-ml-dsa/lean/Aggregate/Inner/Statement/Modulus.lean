import Mathlib
/-! # The modulus of a key's matrix

This module defines `P`, the product q q' of ML-DSA's prime q = 8,380,417 and the second prime q' = 8,257,537.
-/

open Finset

namespace Aggregate.Iop.RingPair

/-- `P` is the modulus q q' = 8,380,417 times 8,257,537, the product of ML-DSA's prime and the second prime. Coefficients
of a key's matrix are values below `P`. -/
def P : ℕ := 8380417 * 8257537

end Aggregate.Iop.RingPair
