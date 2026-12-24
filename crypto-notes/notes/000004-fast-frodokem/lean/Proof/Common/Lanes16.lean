import Proof.Common.LanesWide
import Proof.Common.LanesWideUnary
import Proof.Common.SubwordShift

/-!
# Sixteen words in a vector register

A vector instruction of AVX2 on 16-bit lanes computes a function of each lane. Lane `j` of a
256-bit register `X` is `lane16 X j`, the field of 16 bits at bit `16 * j`.
-/

namespace FrodoAsm

/-- Lane `j` of sixteen lanes of 16 bits of a vector. -/
abbrev lane16 (x : BitVec 256) (j : Nat) : BitVec 16 := bits_at x (16 * j) 16

end FrodoAsm
