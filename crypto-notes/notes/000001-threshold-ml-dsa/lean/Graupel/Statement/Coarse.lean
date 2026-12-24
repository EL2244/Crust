import Graupel.Statement.Plain
/-! # Graupel: w on fewer than 14 bits

The forms with tokens open w on 14 - d bits, for d up to 5. A value on 14 - d bits is
held modulo 2 ^ 14. The outputs of roundCoarse and lowBits lie below 2 ^ (14 - d). Their sums and differences need not,
and widen drops the top d bits. Graupel/Witness/CoarseSpec states the formula and what widen forgets.

Fewer bits cost precision. In steps of q / 2 ^ 14, the opened sum of T roundings lies within T 2 ^ d / 2 of w: 48, 104, 120
and 134 steps at 3, 13, 30 and 67 members, against 64 at 128 members on 14 bits. Crews of 62 to 67 can pass the margin of
122 steps in the score of an offset. No claim gives the loss in the rate of signing. -/
namespace Graupel
open Common

/-- The rounding of w to 14 - d bits. For d > 0 it is no function of round14. -/
def roundCoarse (d : Fin 6) (w : Vec 6 Fq) : Rounded := fun i => ((roundTo (14 - d) w i).val : ℕ)
/-- The reduction modulo 2 ^ (14 - d), which is not the LowBits of FIPS 204. A stream on 14 bits that is cut in this way is
the stream on 14 - d bits that reads each of its values from two bytes. -/
def lowBits (d : Fin 6) (v : Rounded) : Rounded := fun i => ((v i).val % 2 ^ (14 - d.val) : ℕ)
/-- The value on 14 bits that the pick of offsets reads: 2 ^ d times the opened sum. It reads v modulo 2 ^ (14 - d). -/
def widen (d : Fin 6) (v : Rounded) : Rounded := 2 ^ d.val • v
end Graupel
