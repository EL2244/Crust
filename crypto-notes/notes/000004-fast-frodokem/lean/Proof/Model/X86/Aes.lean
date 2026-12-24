import Proof.Model.Aes

/-!
# The AES instructions of x86-64

The values of `VAESENC` and `VAESENCLAST` on one lane of 128 bits, as the transformations of
FIPS 197 on a block whose byte `i` is byte `i` of the lane.
-/

namespace FrodoAsm.X86

open Fips197

/-- One lane of `VAESENC`: a round of the cipher. -/
def aesenc (state key : BitVec 128) : BitVec 128 :=
  ADDROUNDKEY (MIXCOLUMNS (SHIFTROWS (SUBBYTES state))) key

/-- One lane of `VAESENCLAST`: the last round of the cipher, which does not mix the columns. -/
def aesenclast (state key : BitVec 128) : BitVec 128 :=
  ADDROUNDKEY (SHIFTROWS (SUBBYTES state)) key

end FrodoAsm.X86
