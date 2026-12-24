import Proof.Standards.Aes

/-!
# The AES instructions of aarch64

The values of `AESE` and `AESMC`, as the transformations of FIPS 197 on a block whose byte `i` is
byte `i` of the register.
-/

namespace FrodoAsm

open Fips197

/-- What `AESE` leaves in its destination `d`, with the source `n`: the sum of the two registers,
its bytes substituted and its rows shifted. -/
def aese (d n : BitVec 128) : BitVec 128 :=
  SHIFTROWS (SUBBYTES (ADDROUNDKEY d n))

/-- What `AESMC` leaves in its destination: the source with its columns mixed. -/
def aesmc (n : BitVec 128) : BitVec 128 :=
  MIXCOLUMNS n

end FrodoAsm
