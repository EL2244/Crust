import NistP.Protocol.ApiExec
import NistP.Protocol.Rfc6979
import NistP.Protocol.Ecdsa
/-! # Digests as numbers -/
namespace NistP.SmallBase
open Exec Exec.Rfc6979 Hash

/-- STATUS: `bits2int` is below `2 n`, so one subtraction reduces it. -/
theorem bits2int_lt (C : Curve) (b : Bytes) : bits2int C.toParams b < 2 * C.n := by
  have := (bits2int_spec C.toParams b).1
  have := C.n_lower; have := C.bits_large
  have : 2 ^ C.bits = 2 * 2 ^ (C.bits - 1) := by rw [← pow_succ']; congr 1; omega
  omega

end NistP.SmallBase
