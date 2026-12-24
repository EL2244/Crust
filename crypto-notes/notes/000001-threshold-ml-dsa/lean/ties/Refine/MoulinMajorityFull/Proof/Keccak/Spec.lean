import Mathlib
import Fips204.Proof.Keccak
/-! # Keccak-f[1600] and the encodings of SP 800-185

These are the definitions of Fips204.Statement.Keccak, which takes them from note 000014, and the rounds on lanes with which
the proofs compute. -/
namespace Refine.MoulinMajorityFull.Keccak.Spec
export Fips204.Keccak (Lane State lane cell cells parity theta offset rho pi chi rc constant iota round keccakF readByte xorByte
  xorBlock leftEncode encodeString bytepad)
end Refine.MoulinMajorityFull.Keccak.Spec
