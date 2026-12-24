import Lang.Base
import Fips.Set
import Keccak.Bytes
import Standards.Sp800185
/-! SHAKE128, SHAKE256 (FIPS 202) and cSHAKE256 (SP 800-185) of note 000014 as an oracle. -/
namespace Threshold
open Standards Fips202 Sp800185 _root_.Keccak

/-- The block that cSHAKE256 puts before its input, for an empty name N and the string S. -/
def Keccak.cshakePrefix : Bytes := octets (bytepad (encode_string [] (by decide +kernel) ++
  encode_string (bits Keccak.custom) (by decide +kernel)) 136 (by decide +kernel))

/-- The three functions as an oracle. -/
def keccakOracle : XQ → Chunk
  | (.shake128, M, j), i => octet (SHAKE128 (bits M)) (64 * j + i)
  | (.shake256, M, j), i => octet (SHAKE256 (bits M)) (64 * j + i)
  | (.cshake, M, j), i => octet (cSHAKE256 (bits M) · [] (bits Keccak.custom) (by decide +kernel)) (64 * j + i)
end Threshold
