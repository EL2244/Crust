import Standards.Fips180
import Sylvanite.Spec.Tokens.Wire
/-! SHA-256, from FIPS 180-4 of note 000014. -/
namespace Sylvanite.Tok
open Standards Standards.Fips180

/-- The standard takes fewer than `2 ^ 61` bytes. For longer messages the length in the padding is reduced modulo
`2 ^ 64` bits, as in the code. -/
def sha256 (m : Bytes) : Bytes :=
  if h : m.length < 2 ^ 61 then (SHA256.bytes m h).toList else
    let p := m ++ [0x80] ++ .replicate ((119 - m.length % 64) % 64) 0 ++ be 8 (8 * m.length % 2 ^ 64)
    (SHA256.hashComputation SHA256.H0 (parse512 (bitsOfBytesMsb p))).toList.flatMap fun x => be 4 x.toNat

end Sylvanite.Tok
