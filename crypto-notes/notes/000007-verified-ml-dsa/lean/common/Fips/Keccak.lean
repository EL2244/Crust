import Lang.Base
import Keccak.Bytes
import Standards.Fips202.Fast
/-! SHAKE128 and SHAKE256 of note 000014 as an oracle. -/
open Standards.Fips202 in
/-- Bytes 64 j to 64 j + 63 of the output. -/
def MlDsa.keccakOracle : MlDsa.XQ → MlDsa.Chunk := fun (d, M, j) i =>
  Keccak.octet ((match d with | .shake128 => SHAKE128 | .shake256 => SHAKE256) (Keccak.bits M)) (64 * j + i)
