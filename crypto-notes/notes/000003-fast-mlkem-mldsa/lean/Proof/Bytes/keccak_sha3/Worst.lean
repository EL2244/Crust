import Proof.Bytes.Sound
import Gen.Code.KeccakSha3
import Gen.Image.keccak_sha3
namespace PQ.Bytes.keccak_sha3
open Isa.Link PQ.Code PQ.Image.keccak_sha3
set_option maxRecDepth 100000
noncomputable opaque worst : Worst (Passes keccak_sha3 (object keccak_sha3) observer 512 3)
end PQ.Bytes.keccak_sha3
