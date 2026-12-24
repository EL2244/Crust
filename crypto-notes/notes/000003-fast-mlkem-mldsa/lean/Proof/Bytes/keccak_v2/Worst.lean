import Proof.Bytes.Sound
import Gen.Code.KeccakV2
import Gen.Image.keccak_v2
namespace PQ.Bytes.keccak_v2
open Isa.Link PQ.Code PQ.Image.keccak_v2
set_option maxRecDepth 100000
noncomputable opaque worst : Worst (Passes keccak_v2 (object keccak_v2) observer 512 3)
end PQ.Bytes.keccak_v2
