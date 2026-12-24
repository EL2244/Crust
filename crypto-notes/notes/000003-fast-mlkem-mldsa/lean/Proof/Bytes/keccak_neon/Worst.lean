import Proof.Bytes.Sound
import Gen.Code.KeccakNeon
import Gen.Image.keccak_neon
namespace PQ.Bytes.keccak_neon
open Isa.Link PQ.Code PQ.Image.keccak_neon
set_option maxRecDepth 100000
noncomputable opaque worst : Worst (Passes keccak_neon (object keccak_neon) observer 512 4)
end PQ.Bytes.keccak_neon
