import Proof.Bytes.Sound
import Gen.Code.KeccakAvx2
import Gen.Image.keccak_avx2
namespace PQ.Bytes.keccak_avx2
open Isa.Link PQ.Code PQ.Image.keccak_avx2
set_option maxRecDepth 100000
noncomputable opaque worst : Worst (Passes keccak_avx2 (object keccak_avx2) observer 512 4)
end PQ.Bytes.keccak_avx2
