import Proof.Bytes.Sound
import Gen.Code.KeccakAvx512
import Gen.Image.keccak_avx512
namespace PQ.Bytes.keccak_avx512
open Isa.Link PQ.Code PQ.Image.keccak_avx512
set_option maxRecDepth 100000
noncomputable opaque worst : Worst (Passes keccak_avx512 (object keccak_avx512) observer 512 4)
end PQ.Bytes.keccak_avx512
