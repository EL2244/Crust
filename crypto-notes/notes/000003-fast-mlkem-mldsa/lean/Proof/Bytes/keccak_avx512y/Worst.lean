import Proof.Bytes.Sound
import Gen.Code.KeccakAvx512y
import Gen.Image.keccak_avx512y
namespace PQ.Bytes.keccak_avx512y
open Isa.Link PQ.Code PQ.Image.keccak_avx512y
set_option maxRecDepth 100000
noncomputable opaque worst : Worst (Passes keccak_avx512y (object keccak_avx512y) observer 512 2)
end PQ.Bytes.keccak_avx512y
