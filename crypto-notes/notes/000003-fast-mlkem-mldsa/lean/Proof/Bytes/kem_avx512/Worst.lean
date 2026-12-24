import Proof.Bytes.Sound
import Gen.Code.kem_avx512
import Gen.Image.kem_avx512
namespace PQ.Bytes.kem_avx512
open Isa.Link PQ.Code PQ.Image.kem_avx512
set_option maxRecDepth 100000
noncomputable opaque worst : Worst (Passes kem_avx512 (object kem_avx512) observer 512 6)
end PQ.Bytes.kem_avx512
