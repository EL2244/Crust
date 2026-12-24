import Proof.Bytes.Sound
import Gen.Code.kem_avx512y
import Gen.Image.kem_avx512y
namespace PQ.Bytes.kem_avx512y
open Isa.Link PQ.Code PQ.Image.kem_avx512y
set_option maxRecDepth 100000
noncomputable opaque worst : Worst (Passes kem_avx512y (object kem_avx512y) observer 512 7)
end PQ.Bytes.kem_avx512y
