import Proof.Bytes.Sound
import Gen.Code.kem_avx2
import Gen.Image.kem_avx2
namespace PQ.Bytes.kem_avx2
open Isa.Link PQ.Code PQ.Image.kem_avx2
set_option maxRecDepth 100000
noncomputable opaque worst : Worst (Passes kem_avx2 (object kem_avx2) observer 512 6)
end PQ.Bytes.kem_avx2
