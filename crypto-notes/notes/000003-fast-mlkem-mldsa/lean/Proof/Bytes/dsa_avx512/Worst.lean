import Proof.Bytes.Sound
import Gen.Code.dsa_avx512
import Gen.Image.dsa_avx512
namespace PQ.Bytes.dsa_avx512
open Isa.Link PQ.Code PQ.Image.dsa_avx512
set_option maxRecDepth 100000
noncomputable opaque worst : Worst (Passes dsa_avx512 (object dsa_avx512) observer 512 8)
end PQ.Bytes.dsa_avx512
