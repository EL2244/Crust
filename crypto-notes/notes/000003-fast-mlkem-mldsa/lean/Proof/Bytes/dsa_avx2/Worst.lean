import Proof.Bytes.Sound
import Gen.Code.dsa_avx2
import Gen.Image.dsa_avx2
namespace PQ.Bytes.dsa_avx2
open Isa.Link PQ.Code PQ.Image.dsa_avx2
set_option maxRecDepth 100000
noncomputable opaque worst : Worst (Passes dsa_avx2 (object dsa_avx2) observer 512 8)
end PQ.Bytes.dsa_avx2
