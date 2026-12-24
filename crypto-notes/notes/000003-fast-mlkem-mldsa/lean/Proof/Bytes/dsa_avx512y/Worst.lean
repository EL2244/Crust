import Proof.Bytes.Sound
import Gen.Code.dsa_avx512y
import Gen.Image.dsa_avx512y
namespace PQ.Bytes.dsa_avx512y
open Isa.Link PQ.Code PQ.Image.dsa_avx512y
set_option maxRecDepth 100000
noncomputable opaque worst : Worst (Passes dsa_avx512y (object dsa_avx512y) observer 512 9)
end PQ.Bytes.dsa_avx512y
