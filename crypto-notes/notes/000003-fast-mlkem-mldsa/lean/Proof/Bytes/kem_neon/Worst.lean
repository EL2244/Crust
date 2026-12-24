import Proof.Bytes.Sound
import Gen.Code.kem_neon
import Gen.Image.kem_neon
namespace PQ.Bytes.kem_neon
open Isa.Link PQ.Code PQ.Image.kem_neon
set_option maxRecDepth 100000
noncomputable opaque worst : Worst (Passes kem_neon (object kem_neon) observer 512 14)
end PQ.Bytes.kem_neon
