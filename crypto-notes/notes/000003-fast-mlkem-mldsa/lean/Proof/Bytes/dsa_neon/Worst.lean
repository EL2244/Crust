import Proof.Bytes.Sound
import Gen.Code.dsa_neon
import Gen.Image.dsa_neon
namespace PQ.Bytes.dsa_neon
open Isa.Link PQ.Code PQ.Image.dsa_neon
set_option maxRecDepth 100000
noncomputable opaque worst : Worst (Passes dsa_neon (object dsa_neon) observer 512 16)
end PQ.Bytes.dsa_neon
