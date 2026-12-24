import Proof.Bytes.Sound
import Gen.Code.dsa_sample_neon
import Gen.Image.dsa_sample_neon
namespace PQ.Bytes.dsa_sample_neon
open Isa.Link PQ.Code PQ.Image.dsa_sample_neon
set_option maxRecDepth 100000
noncomputable opaque worst : Worst (Passes dsa_sample_neon (object dsa_sample_neon) observer 512 2)
end PQ.Bytes.dsa_sample_neon
