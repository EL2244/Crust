import Proof.Bytes.Sound
import Gen.Code.dsa_wide
import Gen.Image.dsa_wide
namespace PQ.Bytes.dsa_wide
open Isa.Link PQ.Code PQ.Image.dsa_wide
set_option maxRecDepth 100000
noncomputable opaque worst : Worst (Passes dsa_wide (object dsa_wide) observer 512 7)
end PQ.Bytes.dsa_wide
