import Proof.Bytes.Sound
import Gen.Code.dsa_windows
import Gen.Image.dsa_windows
namespace PQ.Bytes.dsa_windows
open Isa.Link PQ.Code PQ.Image.dsa_windows
set_option maxRecDepth 100000
noncomputable opaque worst : Worst (Passes dsa_windows (object dsa_windows) observer 512 4)
end PQ.Bytes.dsa_windows
