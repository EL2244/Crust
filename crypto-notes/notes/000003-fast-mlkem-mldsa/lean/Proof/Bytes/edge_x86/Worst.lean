import Proof.Bytes.Sound
import Gen.Code.EdgeX86
import Gen.Image.edge_x86
namespace PQ.Bytes.edge_x86
open Isa.Link PQ.Code PQ.Image.edge_x86
set_option maxRecDepth 100000
noncomputable opaque worst : Worst (Passes edge_x86 (object edge_x86) observer 512 1)
end PQ.Bytes.edge_x86
