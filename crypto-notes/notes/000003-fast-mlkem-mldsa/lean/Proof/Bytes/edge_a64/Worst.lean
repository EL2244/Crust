import Proof.Bytes.Sound
import Gen.Code.EdgeA64
import Gen.Image.edge_a64
namespace PQ.Bytes.edge_a64
open Isa.Link PQ.Code PQ.Image.edge_a64
set_option maxRecDepth 100000
noncomputable opaque worst : Worst (Passes edge_a64 (object edge_a64) observer 512 1)
end PQ.Bytes.edge_a64
