import Proof.Bytes.Sound
import Gen.Code.EdgeX86
import Gen.Image.edge_avx512
namespace PQ.Bytes.edge_avx512
open Isa.Link PQ.Code PQ.Image.edge_avx512
set_option maxRecDepth 100000
noncomputable opaque worst : Worst (Passes edge_avx512 (object edge_avx512) observer 512 1)
end PQ.Bytes.edge_avx512
