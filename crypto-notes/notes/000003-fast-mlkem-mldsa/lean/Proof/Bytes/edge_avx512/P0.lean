import Proof.Bytes.edge_avx512.Worst
namespace PQ.Bytes.edge_avx512
open Isa.Link PQ.Code PQ.Image.edge_avx512
set_option maxRecDepth 100000
theorem piece0 : passes edge_avx512 (object edge_avx512) 512 1 worst.1 linked 0 = true := by decide +kernel
end PQ.Bytes.edge_avx512
