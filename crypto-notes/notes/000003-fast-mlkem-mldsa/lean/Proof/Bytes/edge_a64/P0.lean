import Proof.Bytes.edge_a64.Worst
namespace PQ.Bytes.edge_a64
open Isa.Link PQ.Code PQ.Image.edge_a64
set_option maxRecDepth 100000
theorem piece0 : passes edge_a64 (object edge_a64) 512 1 worst.1 linked 0 = true := by decide +kernel
end PQ.Bytes.edge_a64
