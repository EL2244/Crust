import Proof.Bytes.edge_x86.Worst
namespace PQ.Bytes.edge_x86
open Isa.Link PQ.Code PQ.Image.edge_x86
set_option maxRecDepth 100000
theorem piece0 : passes edge_x86 (object edge_x86) 512 1 worst.1 linked 0 = true := by decide +kernel
end PQ.Bytes.edge_x86
