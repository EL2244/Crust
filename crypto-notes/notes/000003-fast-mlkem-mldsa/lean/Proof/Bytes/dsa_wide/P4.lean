import Proof.Bytes.dsa_wide.Worst
namespace PQ.Bytes.dsa_wide
open Isa.Link PQ.Code PQ.Image.dsa_wide
set_option maxRecDepth 100000
theorem piece4 : passes dsa_wide (object dsa_wide) 512 7 worst.1 linked 4 = true := by decide +kernel
end PQ.Bytes.dsa_wide
