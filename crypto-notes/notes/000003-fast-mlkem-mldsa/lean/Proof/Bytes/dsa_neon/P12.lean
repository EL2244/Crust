import Proof.Bytes.dsa_neon.Worst
namespace PQ.Bytes.dsa_neon
open Isa.Link PQ.Code PQ.Image.dsa_neon
set_option maxRecDepth 100000
theorem piece12 : passes dsa_neon (object dsa_neon) 512 16 worst.1 linked 12 = true := by decide +kernel
end PQ.Bytes.dsa_neon
