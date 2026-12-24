import Proof.Bytes.keccak_v2.Worst
namespace PQ.Bytes.keccak_v2
open Isa.Link PQ.Code PQ.Image.keccak_v2
set_option maxRecDepth 100000
theorem piece0 : passes keccak_v2 (object keccak_v2) 512 3 worst.1 linked 0 = true := by decide +kernel
end PQ.Bytes.keccak_v2
