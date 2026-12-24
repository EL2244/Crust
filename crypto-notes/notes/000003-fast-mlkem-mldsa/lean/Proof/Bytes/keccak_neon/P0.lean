import Proof.Bytes.keccak_neon.Worst
namespace PQ.Bytes.keccak_neon
open Isa.Link PQ.Code PQ.Image.keccak_neon
set_option maxRecDepth 100000
theorem piece0 : passes keccak_neon (object keccak_neon) 512 4 worst.1 linked 0 = true := by decide +kernel
end PQ.Bytes.keccak_neon
