import Proof.Bytes.keccak_zen.Worst
namespace PQ.Bytes.keccak_zen
open Isa.Link PQ.Code PQ.Image.keccak_zen
set_option maxRecDepth 100000
theorem piece2 : passes keccak_zen (object keccak_zen) 512 3 worst.1 linked 2 = true := by decide +kernel
end PQ.Bytes.keccak_zen
