import Proof.Bytes.keccak_sha3.Worst
namespace PQ.Bytes.keccak_sha3
open Isa.Link PQ.Code PQ.Image.keccak_sha3
set_option maxRecDepth 100000
theorem piece1 : passes keccak_sha3 (object keccak_sha3) 512 3 worst.1 linked 1 = true := by decide +kernel
end PQ.Bytes.keccak_sha3
