import Proof.Bytes.keccak_apple.Worst
namespace PQ.Bytes.keccak_apple
open Isa.Link PQ.Code PQ.Image.keccak_apple
set_option maxRecDepth 100000
theorem piece1 : passes keccak_apple (object keccak_apple) 512 3 worst.1 linked 1 = true := by decide +kernel
end PQ.Bytes.keccak_apple
