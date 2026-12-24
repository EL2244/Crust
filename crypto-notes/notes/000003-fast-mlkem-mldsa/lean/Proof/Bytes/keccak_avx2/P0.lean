import Proof.Bytes.keccak_avx2.Worst
namespace PQ.Bytes.keccak_avx2
open Isa.Link PQ.Code PQ.Image.keccak_avx2
set_option maxRecDepth 100000
theorem piece0 : passes keccak_avx2 (object keccak_avx2) 512 4 worst.1 linked 0 = true := by decide +kernel
end PQ.Bytes.keccak_avx2
