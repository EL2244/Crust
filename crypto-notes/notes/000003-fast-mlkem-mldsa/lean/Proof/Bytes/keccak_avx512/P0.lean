import Proof.Bytes.keccak_avx512.Worst
namespace PQ.Bytes.keccak_avx512
open Isa.Link PQ.Code PQ.Image.keccak_avx512
set_option maxRecDepth 100000
theorem piece0 : passes keccak_avx512 (object keccak_avx512) 512 4 worst.1 linked 0 = true := by decide +kernel
end PQ.Bytes.keccak_avx512
