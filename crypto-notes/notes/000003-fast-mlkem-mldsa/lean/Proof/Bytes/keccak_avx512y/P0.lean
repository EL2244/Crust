import Proof.Bytes.keccak_avx512y.Worst
namespace PQ.Bytes.keccak_avx512y
open Isa.Link PQ.Code PQ.Image.keccak_avx512y
set_option maxRecDepth 100000
theorem piece0 : passes keccak_avx512y (object keccak_avx512y) 512 2 worst.1 linked 0 = true := by decide +kernel
end PQ.Bytes.keccak_avx512y
