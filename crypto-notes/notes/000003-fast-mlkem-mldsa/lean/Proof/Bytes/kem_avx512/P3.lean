import Proof.Bytes.kem_avx512.Worst
namespace PQ.Bytes.kem_avx512
open Isa.Link PQ.Code PQ.Image.kem_avx512
set_option maxRecDepth 100000
theorem piece3 : passes kem_avx512 (object kem_avx512) 512 6 worst.1 linked 3 = true := by decide +kernel
end PQ.Bytes.kem_avx512
