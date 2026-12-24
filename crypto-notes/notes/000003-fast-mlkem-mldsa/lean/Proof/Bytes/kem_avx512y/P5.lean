import Proof.Bytes.kem_avx512y.Worst
namespace PQ.Bytes.kem_avx512y
open Isa.Link PQ.Code PQ.Image.kem_avx512y
set_option maxRecDepth 100000
theorem piece5 : passes kem_avx512y (object kem_avx512y) 512 7 worst.1 linked 5 = true := by decide +kernel
end PQ.Bytes.kem_avx512y
