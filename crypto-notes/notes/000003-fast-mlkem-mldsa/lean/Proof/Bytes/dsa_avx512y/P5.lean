import Proof.Bytes.dsa_avx512y.Worst
namespace PQ.Bytes.dsa_avx512y
open Isa.Link PQ.Code PQ.Image.dsa_avx512y
set_option maxRecDepth 100000
theorem piece5 : passes dsa_avx512y (object dsa_avx512y) 512 9 worst.1 linked 5 = true := by decide +kernel
end PQ.Bytes.dsa_avx512y
