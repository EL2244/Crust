import Proof.Bytes.dsa_avx512.Worst
namespace PQ.Bytes.dsa_avx512
open Isa.Link PQ.Code PQ.Image.dsa_avx512
set_option maxRecDepth 100000
theorem piece1 : passes dsa_avx512 (object dsa_avx512) 512 8 worst.1 linked 1 = true := by decide +kernel
end PQ.Bytes.dsa_avx512
