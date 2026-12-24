import Proof.Bytes.dsa_avx2.Worst
namespace PQ.Bytes.dsa_avx2
open Isa.Link PQ.Code PQ.Image.dsa_avx2
set_option maxRecDepth 100000
theorem piece7 : passes dsa_avx2 (object dsa_avx2) 512 8 worst.1 linked 7 = true := by decide +kernel
end PQ.Bytes.dsa_avx2
