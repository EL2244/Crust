import Proof.Bytes.kem_neon.Worst
namespace PQ.Bytes.kem_neon
open Isa.Link PQ.Code PQ.Image.kem_neon
set_option maxRecDepth 100000
theorem piece10 : passes kem_neon (object kem_neon) 512 14 worst.1 linked 10 = true := by decide +kernel
end PQ.Bytes.kem_neon
