import Proof.Bytes.dsa_sample_neon.Worst
namespace PQ.Bytes.dsa_sample_neon
open Isa.Link PQ.Code PQ.Image.dsa_sample_neon
set_option maxRecDepth 100000
theorem piece0 : passes dsa_sample_neon (object dsa_sample_neon) 512 2 worst.1 linked 0 = true := by decide +kernel
end PQ.Bytes.dsa_sample_neon
