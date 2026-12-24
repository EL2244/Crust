import Proof.Sample.Command
import Proof.Sample.Shapes
import Proof.Code.kem_avx2
namespace PQ.Sample
open PQ.Code
sampler_find kem_sample_avx2 kem_avx2 "fastpq_kem_sample_avx2" (kemSample false) [("block", 168)]
end PQ.Sample
