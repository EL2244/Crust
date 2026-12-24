import Proof.Sample.Command
import Proof.Sample.Shapes
import Proof.Code.kem_avx512y
namespace PQ.Sample
open PQ.Code
sampler_find kem_sample_avx512y kem_avx512y "fastpq_kem_sample_avx512y" (kemSample false) [("block", 168)]
end PQ.Sample
