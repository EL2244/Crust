import Proof.Sample.Command
import Proof.Sample.Shapes
import Proof.Code.kem_avx512
namespace PQ.Sample
open PQ.Code
sampler kem_sample_avx512 kem_avx512 "fastpq_kem_sample_avx512" (kemSample false) [("two", 336)]
end PQ.Sample
