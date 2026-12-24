import Proof.Sample.Command
import Proof.Sample.Shapes
import Proof.Code.dsa_avx512
namespace PQ.Sample
open PQ.Code
sampler dsa_sample_avx512 dsa_avx512 "fastpq_dsa_sample_avx512" (dsaSample false) [("group", 24), ("eight", 24)]
end PQ.Sample
