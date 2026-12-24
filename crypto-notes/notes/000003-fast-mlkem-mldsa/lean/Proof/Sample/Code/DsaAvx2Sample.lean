import Proof.Sample.Command
import Proof.Sample.Shapes
import Proof.Code.dsa_avx2
namespace PQ.Sample
open PQ.Code
sampler dsa_sample_avx2 dsa_avx2 "fastpq_dsa_sample_avx2" (dsaSample false) [("group", 24), ("eight", 24)]
end PQ.Sample
