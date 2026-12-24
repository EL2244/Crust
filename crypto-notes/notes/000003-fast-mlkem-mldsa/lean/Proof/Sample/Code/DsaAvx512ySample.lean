import Proof.Sample.Command
import Proof.Sample.Shapes
import Proof.Code.dsa_avx512y
namespace PQ.Sample
open PQ.Code
sampler dsa_sample_avx512y dsa_avx512y "fastpq_dsa_sample_avx512y" (dsaSample false) [("group", 24), ("eight", 24)]
end PQ.Sample
