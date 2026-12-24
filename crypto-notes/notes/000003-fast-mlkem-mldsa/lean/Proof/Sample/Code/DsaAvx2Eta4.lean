import Proof.Sample.Command
import Proof.Sample.Shapes
import Proof.Code.dsa_avx2
namespace PQ.Sample
open PQ.Code
sampler dsa_eta4_avx2 dsa_avx2 "fastpq_dsa_eta4_avx2" (dsaEta4 false) [("next", 8)]
end PQ.Sample
