import Proof.Sample.Command
import Proof.Sample.Shapes
import Proof.Code.dsa_avx512
namespace PQ.Sample
open PQ.Code
sampler dsa_eta2_avx512 dsa_avx512 "fastpq_dsa_eta2_avx512" (dsaEta2 false) []
end PQ.Sample
