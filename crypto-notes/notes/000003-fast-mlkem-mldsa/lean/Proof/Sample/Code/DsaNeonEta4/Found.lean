import Proof.Sample.Command
import Proof.Sample.Shapes
import Proof.Code.dsa_sample_neon
namespace PQ.Sample
open PQ.Code
sampler_find dsa_eta4_neon dsa_sample_neon "fastpq_dsa_eta4_neon" (dsaEta4 true) [("turn", 32)]
end PQ.Sample
