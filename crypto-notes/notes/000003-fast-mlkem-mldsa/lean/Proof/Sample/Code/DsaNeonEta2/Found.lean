import Proof.Sample.Command
import Proof.Sample.Shapes
import Proof.Code.dsa_sample_neon
namespace PQ.Sample
open PQ.Code
sampler_find dsa_eta2_neon dsa_sample_neon "fastpq_dsa_eta2_neon" (dsaEta2 true) [("turn", 32)]
end PQ.Sample
