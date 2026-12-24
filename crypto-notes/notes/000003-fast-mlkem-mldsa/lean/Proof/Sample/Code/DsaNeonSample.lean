import Proof.Sample.Command
import Proof.Sample.Shapes
import Proof.Code.dsa_sample_neon
namespace PQ.Sample
open PQ.Code
sampler dsa_sample_neon dsa_sample_neon "fastpq_dsa_sample_neon" (dsaSample true) [("next", 24)]
end PQ.Sample
