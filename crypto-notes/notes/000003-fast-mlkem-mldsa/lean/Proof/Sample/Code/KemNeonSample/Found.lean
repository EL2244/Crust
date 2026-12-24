import Proof.Sample.Command
import Proof.Sample.Shapes
import Proof.Code.kem_neon
namespace PQ.Sample
open PQ.Code
sampler_find kem_sample_neon kem_neon "fastpq_kem_sample_neon" (kemSample true) [("more", 84)]
end PQ.Sample
