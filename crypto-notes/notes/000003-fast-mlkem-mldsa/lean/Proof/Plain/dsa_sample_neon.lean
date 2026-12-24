import Gen.Code.dsa_sample_neon
import Proof.Top.Plain
namespace PQ.Code
set_option maxRecDepth 100000
theorem dsa_sample_neon.plain : ∀ i ∈ dsa_sample_neon.code, Plain i := plain_check dsa_sample_neon
end PQ.Code
