import Gen.Code.dsa_neon
import Proof.Top.Plain
namespace PQ.Code
set_option maxRecDepth 100000
theorem dsa_neon.plain : ∀ i ∈ dsa_neon.code, Plain i := plain_check dsa_neon
end PQ.Code
