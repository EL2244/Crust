import Gen.Code.dsa_wide
import Proof.Top.Plain
namespace PQ.Code
set_option maxRecDepth 100000
theorem dsa_wide.plain : ∀ i ∈ dsa_wide.code, Plain i := plain_check dsa_wide
end PQ.Code
