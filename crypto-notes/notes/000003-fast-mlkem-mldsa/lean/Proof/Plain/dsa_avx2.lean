import Gen.Code.dsa_avx2
import Proof.Top.Plain
namespace PQ.Code
set_option maxRecDepth 100000
theorem dsa_avx2.plain : ∀ i ∈ dsa_avx2.code, Plain i := plain_check dsa_avx2
end PQ.Code
