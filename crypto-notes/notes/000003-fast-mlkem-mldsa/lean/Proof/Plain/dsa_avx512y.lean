import Gen.Code.dsa_avx512y
import Proof.Top.Plain
namespace PQ.Code
set_option maxRecDepth 100000
theorem dsa_avx512y.plain : ∀ i ∈ dsa_avx512y.code, Plain i := plain_check dsa_avx512y
end PQ.Code
