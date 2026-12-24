import Gen.Code.dsa_avx512
import Proof.Top.Plain
namespace PQ.Code
set_option maxRecDepth 100000
theorem dsa_avx512.plain : ∀ i ∈ dsa_avx512.code, Plain i := plain_check dsa_avx512
end PQ.Code
