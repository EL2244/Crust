import Gen.Code.kem_avx512y
import Proof.Top.Plain
namespace PQ.Code
set_option maxRecDepth 100000
theorem kem_avx512y.plain : ∀ i ∈ kem_avx512y.code, Plain i := plain_check kem_avx512y
end PQ.Code
