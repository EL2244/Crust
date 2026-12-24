import Gen.Code.kem_avx512
import Proof.Top.Plain
namespace PQ.Code
set_option maxRecDepth 100000
theorem kem_avx512.plain : ∀ i ∈ kem_avx512.code, Plain i := plain_check kem_avx512
end PQ.Code
