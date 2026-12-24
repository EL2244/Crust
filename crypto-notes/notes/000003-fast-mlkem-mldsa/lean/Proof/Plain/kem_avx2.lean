import Gen.Code.kem_avx2
import Proof.Top.Plain
namespace PQ.Code
set_option maxRecDepth 100000
theorem kem_avx2.plain : ∀ i ∈ kem_avx2.code, Plain i := plain_check kem_avx2
end PQ.Code
