import Gen.Code.kem_neon
import Proof.Top.Plain
namespace PQ.Code
set_option maxRecDepth 100000
theorem kem_neon.plain : ∀ i ∈ kem_neon.code, Plain i := plain_check kem_neon
end PQ.Code
