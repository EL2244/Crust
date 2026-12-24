import Gen.Code.KeccakAvx512y
import Proof.Top.Plain
namespace PQ.Code
set_option maxRecDepth 100000
theorem keccak_avx512y.plain : ∀ i ∈ keccak_avx512y.code, Plain i := plain_check keccak_avx512y
end PQ.Code
