import Gen.Code.KeccakAvx512
import Proof.Top.Plain
namespace PQ.Code
set_option maxRecDepth 100000
theorem keccak_avx512.plain : ∀ i ∈ keccak_avx512.code, Plain i := plain_check keccak_avx512
end PQ.Code
