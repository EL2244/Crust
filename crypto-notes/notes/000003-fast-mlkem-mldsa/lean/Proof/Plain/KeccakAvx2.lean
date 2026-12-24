import Gen.Code.KeccakAvx2
import Proof.Top.Plain
namespace PQ.Code
set_option maxRecDepth 100000
theorem keccak_avx2.plain : ∀ i ∈ keccak_avx2.code, Plain i := plain_check keccak_avx2
end PQ.Code
