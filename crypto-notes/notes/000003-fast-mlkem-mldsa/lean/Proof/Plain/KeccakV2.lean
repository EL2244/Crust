import Gen.Code.KeccakV2
import Proof.Top.Plain
namespace PQ.Code
set_option maxRecDepth 100000
theorem keccak_v2.plain : ∀ i ∈ keccak_v2.code, Plain i := plain_check keccak_v2
end PQ.Code
