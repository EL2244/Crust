import Gen.Code.KeccakZen
import Proof.Top.Plain
namespace PQ.Code
set_option maxRecDepth 100000
theorem keccak_zen.plain : ∀ i ∈ keccak_zen.code, Plain i := plain_check keccak_zen
end PQ.Code
