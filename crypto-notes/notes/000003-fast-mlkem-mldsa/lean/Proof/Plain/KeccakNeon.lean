import Gen.Code.KeccakNeon
import Proof.Top.Plain
namespace PQ.Code
set_option maxRecDepth 100000
theorem keccak_neon.plain : ∀ i ∈ keccak_neon.code, Plain i := plain_check keccak_neon
end PQ.Code
