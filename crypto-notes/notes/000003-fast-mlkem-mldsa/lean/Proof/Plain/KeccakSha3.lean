import Gen.Code.KeccakSha3
import Proof.Top.Plain
namespace PQ.Code
set_option maxRecDepth 100000
theorem keccak_sha3.plain : ∀ i ∈ keccak_sha3.code, Plain i := plain_check keccak_sha3
end PQ.Code
