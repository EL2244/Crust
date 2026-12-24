import Gen.Code.KeccakApple
import Proof.Top.Plain
namespace PQ.Code
set_option maxRecDepth 100000
theorem keccak_apple.plain : ∀ i ∈ keccak_apple.code, Plain i := plain_check keccak_apple
end PQ.Code
