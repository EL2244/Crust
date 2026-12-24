import Graupel.KeyChain.Statement
import Graupel.KeyChain.Proof.Hybrid
/-! # The top theorem on chains of keys -/
namespace Graupel.KeyChain

theorem claim : Claim := fun _ _ _ _ _ P E k D => chain P E D k

end Graupel.KeyChain
