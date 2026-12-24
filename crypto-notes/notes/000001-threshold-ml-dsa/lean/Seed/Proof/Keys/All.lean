import Seed.Proof.Keys.Pack
import Seed.Proof.Keys.Rho
import Seed.Proof.Keys.One
/-! # The claims on Varve keys' maps -/
namespace Seed.Keys
theorem claim : Claim := ⟨law, keyLikely, rhoClose, packHolds, oneKey⟩
end Seed.Keys
