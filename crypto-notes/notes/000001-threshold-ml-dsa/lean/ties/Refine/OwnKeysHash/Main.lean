import Refine.OwnKeysHash.Proof.Values
import Refine.OwnKeysHash.Proof.Separates
/-! # The hash functions of the crate own-key-timelock: top theorems -/
namespace Refine.OwnKeysHash
theorem digests_refine : Digests := digests
theorem values_refine : Values := values
theorem hashes_separate : Separates := separates
end Refine.OwnKeysHash
