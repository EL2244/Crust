import ExactSeeds.Filter.Proof.AloneRelease
import ExactSeeds.Filter.Witness.Alone
/-! # The hole in the nonce alone -/
namespace ExactSeeds.Filter.Alone

theorem unforgeable : Unforgeable := Proof.unforgeable
theorem over_hashes : OverHashes := Proof.overHashes
theorem calls : Calls := Proof.calls
theorem release : Release := Proof.release
theorem plays : Plays := Proof.plays
theorem sizes : Sizes := Proof.sizes
end ExactSeeds.Filter.Alone
