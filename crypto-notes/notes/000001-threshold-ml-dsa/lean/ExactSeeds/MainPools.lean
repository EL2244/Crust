import ExactSeeds.Main
import ExactSeeds.Proof.RoundsPools
/-! # The claims on batches in rounds at the specified pool of nonce lines -/
namespace ExactSeeds

theorem rounds_output_at_pools : Batch.OutputAtPools := Proof.outputAtPools
theorem rounds_signs_at_pools : Batch.SignsAtPools := Proof.signsAtPools_of completes_loop completes_can_sign
theorem rounds_carried_at_pools : Batch.CarriedAtPools := Proof.carriedAtPools_of rounds_carried
end ExactSeeds
