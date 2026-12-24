import ExactSeeds.Filter.Proof.Release
import ExactSeeds.Filter.Proof.Rows
import ExactSeeds.Filter.Witness.Met
/-! # A filter ahead of the message for the exact signer on seeds -/
namespace ExactSeeds.Filter

theorem outside : Outside := Proof.outside
theorem counts : Counts := Proof.counts
theorem nonce_bit : NonceBit := Proof.nonceBit
theorem drop_bit : DropBit := Proof.dropBit
theorem no_trim : NoTrim := Proof.noTrim
theorem one_coefficient : OneCoefficient := Proof.oneCoefficient
theorem rises : Rises := Proof.rises
theorem rates : Rates := Proof.rates
theorem random_typical : RandomTypical := Proof.randomTypical
theorem key_rows : KeyRows := Proof.keyRows
theorem tail_rows : TailRows := Proof.tailRows
theorem rate_rows : RateRows := Proof.rateRows
theorem one_message : OneMessage := Proof.oneMessage
theorem unforgeable : Unforgeable := Proof.unforgeable
theorem over_hashes : OverHashes := Proof.overHashes
theorem asks : Asks := Proof.asks
theorem hashes : Hashes := Proof.hashes
theorem mean_kept : MeanKept := Proof.meanKept
theorem tie : Tie := Proof.tie
theorem distribution : Distribution := Proof.distribution
theorem sizes : Sizes := Proof.sizes
end ExactSeeds.Filter
