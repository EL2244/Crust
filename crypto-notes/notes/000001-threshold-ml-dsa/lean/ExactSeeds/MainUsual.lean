import ExactSeeds.Proof.Usual
/-! # The claims for usual keys under a random table, and the sizes at the count of the margins -/
namespace ExactSeeds

theorem usual_rate : Further.UsualRate := Proof.usualRate
theorem usual_close : Further.UsualClose := Proof.usualClose
theorem at_batches : Further.AtBatches := Proof.atBatches
end ExactSeeds
