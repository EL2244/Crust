import ExactSeeds.Proof.OneAssemble
import ExactSeeds.Proof.OneDriverDraws
import ExactSeeds.Proof.OneDriverForms
import ExactSeeds.Proof.OneFinerWide
import ExactSeeds.Proof.OneAfresh
import ExactSeeds.Proof.OneKeyless
import ExactSeeds.Proof.OneStock
import ExactSeeds.Proof.OneTotal
import ExactSeeds.Proof.ValuesExact
import ExactSeeds.Proof.MiddleLeaks
import ExactSeeds.Proof.MiddlePass
/-! # The bound for one message -/
namespace ExactSeeds.Proof

theorem One.lowBox : One.LowBox := One.lowBox_of lowTest middleLow
theorem One.lowOver : One.LowOver := One.lowOver_of middleLow
theorem One.nonceLeak : One.NonceLeak := One.nonceLeak_of middleLeaks
theorem One.total : One.Total := One.total_of lowTest nonceTest hintRule One.lowOver middleNonce
theorem One.forStrategies : One.ForStrategies :=
  One.forStrategies_of (One.restWide_of lowTest) (One.goodWide_of lowTest)
    (One.afresh_of One.lowBox One.lowOver One.nonceLeak middleLeaks) (One.keyless_of One.lowBox One.nonceLeak middleLeaks)
    (One.stockPass_of lowTest countRule exact split) (One.tuned_of One.total)

theorem oneMessage : Online.OneMessage := One.oneMessage_of One.draws One.forms One.forStrategies
end ExactSeeds.Proof
