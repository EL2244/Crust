import AdaptiveBinary.End
import AdaptiveBinary.JoinPriced
/-! The end theorem on forgeries under adaptive corruption against the work, on machine code. -/
namespace Threshold.Moulin.Adaptive
open Processor
theorem pricedOn : PricedOnA (moulin JCode.entry) JCode.entry reductionOn := pricedOnA_of secureOn
end Threshold.Moulin.Adaptive
