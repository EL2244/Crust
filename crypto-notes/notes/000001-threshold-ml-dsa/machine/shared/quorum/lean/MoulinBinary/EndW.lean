import MoulinBinary.End
import MoulinBinary.JoinPriced
/-! The end theorems on forgeries against the work, on machine code. -/
namespace Threshold.Moulin.On
open Lang Processor
theorem priced : PricedOn (moulin JCode.entry) JCode.entry (reduce (shows JCode.entry) JCode.entry fits) := pricedOn_of secure
theorem pricedQ : PricedOnQ (moulin JCode.entry) JCode.entry (reduceQ (shows JCode.entry) JCode.entry fits) := pricedOnQ_of secureQ
end Threshold.Moulin.On
