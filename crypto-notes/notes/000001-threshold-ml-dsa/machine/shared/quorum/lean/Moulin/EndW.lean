import Moulin.End
import Moulin.EndQ
import Moulin.Work
/-! The end theorems on forgeries, against the work. -/
namespace Threshold.Moulin
theorem priced : Priced JCode.entry reduction := priced_of secure
theorem pricedQ : PricedQ JCode.entry reductionQ := pricedQ_of secureQ
end Threshold.Moulin
