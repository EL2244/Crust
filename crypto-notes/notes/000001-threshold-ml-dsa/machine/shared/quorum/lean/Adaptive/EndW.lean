import Adaptive.End
import Adaptive.Work
/-! The end theorem on forgeries under adaptive corruption, against the work. -/
namespace Threshold.Moulin.Adaptive
theorem priced : PricedA JCode.entry reduction := pricedA_of secure
end Threshold.Moulin.Adaptive
