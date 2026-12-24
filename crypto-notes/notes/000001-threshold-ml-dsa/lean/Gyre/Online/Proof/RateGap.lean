import Gyre.Online.Proof.RateLoop
import LowerBounds.Exact.Main
/-! # The gap between the two rates, with no hypothesis left -/
namespace Gyre.Online
theorem gapHolds : Gap := gap LowerBounds.Exact.one_attempt LowerBounds.Exact.stockAttempt
end Gyre.Online
