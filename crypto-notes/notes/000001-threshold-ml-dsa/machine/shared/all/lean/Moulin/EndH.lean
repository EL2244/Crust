import Moulin.HTop
import Moulin.Fits
/-! The end theorem on shares. -/
namespace Threshold.Moulin
noncomputable def reductionH := reduceH JCode.entry fits
/-- **No whole share of s_1 in a reported sharing is found.** -/
theorem hidden : Hidden JCode.entry reductionH := refines.elim fun _ h => hidden_of h.1
end Threshold.Moulin
