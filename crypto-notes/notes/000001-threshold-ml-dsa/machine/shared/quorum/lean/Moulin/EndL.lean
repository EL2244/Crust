import Moulin.LkTop
import Moulin.Fits
/-! The end theorem on encrypted shares of the response. -/
namespace Threshold.Moulin
noncomputable def reductionL := reduceL JCode.entry fits
/-- **Unless a session has no good party, the encrypted shares of the response that last calls of free hand out hold points on polynomials of degree f.** -/
theorem locked : Locked JCode.entry reductionL := refines.elim fun _ h => locked_of h.1
end Threshold.Moulin
