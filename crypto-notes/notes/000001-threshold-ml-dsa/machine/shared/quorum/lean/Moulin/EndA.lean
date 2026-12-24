import Moulin.ATop
import Moulin.Fits
/-! The end theorem on shares in phases. -/
namespace Threshold.Moulin
noncomputable def reductionA := reduceA JCode.entry fits
/-- **Unless a session has no good party, in replies to last calls the values of second messages and the first value of third messages lie on
polynomials of degree f.** -/
theorem aligned : Aligned JCode.entry reductionA := refines.elim fun _ h => aligned_of h.1
end Threshold.Moulin
