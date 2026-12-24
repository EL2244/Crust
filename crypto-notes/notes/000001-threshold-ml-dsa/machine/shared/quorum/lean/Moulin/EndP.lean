import Moulin.PtTop
import Moulin.Fits
/-! The end theorem on parts. -/
namespace Threshold.Moulin
noncomputable def reductionP := reduceP JCode.entry fits
/-- **Unless a session has no good party, the first values of parts 1 and 2 in replies to last calls, under keys that open them, lie on polynomials
of degree f.** -/
theorem parted : Parted JCode.entry reductionP := refines.elim fun _ h => parted_of h.1
end Threshold.Moulin
