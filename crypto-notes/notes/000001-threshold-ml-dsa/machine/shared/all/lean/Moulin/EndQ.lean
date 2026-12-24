import Moulin.QTop
import Moulin.Fits
/-! The end theorem for calls in superposition. -/
namespace Threshold.Moulin
noncomputable def reductionQ := reduceQ JCode.entry fits
/-- **Unforgeability, on the program text, with the three functions in superposition.** -/
theorem secureQ : SecureQ JCode.entry reductionQ := refines.elim fun _ h => secureQ_of h.1
end Threshold.Moulin
