import Moulin.NTop
import Moulin.Fits
/-! The end theorem on disputes. -/
namespace Threshold.Moulin
noncomputable def reductionN := reduceN JCode.entry fits
/-- **Unless a session has no good party, no show on a claim of an honest party is answered, and both ends of an honest pair hold one key.** -/
theorem heard : Heard JCode.entry reductionN := refines.elim fun _ h => heard_of h.1
end Threshold.Moulin
