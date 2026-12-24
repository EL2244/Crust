import Adaptive.GuessTop
import Moulin.Fits
/-! The end theorems for a sum over families. -/
namespace Threshold.Moulin.Guess
noncomputable def reduction := reduce JCode.entry fits
noncomputable def reductionT := reduceT JCode.entry fits
noncomputable def reductionQ := reduceQ JCode.entry fits
noncomputable def reductionTQ := reduceTQ JCode.entry fits
theorem secure : Secure JCode.entry reduction := refines.elim fun _ h => secure_of h.1
theorem secureT : SecureT JCode.entry reductionT := refines.elim fun _ h => secureT_of h.1
theorem secureQ : SecureQ JCode.entry reductionQ := refines.elim fun _ h => secureQ_of h.1
theorem secureTQ : SecureTQ JCode.entry reductionTQ := refines.elim fun _ h => secureTQ_of h.1
end Threshold.Moulin.Guess
