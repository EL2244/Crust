import Adaptive.Top
import Adaptive.JBlind
import Adaptive.Cca
import Model.AK.CcaD
/-! The end theorems under adaptive corruption. -/
namespace Threshold.Moulin.Adaptive
noncomputable def reduction := reduce JCode.entry fits
theorem blind : ∃ Rep, Refines JCode.entry fits Rep ∧ Blind Rep := refines.elim fun _ h => refines_blind h.1
/-- **Unforgeability under adaptive corruption, on the program text.** -/
theorem secure : SecureA JCode.entry reduction := blind.elim fun _ h => secure_of h.1 h.2
noncomputable def reductionK := E2E.AK.ccaA (K := mlkem)
/-- **The game with openings rests on IND-CCA.** -/
theorem opened : Opened reductionK := E2E.AK.hopCcaA mlkem
end Threshold.Moulin.Adaptive
