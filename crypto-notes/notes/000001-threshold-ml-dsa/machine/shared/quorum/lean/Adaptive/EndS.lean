import Adaptive.USure
import Adaptive.HFound
import Adaptive.LkTop
import Adaptive.End
import Model.AS.Main
/-! The end theorems on stored shares, shares and encrypted shares of the response under adaptive corruption. -/
namespace Threshold.Moulin.Adaptive
open E2E E2E.AG E2E.AS
variable {code room Rep} (hR : Refines code room Rep) (hB : Blind Rep)
include hR hB
theorem sure_of : SureA code (reduceS code room) := sureA_of (hopsU K) (hopNoGood K) hR hB
theorem hidden_of : HiddenA code (reduceH code room (simS K) simG) := hiddenA_of (hopsU K) (hopFound K) (hopNoGood K) hopGuess hR hB
theorem locked_of : LockedA code (reduceL code room) := lockedA_of hR hB (hopsU K).count (storeA (hopsU K)) (hopEncResp K)
omit hR hB
noncomputable def reductionS := reduceS JCode.entry fits
noncomputable def reductionH := reduceH JCode.entry fits (simS K) simG
noncomputable def reductionL := reduceL JCode.entry fits
/-- **Reports and stored shares are sound.** -/
theorem sure : SureA JCode.entry reductionS := blind.elim fun _ h => sure_of h.1 h.2
/-- **No whole share is found.** -/
theorem hidden : HiddenA JCode.entry reductionH := blind.elim fun _ h => hidden_of h.1 h.2
/-- **Encrypted shares of the response hold points on polynomials of degree f.** -/
theorem locked : LockedA JCode.entry reductionL := blind.elim fun _ h => locked_of h.1 h.2
end Threshold.Moulin.Adaptive
