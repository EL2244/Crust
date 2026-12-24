import Adaptive.AlTop
import Adaptive.PtJoin
import Adaptive.End
import Model.AS.Main
/-! The end theorems on shares and parts in phases under adaptive corruption. -/
namespace Threshold.Moulin.Adaptive
open E2E E2E.AG E2E.AS
variable {code room Rep} (hR : Refines code room Rep) (hB : Blind Rep)
include hR hB
theorem aligned_of : AlignedA code (reduceA code room) := alignedA_of hR hB (hopsU K).count (storeA (hopsU K)) (hopFit K)
theorem parted_of : PartedA code (reduceP code room) := partedA_of hR hB (hopsU K).count (storeA (hopsU K)) (hopPart K)
omit hR hB
noncomputable def reductionA := reduceA JCode.entry fits
noncomputable def reductionP := reduceP JCode.entry fits
/-- **Replies hold shares on polynomials of degree f.** -/
theorem aligned : AlignedA JCode.entry reductionA := blind.elim fun _ h => aligned_of h.1 h.2
/-- **So do the first values of parts.** -/
theorem parted : PartedA JCode.entry reductionP := blind.elim fun _ h => parted_of h.1 h.2
end Threshold.Moulin.Adaptive
