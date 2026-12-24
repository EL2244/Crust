import Adaptive.ManyTop
import Adaptive.End
/-! The end theorems of the strong form. -/
namespace Threshold.Moulin.Adaptive
noncomputable def reductionM := reduceM JCode.entry fits
noncomputable def reductionB := reduceB JCode.entry fits
noncomputable def reductionC := reduceC JCode.entry fits
/-- **k signatures need k requests.** -/
theorem strong : StrongA JCode.entry reductionM := blind.elim fun _ h => strong_of h.1 h.2
/-- **One signature needs one request.** -/
theorem bound : BoundA JCode.entry reductionB := blind.elim fun _ h => bound_of h.1 h.2
/-- **One signature for each c̃.** -/
theorem single : SingleA JCode.entry reductionC := blind.elim fun _ h => single_of h.1 h.2
end Threshold.Moulin.Adaptive
