import Adaptive.NTop
import Adaptive.End
import Model.AC.Names
/-! The end theorem on disputes under adaptive corruption. -/
namespace Threshold.Moulin.Adaptive
noncomputable def reductionN := reduceN JCode.entry fits
/-- **Disputes under adaptive corruption, on the program text.** -/
theorem heard : HeardA JCode.entry reductionN := blind.elim fun _ h => heard_of h.1 h.2 (E2E.AG.hopsU K) (E2E.AC.hopHeardA K)
end Threshold.Moulin.Adaptive
