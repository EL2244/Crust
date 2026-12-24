import Adaptive.ManyTTop
import Adaptive.End
import Model.AC.Main
import Model.AC.Top
/-! The end theorem of the strong form with a clock. -/
namespace Threshold.Moulin.Adaptive
noncomputable def reductionMT := reduceMT JCode.entry fits
/-- **The three claims, for all clocks.** -/
theorem strongT : StrongTA JCode.entry reductionMT :=
  blind.elim fun _ h => strongT_of h.1 h.2 (E2E.AC.storeT (E2E.AG.hopsU _) (E2E.AC.hopCalm _))
end Threshold.Moulin.Adaptive
