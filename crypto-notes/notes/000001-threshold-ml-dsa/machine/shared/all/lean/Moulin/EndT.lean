import Moulin.TTop
import Moulin.Fits
/-! The end theorem for the game with a clock. -/
namespace Threshold.Moulin
noncomputable def reductionT := reduceT JCode.entry fits
/-- **Unforgeability with a clock, on the program text.** -/
theorem secureT : SecureT JCode.entry reductionT := refines.elim fun _ h => secureT_of h.1
end Threshold.Moulin
