import Moulin.TQTop
import Moulin.Fits
/-! The end theorem for the game with a clock and superposition queries. -/
namespace Threshold.Moulin
noncomputable def reductionTQ := reduceTQ JCode.entry fits
/-- **Unforgeability with a clock against superposition queries, on the program text.** -/
theorem secureTQ : SecureTQ JCode.entry reductionTQ := refines.elim fun _ h => secureTQ_of h.1
end Threshold.Moulin
