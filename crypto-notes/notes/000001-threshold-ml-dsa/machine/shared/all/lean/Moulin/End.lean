import Moulin.JTop
import Moulin.UTop
import Moulin.Fits
/-! The end theorems. -/
namespace Threshold.Moulin
/-- The reductions for the program. They read from it the erased runs and the sizes of stores. -/
noncomputable def reduction := reduce JCode.entry fits
noncomputable def reductionS := reduceS JCode.entry fits
/-- **Unforgeability, on the program text.** -/
theorem secure : Secure JCode.entry reduction := refines.elim fun _ h => secure_of h.1
/-- **Reports and stored shares are sound.** -/
theorem sure : Sure JCode.entry reductionS := refines.elim fun _ h => sure_of h.1
end Threshold.Moulin
