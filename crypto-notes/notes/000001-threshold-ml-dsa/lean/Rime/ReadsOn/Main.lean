import Rime.ReadsOn.Proof
import Rime.Main
namespace Rime.ReadsOn.Main
theorem step : Step := ReadsOn.step
theorem lead : Lead := lead_of Rime.unforgeable
theorem marks : Marks := fun _ _ _ _ _ _ => and_iff_right rfl
end Rime.ReadsOn.Main
