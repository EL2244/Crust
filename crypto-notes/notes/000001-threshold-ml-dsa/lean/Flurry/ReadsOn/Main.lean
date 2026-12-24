import Flurry.ReadsOn.Proof
import Flurry.Main
namespace Flurry.ReadsOn.Main
theorem step : Step := ReadsOn.step
theorem lead : Lead := lead_of Flurry.Main.unforgeable
theorem quantum : Quantum := quantum_of Flurry.Main.unforgeable
theorem marks : Marks := fun _ _ _ => and_iff_right rfl
end Flurry.ReadsOn.Main
