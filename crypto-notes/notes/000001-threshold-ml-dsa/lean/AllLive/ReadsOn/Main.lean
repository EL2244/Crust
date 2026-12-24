import AllLive.ReadsOn.Proof
import AllLive.Main
namespace AllLive.ReadsOn.Main
theorem step : Step := ReadsOn.step
theorem lead : Lead := lead_of AllLive.unforgeable
theorem quantum : Quantum := quantum_of AllLive.quantumBound
theorem marks : Marks := fun _ _ _ _ => and_iff_right rfl
end AllLive.ReadsOn.Main
