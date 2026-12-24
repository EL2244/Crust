import MoulinMajority.ReadsOn.Proof
import MoulinMajority.Main
namespace MoulinMajority.ReadsOn.Main
theorem step : Step := ReadsOn.step
theorem lead : Lead := lead_of MoulinMajority.unforgeable
theorem quantum : Quantum := quantum_of MoulinMajority.unforgeable_quantum
theorem marks : Marks := fun _ _ => and_iff_right rfl
end MoulinMajority.ReadsOn.Main
