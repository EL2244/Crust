import MoulinHelped.ReadsOn.Proof
import MoulinHelped.Main
namespace MoulinHelped.ReadsOn.Main
theorem step : Step := ReadsOn.step
theorem lead : Lead := lead_of MoulinHelped.unforgeable
theorem quantum : Quantum := quantum_of MoulinHelped.unforgeable_quantum
theorem marks : Marks := fun _ _ => and_iff_right rfl
end MoulinHelped.ReadsOn.Main
