import HelpedWhiteout.ReadsOn.Proof
import HelpedWhiteout.Main
namespace HelpedWhiteout.ReadsOn.Main
theorem step : Step := ReadsOn.step
theorem lead : Lead := lead_of HelpedWhiteout.Main.unforgeable
theorem quantum : Quantum := quantum_of HelpedWhiteout.Main.unforgeableQuantum
theorem marks : Marks := fun _ _ _ => and_iff_right rfl
end HelpedWhiteout.ReadsOn.Main
