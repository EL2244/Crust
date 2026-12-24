import RangeKeys.ReadsOn.Proof
import RangeKeys.Main
namespace RangeKeys.ReadsOn.Main
theorem step : Step := ReadsOn.step
theorem lead : Lead := lead_of RangeKeys.Main.plainAtRows
theorem quantum : Quantum := quantum_of RangeKeys.Main.plainAtRowsQuantum
theorem marks : Marks := fun _ _ _ _ _ => and_iff_right rfl
end RangeKeys.ReadsOn.Main
