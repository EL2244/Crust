import Glaze.ReadsOn.Summed.Proof
import Glaze.Game.Quantum.Closed.Main
import Glaze.Game.Quantum.Proof.Joined.Frugal
import Glaze.Game.Quantum.At228.Quantum.Proof.Joined.Frugal
namespace Glaze.Game.Quantum.Tossing.ReadsOn.Main
theorem step : Step := step_of Joining.frugal
theorem summed : Summed := summed_of step closedSummed
theorem marks : Marks := fun _ _ _ _ _ _ => and_iff_right rfl
theorem step228 : At228.Quantum.Tossing.ReadsOn.Step := At228.Quantum.Tossing.ReadsOn.step_of At228.Quantum.Joining.frugal
theorem summed228 : At228.Quantum.Tossing.ReadsOn.Summed := At228.Quantum.Tossing.ReadsOn.summed_of step228 closedSummed_at228
theorem marks228 : At228.Quantum.Tossing.ReadsOn.Marks := fun _ _ _ _ _ _ => and_iff_right rfl
end Glaze.Game.Quantum.Tossing.ReadsOn.Main
