import Pingo.ReadsOn.Proof
import Pingo.Calls.Main
namespace Pingo.ReadsOn.Main
theorem step : Step := ReadsOn.step
theorem lead : Lead := lead_of Calls.ranged
theorem marks : Marks := fun _ _ _ _ => and_iff_right rfl
theorem same : Same := by exact fun _ κ C A => (congrArg (fun ν => (Common.Env.random ν).Pr (run κ C A)) (funext fun z => by cases z <;> rfl) : Refused.strictWhole κ C A = _).symm
end Pingo.ReadsOn.Main
