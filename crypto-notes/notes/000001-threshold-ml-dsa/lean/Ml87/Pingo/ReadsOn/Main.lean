import Ml87.Pingo.ReadsOn.Proof
import Ml87.Pingo.Main
namespace Ml87.Pingo.ReadsOn.Main
theorem step : Step := ReadsOn.step
theorem carries : Carries := ReadsOn.carries
theorem lead : Lead := lead_of Ml87.Pingo.onRamp
theorem same : Same := by exact fun _ _ _ _ => rfl
theorem back : Back := ReadsOn.back
end Ml87.Pingo.ReadsOn.Main
