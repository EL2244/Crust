import Glaze.ReadsOn.Proof
import Glaze.Game.Closed.Main
namespace Glaze.Game.ReadsOn.Main
theorem step : Step := ReadsOn.step
theorem lead : Lead := lead_of Closed.Main.overCoins
theorem same : Same := by exact fun _ _ _ _ _ => rfl
end Glaze.Game.ReadsOn.Main
