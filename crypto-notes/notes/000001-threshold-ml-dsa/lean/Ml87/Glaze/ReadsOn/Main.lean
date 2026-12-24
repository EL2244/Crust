import Ml87.Glaze.ReadsOn.Proof
import Ml87.Glaze.Game.Closed.Main
-- A copy of `Glaze.ReadsOn.Main` at the constants of ML-DSA-87.
namespace Ml87.Glaze.ReadsOn
open _root_.Glaze.Game.ReadsOn
theorem step : Step := _root_.Glaze.Game.ReadsOn.step
theorem lead : Lead := lead_of _root_.Glaze.Game.Closed.Main.overCoins
theorem same : Same := by exact fun _ _ _ _ _ => rfl
end Ml87.Glaze.ReadsOn
