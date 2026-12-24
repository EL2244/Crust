import Ml87.Glaze.Centred.ReadsOn.Proof.Top
import Ml87.Glaze.Centred.Main
-- A copy of `Glaze.Centred.ReadsOn.Main` at the constants of ML-DSA-87.
namespace Ml87.Glaze.Centred.ReadsOn
open _root_.Glaze.Game.Dealt.ReadsOn
theorem step : Step := _root_.Glaze.Game.Dealt.ReadsOn.step
theorem lead : Lead := lead_of Ml87.Glaze.Centred.Dealt.inNumbers
theorem marks : Marks := fun _ _ _ _ _ _ => and_iff_right rfl
theorem same : Same := by exact fun _ _ _ _ _ _ _ _ _ _ _ => rfl
end Ml87.Glaze.Centred.ReadsOn
