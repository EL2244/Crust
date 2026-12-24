import Glaze.Centred.ReadsOn.Proof.Top
import Glaze.Centred.Main
namespace Glaze.Game.Dealt.ReadsOn.Main
theorem step : Step := ReadsOn.step
theorem lead : Lead := lead_of Glaze.Centred.Dealt.inNumbers
theorem marks : Marks := fun _ _ _ _ _ _ => and_iff_right rfl
theorem same : Same := by exact fun _ _ _ _ _ _ _ _ _ _ _ => rfl
end Glaze.Game.Dealt.ReadsOn.Main
