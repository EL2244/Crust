import Potluck.BlackBox.Compose
import Potluck.Threshold.Main
import Potluck.Static.Main
/-! The theorems of `Potluck/Spec/BlackBoxThreshold.lean`. -/
namespace Faest
open BlackBox

theorem thresholdFromOrdinary : ThresholdFromOrdinary := by
  intro s T b n t f rec hf hn G A q hA hT hW H strong det N _ η hN hη
  have r := thresholdResources s T b n t f rec hf hn A q hA
  exact composed s T b hT hW (fun H => thresholdToPre s T b n t f rec hf hn A q hA H strong) r.1 r.2 H det N hN hη

theorem staticFromOrdinary : StaticFromOrdinary := static_of Static.unforgeable Static.resources

end Faest
