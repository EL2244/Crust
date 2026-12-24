import Potluck.Compose
import Potluck.Threshold.Main
/-! The theorem of `Potluck/Spec/Statement.lean`. -/
namespace Faest
open Compose

theorem thresholdUnforgeable : ThresholdUnforgeable := by
  intro s T b n t f rec hf hn G A q hA strong Q η hT hN hq he hη
  have r := thresholdResources s T b n t f rec hf hn A q hA
  exact compose G (fun H => thresholdToPre s T b n t f rec hf hn A q hA H strong) r.2 hq he hη
    (preUnforgeableClosed s T b strong hT _ _ _ _ r.1 η hη _ hN (qReduction_le hq)).1

end Faest
