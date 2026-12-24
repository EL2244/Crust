import LowerBounds.Reject.Masked.Proof.Gap
import LowerBounds.Reject.Masked.Proof.Tilt
import LowerBounds.Reject.Masked.Proof.PartMean
import LowerBounds.Reject.Masked.Proof.PartSmooth
import LowerBounds.Reject.Masked.Proof.PartNorm
import LowerBounds.Reject.Masked.Proof.Spread
import LowerBounds.Reject.Masked.Proof.Inverse
import LowerBounds.Reject.Masked.Proof.Late
import LowerBounds.Reject.Masked.Proof.Early
import LowerBounds.Reject.Masked.Proof.Weigh
import LowerBounds.Reject.Masked.Proof.Shape
import LowerBounds.Reject.Masked.Proof.Shifts
import LowerBounds.Reject.Masked.Proof.Sound
import LowerBounds.Reject.Masked.Proof.ErrorEarly
import LowerBounds.Reject.Masked.Proof.ErrorLate
import LowerBounds.Reject.Masked.Proof.Final
/-! # The steps, joined -/
namespace LowerBounds.Reject.Masked

theorem sharp_holds : Sharp :=
  sharp_of (lateStep_of tiltBound_holds partSum_holds partMean_holds partSmooth_holds (partNorm_of partSum_holds))
    (earlyStep_of sweepGap_holds) (weighStep_of spread_holds) passSame_holds (frameSound_of inverse_holds)
    frameEarly_holds frameShape_holds frameLate_holds

theorem firstLevel_holds : FirstLevel :=
  firstLevel_of (earlyStep_of sweepGap_holds) (weighStep_of spread_holds) passSame_holds (frameSound_of inverse_holds)
    frameEarly_holds

end LowerBounds.Reject.Masked
