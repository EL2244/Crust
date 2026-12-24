import Glaze.Joined.Proof.Honest.Caught
import Glaze.Joined.Proof.Honest.Forged
import Glaze.Joined.Proof.Honest.Raised
/-! # The joined form: honest runs and controls -/
namespace Glaze.Game.Joined

theorem correct : Correct := Run.correct
theorem runs : Runs := Run.runs
theorem correct₂ : Correct₂ := Run.correct₂
theorem runs₂ : Runs₂ := Run.runs₂
theorem thresholdAlone : ThresholdAlone := Run.thresholdAlone
theorem laxForged : LaxForged := Run.laxForged
theorem twiceShows : TwiceShows := Run.twiceShows
theorem residueShows : ResidueShows := Run.residueShows
theorem ringExact : RingExact := Run.ringExact
theorem fewerPass : FewerPass := Run.fewerPass
theorem ringCatches : RingCatches := Run.ringCatches
theorem falseTotal : FalseTotal := Run.falseTotal
theorem falseCaught : FalseCaught := Run.falseCaught

end Glaze.Game.Joined
