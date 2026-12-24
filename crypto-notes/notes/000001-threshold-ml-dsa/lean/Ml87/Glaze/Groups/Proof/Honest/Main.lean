import Ml87.Glaze.Groups.Proof.Honest.Forged
import Ml87.Glaze.Groups.Proof.Honest.Raised
import Ml87.Glaze.Groups.Proof.Honest.Caught
-- A copy of `Ml87.Glaze.Joined.Proof.Honest.Main` for keys on small groups.
/-! # The joined form: honest runs and controls -/
namespace Glaze.Game.Joined

theorem correct : Correct := Run.correct
theorem runs : Runs := Run.runs
theorem correct₂ : Correct₂ := Run.correct₂
theorem runs₂ : Runs₂ := Run.runs₂
theorem recovers : Recovers := Run.recovers
theorem thresholdAlone : ThresholdAlone := Run.thresholdAlone
theorem laxForged : LaxForged := Run.laxForged
theorem twiceShows : TwiceShows := Run.twiceShows
theorem ringExact : RingExact := Run.ringExact
theorem fewerPass : FewerPass := Run.fewerPass
theorem ringCatches : RingCatches := Run.ringCatches
theorem falseTotal : FalseTotal := Run.falseTotal
theorem falseCaught : FalseCaught := Run.falseCaught

end Glaze.Game.Joined
