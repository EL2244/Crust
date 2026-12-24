import RobustTables.Proof.Rate.JoinClaims
import RobustTables.Proof.Rate.Worth
import RobustTables.Proof.Rate.Beneath
import RobustTables.Proof.Rate.LateRun
import RobustTables.Proof.Rate.RulesCount
import RobustTables.Proof.Rate.Rules
import RobustTables.Proof.Rate.Pick
import RobustTables.Proof.Rate.Mean
import RobustTables.Proof.Rate.Walk
import RobustTables.Proof.Rate.Tidy
import RobustTables.Proof.Rate.Blank
import RobustTables.Proof.Rate.Down
import RobustTables.Proof.Rate.Touch

/-! # The steps that are joined -/
namespace RobustTables.Rate

theorem master : Master := master_of down rules counted drawLate (meanBound_of touch)
theorem rateOk : RateOk := rateOk_of freshPick

end RobustTables.Rate
