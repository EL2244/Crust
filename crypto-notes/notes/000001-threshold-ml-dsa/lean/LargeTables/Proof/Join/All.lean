import LargeTables.Proof.Join.Rules
import LargeTables.Proof.Join.Normal
import LargeTables.Proof.Join.Calls
import LargeTables.Proof.Join.Whole
import LargeTables.Proof.Join.Mid
import LargeTables.Proof.Join.Keeps.Good
import LargeTables.Proof.Join.Blank
import LargeTables.Proof.Join.Bad.Top
import LargeTables.Proof.Join.Sim.Whole
import LargeTables.Proof.Join.Runs.ToRuns
import LargeTables.Proof.Join.Runs.Joined
import LargeTables.Proof.Join.Runs.Deployed
import LargeTables.Proof.Engine.Whole

/-! # The steps of the join, joined -/
namespace LargeTables.Run

theorem messagesToRuns : ToRuns := toRuns_of programsGood Engine.realizes
theorem keyGood : KeyGood := keyGood_of normal stepMid keysShort stepBad soundGood
theorem overRuns : OverRuns := overRuns_of normal stepMid keysShort stepBad stepSim stepBlank wireCalls
theorem joined_from (wire : Wire.Translates) (calls : Wire.TranslatorCalls) : Joined := joined_of messagesToRuns overRuns wire calls
theorem deployed_from (wire : Wire.Translates) (calls : Wire.TranslatorCalls) : Deployed := deployed_of (joined_from wire calls)

end LargeTables.Run
