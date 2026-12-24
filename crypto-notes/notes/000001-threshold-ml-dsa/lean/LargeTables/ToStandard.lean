import LargeTables.Proof.ToStandard
import Fips204.FromKeyOnly
import LargeTables.Main
/-! # From the game to the standard's algorithms: the theorems -/
namespace LargeTables.Main
theorem endAtStandard : EndAtStandard := LargeTables.endAtStandard Fips204.Main.fromKeyOnly
theorem joinedToStandard : Run.JoinedToStandard := Run.joinedToStandard endAtStandard joined forgerWork
theorem deployedToStandard : Run.DeployedToStandard := Run.deployedToStandard Fips204.Main.keyOnlySize endAtStandard deployed forgerWork
theorem allToTarget : Run.AllToTarget := Run.allToTarget Fips204.Main.keyOnlySize endAtStandard deployedAll forgerWork
end LargeTables.Main
