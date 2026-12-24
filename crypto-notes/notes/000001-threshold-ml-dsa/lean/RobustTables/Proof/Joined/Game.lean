import RobustTables.Proof.Joined.Game.Whole
import RobustTables.Proof.Joined.View

/-! # Joined accounts beside the run: the claims on the game -/
namespace RobustTables

theorem joinedSim : JoinedSim := Knitting.sim_of_view joinedAccounts
theorem joinedStep : JoinedStep := Knitting.step_of_view joinedAccounts
theorem joinedReduces : JoinedReduces := Knitting.joinedReduces_of (Knitting.logs_of_view joinedAccounts)
theorem joinedSigns : JoinedSigns := Knitting.signatures
theorem joinedNumbers : JoinedNumbers := Knitting.numbers_of_view joinedAccounts
theorem joinedLattices : JoinedLattices := Knitting.lattices_of_view joinedAccounts

end RobustTables
