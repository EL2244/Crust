import RobustTables.Proof.Joined.Game.Join
import RobustTables.Proof.Joined.Game.Ends
import RobustTables.Proof.Joined.Game.Real
import RobustTables.Proof.Joined.Game.Feigned
import RobustTables.Proof.Joined.Game.Tables
import RobustTables.Proof.Joined.Game.Guesses
import RobustTables.Proof.Joined.Game.Clashes
import RobustTables.Proof.Joined.Game.Truth
import RobustTables.Proof.Joined.Game.KeepsCore
import RobustTables.Proof.Joined.Game.KeepsMove
import RobustTables.Proof.Joined.Game.KeepsTurn
import RobustTables.Proof.Joined.Game.OnMove
import RobustTables.Proof.Joined.Game.OnSmall
import RobustTables.Proof.Joined.Game.OnProve
import RobustTables.Proof.Joined.Game.OnAnswer
import RobustTables.Proof.Joined.Game.OnSign
import RobustTables.Proof.Joined.Game.OnPoint
import RobustTables.Proof.Sworn
import RobustTables.Proof.Both.Rows
import RobustTables.Proof.Joined.Game.Signs
import RobustTables.Proof.Lattices

/-! # Joined accounts beside the run: the claims, from the view of joined accounts -/
namespace RobustTables.Knitting

theorem logs_of_view (view : JoinedAccounts) : Logs := logs_of (real_of view) feigned early tables clashes guesses keepsCore
  (onMove_of (keepsMove_of keepsCore) (keepsTurn_of keepsCore)) onSmall (onProve_of (truth_of runRows)) onAnswer onSign onPoint
theorem sim_of_view (view : JoinedAccounts) : JoinedSim := joinedSim_of (logs_of_view view) counts
theorem step_of_view (view : JoinedAccounts) : JoinedStep := joinedStep_of (sim_of_view view) shownEach
theorem numbers_of_view (view : JoinedAccounts) : JoinedNumbers :=
  joinedNumbers_of (logs_of_view view) counts shownStep (inNumbers_of aheadStep afterStep noiseStep lowerStep bareStep)
theorem lattices_of_view (view : JoinedAccounts) : JoinedLattices :=
  joinedLattices_of (joinedReduces_of (logs_of_view view)) shownStep (toLattices_of (reduces_of aheadStep afterStep noiseStep lowerStep bareStep))

end RobustTables.Knitting
