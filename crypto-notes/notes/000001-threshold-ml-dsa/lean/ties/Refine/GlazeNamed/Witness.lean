import Refine.GlazeNamed.Witness.Carried
import Refine.GlazeNamed.Witness.Controls
import Refine.GlazeNamed.Witness.Own
import Refine.GlazeNamed.Witness.OwnVerifier
/-! # Witnesses and controls -/
namespace Refine.Glaze.Named

theorem cratedMet : Play.CratedMet := Play.cratedMet
theorem ownVerifierMet : Play.OwnVerifierMet := Play.ownVerifierMet
theorem closedMet : Play.ClosedMet := Play.closedMet
theorem canWin : Play.CanWin := Play.canWin
theorem ownMet : Play.OwnMet := Play.ownMet

end Refine.Glaze.Named
