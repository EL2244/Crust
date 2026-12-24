import RobustTables.Proof.Joined.ViewVeils
import RobustTables.Proof.Joined.ViewOne
import RobustTables.Proof.Joined.FormsAffine
import RobustTools.Proof.Veils
import RobustTools.Proof.Verdict
/-! The view of joined accounts, from its parts. -/
namespace RobustTables
open Groups

theorem joinedAccounts : JoinedAccounts :=
  accounts_of (hopVeils_of RobustTools.Proof.veils deltaAffine RobustTools.Proof.affineLies joinedTrue) (hopMasks_of oneMessage)
end RobustTables
