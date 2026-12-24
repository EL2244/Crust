import RobustTools.Proof.Grids.ViewVeils
import RobustTools.Proof.Grids.ViewOne
import RobustTools.Proof.Grids.Affine
import RobustTools.Proof.Veils
import RobustTools.Proof.Verdict
/-! The view of accounts on grids, from its parts. -/
namespace RobustTools
open Grids

theorem Grids.gridAccounts : GridAccounts :=
  accounts_of (hopVeils_of RobustTools.Proof.veils deltaAffine RobustTools.Proof.affineLies gridTrue) (hopMasks_of oneMessage)
end RobustTools
