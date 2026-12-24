import RobustTools.Proof.AccountsHopMasks
import RobustTools.Proof.AccountsHopVeils
import RobustTools.Proof.AccountsOne
import RobustTools.Proof.FormsAffine
import RobustTools.Proof.FormsNamed
import RobustTools.Proof.Veils
import RobustTools.Proof.Verdict
/-! Soundness and the view of accounts, from their parts. -/
namespace RobustTools.Proof

theorem accountsSound : AccountsSound := accountsSound_of accountRounds
theorem accounts : Accounts :=
  accounts_of (hopVeils_of veils (fun _ _ _ _ => Form.delta_affine) affineLies trueAccount) (hopMasks_of oneMessage)
end RobustTools.Proof
