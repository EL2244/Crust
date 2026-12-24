import Graupel.Keygen.Checks.Proof.Digits
import Graupel.Keygen.Checks.Proof.Shares
import Graupel.Keygen.Checks.Proof.Counts
import Graupel.Keygen.Checks.Proof.Joined
/-! # The checks after the MPC: top theorems -/
namespace Graupel.Keygen.Checks

theorem digits : Digits := digits_holds
theorem groupClaim : GroupClaim := fun _ _ _ _ _ _ d τ hd => row d hd τ
theorem lineClaim : LineClaim := fun _ _ _ _ v τ hv => line v hv τ
theorem shareClaim : ShareClaim := share_holds
theorem counts : Counts := counts_holds
theorem sound : Sound := sound_holds
end Graupel.Keygen.Checks
