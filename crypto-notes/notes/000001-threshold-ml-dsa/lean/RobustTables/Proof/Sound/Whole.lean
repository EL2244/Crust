import RobustTables.Proof.Sound.Session
import RobustTables.Proof.Sound.Copy
import RobustTables.Proof.Sound.Twice
import RobustTables.Proof.Sound.Timely
import RobustTables.Proof.Sound.KeepsNet
import RobustTables.Proof.Sound.Unlucky
import RobustTables.Proof.Sound.Facts
import RobustTables.Proof.Sound.Terms
import RobustTables.Proof.Sound.Examine
import RobustTables.Proof.Sound.PrepareAll
import RobustTables.Proof.Sound.Requests
import RobustTables.Proof.Sound.Dispute
import RobustTables.Proof.Sound.Rescue
import RobustTables.Proof.Sound.Release
import RobustTables.Proof.Sound.Rounds
import RobustTables.Proof.Sound.Serve
import RobustTables.Proof.Sound.ServesOn
import RobustTables.Proof.Sound.CleanForms

/-! # Progress: each end with no lucky event is sound -/
namespace RobustTables.Sound

theorem timely : Timely := timely_of keeps keepsNet
theorem unlucky : Unlucky := unlucky_of keeps
theorem prepares : Prepares := prepares_of keeps keepsNet (examines_of fitsTrue)
theorem disputes : Disputes := disputes_of keeps keepsNet rowsZero
theorem rescues : Rescues := rescues_of keeps keepsNet fitsTrue decodes
theorem releases : Releases := releases_of keeps keepsNet decodes termSums paddedStep closes disputes rescues
theorem serves : Serves :=
  serves_of keeps keepsNet termSums paddedStep lists closes disputes (rounds_of keeps keepsNet termSums paddedStep steps disputes releases)
theorem steady : Steady := steady_of keeps keepsNet unlucky prepares serves

end RobustTables.Sound
