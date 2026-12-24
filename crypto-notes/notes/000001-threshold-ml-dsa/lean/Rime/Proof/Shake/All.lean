import Rime.Proof.Shake.Forge
import Rime.Proof.Shake.ForgeMet
import Rime.Proof.Shake.ForgeTop
import Rime.Proof.Shake.Full
import Rime.Proof.Shake.FullGuard
import Rime.Proof.Shake.FullPass
import Rime.Proof.Shake.Ground
import Rime.Proof.Shake.Mark
import Rime.Proof.Shake.MarkCovers
import Rime.Proof.Shake.Swing
namespace Rime.Shake
theorem claims : Claims :=
  claims_of covers full_le passed met hosts marks_le passedUp guardUp turns guardDown grounds swings forges_le
end Rime.Shake
