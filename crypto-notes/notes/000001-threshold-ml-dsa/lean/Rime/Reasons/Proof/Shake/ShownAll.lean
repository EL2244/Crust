import Rime.Reasons.Proof.Shake.Forge
import Rime.Reasons.Proof.Shake.ForgeTop
import Rime.Reasons.Proof.Shake.Full
import Rime.Reasons.Proof.Shake.Ground
import Rime.Reasons.Proof.Shake.Guard
import Rime.Reasons.Proof.Shake.Mark
import Rime.Reasons.Proof.Shake.Pass
import Rime.Reasons.Proof.Shake.Swing
import Rime.Reasons.Proof.Shake.Turn
namespace Rime.Shake
open Rime.Reasons (secrets)
namespace Shown
theorem claims : Claims :=
  claims_of full_le passed marks_le passedUp guardUp turns guardDown grounds swings forges_le
end Shown
end Rime.Shake
