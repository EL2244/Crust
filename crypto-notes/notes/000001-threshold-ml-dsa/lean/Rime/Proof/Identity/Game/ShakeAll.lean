import Rime.Proof.Identity.Game.ShakeForgeInto
import Rime.Proof.Identity.Game.ShakeFormat
import Rime.Proof.Identity.Game.ShakeGroundTop
import Rime.Proof.Identity.Game.ShakeRow
import Rime.Proof.Identity.Game.ShakeSwing
import Rime.Proof.Identity.Game.ShakeToken
import Rime.Proof.Identity.Game.ShakeTop
import Rime.Proof.Identity.Hide
import Rime.Proof.Identity.Make
import Rime.Proof.Identity.Name
import Rime.Proof.Identity.Once
import Rime.Proof.Identity.Tie
open Rime.Identity
namespace Rime.Shake.Identity
theorem claims : Claims ∧ Row :=
  ⟨claims_of (forgers_of (freshens_of ties makes names (hides Rime.tools)
    (onces Rime.tools)) grounds swings tokens forges_le formats), row⟩
end Rime.Shake.Identity
