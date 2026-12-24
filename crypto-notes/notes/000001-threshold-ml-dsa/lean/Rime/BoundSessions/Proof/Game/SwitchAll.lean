import Rime.BoundSessions.Proof.Game.All
import Rime.BoundSessions.Proof.Game.SwitchOf
import Rime.BoundSessions.Proof.Small
import Rime.BoundSessions.Proof.SmallIdle
import Rime.Proof.Game.All
open Rime.Bound Rime.BoundSessions.Bound Rime.BoundSessions.Model Rime.Model
namespace Rime.BoundSessions
theorem Switch.claims : Switch.Claims :=
  Switch.claims_of ⟨Rime.Bound.claims.1, Rime.Bound.claims.2.1, Rime.Bound.claims.2.2.1⟩
    ⟨Bound.claims.1, Bound.claims.2.1, Bound.claims.2.2.1⟩
    ⟨Rime.Model.claims.2.1, Rime.Model.claims.2.2.1, Rime.Model.claims.2.2.2.1⟩
    ⟨Model.claims.2.1, Model.claims.2.2.1, Model.claims.2.2.2.1⟩
theorem Bound.sized : Sized ∧ Idle := ⟨sized_of claims.2.2.1, idle⟩
end Rime.BoundSessions
