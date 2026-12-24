import Rime.BoundSessions.Model.Sessions
import Rime.Proof.Game.Down
noncomputable section
namespace Rime.BoundSessions.Model
open Classical Finset Function Shared.Games Common
variable {ρ : Row} {W : World ρ.n}

export Rime.Model (claim seen rename counting moveThird moveReply moveRec backSent)

abbrev Links := Unit

variable (h : Fin ρ.n)
def moveReq : Masked.Req ρ W → Masked.Req ρ (counting W h)
  | .offer => .offer | .commit u salt S hds => .commit u salt S hds
  | .reveal u S cms sum ctx msg => .reveal u S cms sum ctx msg | .sign u sd t => .sign u sd t
end Rime.BoundSessions.Model
