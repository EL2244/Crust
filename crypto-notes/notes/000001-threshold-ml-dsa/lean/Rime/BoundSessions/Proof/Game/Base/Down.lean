import Rime.BoundSessions.Model.Faces
import Rime.Proof.Game.Down
namespace Rime.BoundSessions.Model
export Rime.Model (setting moveThird rename counting)
end Rime.BoundSessions.Model
noncomputable section
namespace Rime.BoundSessions.Model
open Classical Finset Function Shared.Games Common
variable {ρ : Row} {W : World ρ.n}

def seen : BoundSessions.Message (setting ρ W) → Option (Message ρ W)
  | .one e => some (.one e) | .two e => some (.two e) | .three e l _ => some (.three e l) | .four op => some (.four op)
  | .certification vw pub s => some (.certification vw pub s) | .failed .. => none

variable (h : Fin ρ.n)
def moveReply : Reply (setting ρ W) → Reply (setting ρ (counting W h))
  | .one e => .one e | .two e => .two fun j => (⟨(e j).1.ek, (e j).1.coin⟩, (e j).2)
  | .three e l => .three (fun j => moveThird h (e j)) l | .four e => .four e
def backSent : Message ρ (counting W h) → Message ρ W
  | .one e => .one e | .two e => .two (⟨e.1.ek, e.1.coin⟩, e.2)
  | .three e l => .three ⟨e.tags, e.rootId, e.pairIds, e.sessionKey, e.images⟩ l | .four op => .four op
  | .certification vw pub s => .certification vw ⟨pub.rho, pub.sid, pub.ids, pub.img⟩ s
end Rime.BoundSessions.Model
