import MoulinUnaided.Carries.Proof.Shared.All
import MoulinUnaided.Carries.Statement.Engine
import MoulinUnaided.Proof.Engine
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine
open Classical Finset _root_.Common
variable {G : Setup} {α β : Type} (K : Rest G α) (lay : Moulin.Engine.Task G → Layout G)

theorem claimSharedC : ClaimSharedC := fun G α K ρ ν A hG hν hρ =>
  Shared.realizesC G K.face α ν (K.after ρ.lay) ρ A hG hν hρ (K.lawful ρ.lay)
end MoulinUnaided.Engine
