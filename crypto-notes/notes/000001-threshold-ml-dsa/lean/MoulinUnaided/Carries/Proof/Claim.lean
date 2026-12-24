import MoulinUnaided.Carries.Proof.Engine.All
import MoulinUnaided.Carries.Statement
import MoulinUnaided.Proof.Engine
/-! # The explicit functionality meets the rules on which the engine's proof rests -/
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine
open Classical Finset _root_.Common
variable {G : Setup} {α β : Type} (K : Rest G α) (lay : Moulin.Engine.Task G → Layout G)

theorem claimC : ClaimC := fun G α K ρ A hG hρ => realizesC G K.face α (K.after ρ.lay) ρ A hG hρ (K.lawful ρ.lay)
end MoulinUnaided.Engine
