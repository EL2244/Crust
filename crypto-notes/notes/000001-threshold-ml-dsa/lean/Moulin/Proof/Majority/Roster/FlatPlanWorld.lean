import Moulin.Engine.Reductions
import MoulinUnaided.Proof.Majority.Field
noncomputable section
namespace Moulin.Engine.Maj.Sides
open Classical Finset Function
open _root_.Common (ofCoins fixed)
variable {G : Setup} {F : Face G} {α β : Type}

def renum (t : Task G) (n : ℕ) : Task G := ⟨match t.kind with
  | .make ρ => .make ρ | .batch P home _ K => .batch P home n K | .hand P home _ ρ => .hand P home n ρ⟩
abbrev Aim (G : Setup) := Task G → Option (Bool × Task G)
def Renames (aim : Aim G) : Prop :=
  (∀ t y, aim t = some y → ∃ n, y.2 = renum t n) ∧ ∀ t t' y, aim t = some y → aim t' = some y → t = t'
def Aim.on (aim : Aim G) (s : Bool) (t : Task G) : Option (Task G) := (aim t).bind fun y => if y.1 = s then some y.2 else none
def mid (K : After F α) (O : (z : K.Z) → K.V z) (p : Mid F β) (z : K.σ) : PMF (β × K.σ) := fixed O ((ofCoins p).serve K.around z)

end Moulin.Engine.Maj.Sides
