import Refine.MoulinMajorityFull.Proof.Game.Field
import MoulinMajority.Model.Task
noncomputable section
namespace MoulinMajority
open Finset Shared.Games Moulin.Proof
variable {S β : Type}

def Relation.map' {T : Type} (g : S → T) (c : Relation S) : Relation T := ⟨c.pairs.map fun z => (g z.1, g z.2), g c.v, c.mask⟩
def Program.Maps' {T γ : Type} (g : S → T) (last : β → γ → Prop) : Program S β → Program T γ → Prop
  | .done b, .done b' => last b b'
  | .fail, .fail => True
  | .step c k, .step c' k' => c' = c.map (Relation.map' g) ∧ ∀ r : List (Moulin.Fp × S), (k r).Maps' g last (k' (r.map fun z => (z.1, g z.2)))
  | _, _ => False
def Outputs.map' {T : Type} (g : S → T) (o : Outputs S) : Outputs T := ⟨o.revealed, fun x k => g (o.shared x k)⟩
end MoulinMajority
