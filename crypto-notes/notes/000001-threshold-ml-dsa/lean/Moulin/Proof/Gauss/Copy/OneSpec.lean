import Moulin.Proof.Gauss.Game
noncomputable section
namespace Shared.Gauss.Copy
open Function
variable {G : Setting}
def SizedEntry : Entry G → Prop
  | .one e => e.deals.length < 5
  | .three e => e.tags.length < 5 ∧ e.ids.length = (if G.pairs then e.tags.length else 0) ∧ (e.vs.isSome ↔ ¬ G.pairs) ∧
      ∀ x ∈ e.img, x.2 ≠ []
  | _ => True
def Sized : Pt G → Prop
  | .other _ => False
  | .params p => p.label.length < 256
  | .entry e => SizedEntry e
  | .pub P => ∀ j, Listed j (P.ids j).2.1 (P.ids j).2.2
  | .draw _ _ (.m j _) | .mac _ _ j _ | .sealed _ j _ | .view _ j _ _ => j < 2 ^ 16
  | .flight _ i j _ | .pair _ _ i j _ => i < 2 ^ 16 ∧ j < 2 ^ 16
  | _ => True
end Shared.Gauss.Copy
