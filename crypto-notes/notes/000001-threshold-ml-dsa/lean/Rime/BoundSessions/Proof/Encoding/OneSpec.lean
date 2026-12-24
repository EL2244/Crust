import Rime.BoundSessions.Model.Protocol
noncomputable section
namespace Rime.BoundSessions.Encoding
open Function Shared.Games
variable {G : Setting}
def SizedEntry : Entry G → Prop
  | .one e => e.deals.length < 5
  | .three e => e.tags.length < 5 ∧ e.pairIds.length = (if G.pairs then e.tags.length else 0) ∧ (e.sessionKey.isSome ↔ ¬ G.pairs) ∧
      ∀ x ∈ e.images, x.2 ≠ []
  | .four l => l.length ≤ 5 ∧ l.length ≠ 2 ∧ ¬ (l.length = 4 ∧ G.pairs)
  | _ => True
def Sized : Point G → Prop
  | .other _ => False
  | .description p => p.name.length < 256
  | .entry e => SizedEntry e
  | .publicValues P => ∀ j, Listed j (P.ids j).2.1 (P.ids j).2.2
  | .draw _ _ (.m j _) | .mac _ _ j _ | .certify _ j _ | .view _ j _ _ => j < 2 ^ 16
  | .round _ i j _ | .pair _ _ i j _ => i < 2 ^ 16 ∧ j < 2 ^ 16
  | _ => True
end Rime.BoundSessions.Encoding
