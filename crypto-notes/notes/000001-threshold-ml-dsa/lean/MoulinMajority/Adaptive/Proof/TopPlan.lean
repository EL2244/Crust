import MoulinMajority.Adaptive.Statement
import MoulinMajority.Adaptive.Proof.Static
/-! # The counts of calls that the reductions need -/
noncomputable section
namespace MoulinMajority.Adaptive
open Classical Shared.Games Moulin.Proof Common MoulinMajority.IdealSigner

/-- The simulator forwards oracle calls. For each other move it makes at most 1,024 oracle calls and 32 other calls. -/
def ProfilesFalls : Prop := ∀ G : Setup, (∃ ans, (simulatorFalls G).Reads Act.isOra Call.isOra (fun _ => ()) ans id) ∧
  ∃ Inv, (simulatorFalls G).Steps Act.isOra (Sum.elim Call.isOra fun _ => true) Inv 1024 ∧
    (simulatorFalls G).Steps Act.isOra (onBelow (!Call.isOra ·)) Inv 32
/-- A win on a new message is a win on a new μ, or two messages have one μ. -/
def ClashesFalls : Prop := ∀ (G : Setup) (A : Attacker G Win) (v : Gains) (M : ℕ), v.Bounds Act.isOra A → Sends Act.isOra A M →
  (gameFalls (Stand.wins false)).chance A ≤ (gameFalls (Stand.wins true)).chance A + v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512)
end MoulinMajority.Adaptive
