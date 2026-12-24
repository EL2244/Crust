-- Counterpart under static corruption: `MoulinMajority.Proof.Top`.
import MoulinMajority.Adaptive.Static.Model.Claims
import MoulinMajority.Adaptive.Static.Proof.Packed.Base
open MoulinMajority.IdealSigner
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Shared.Games Moulin.Proof Common
open Common (Gains Sends)

def Profiles : Prop := ∀ G : Setup, (∃ ans, (simulator G).Reads Move.isOra Call.isOra (fun _ => ()) ans id) ∧
  ∃ Inv, (simulator G).Steps Move.isOra (Sum.elim Call.isOra fun _ => true) Inv 1024 ∧
    (simulator G).Steps Move.isOra (onBelow (!Call.isOra ·)) Inv 32
def Clashes : Prop := ∀ (G : Setup) (A : Adversary G Win) (v : Gains) (M : ℕ), v.Bounds Move.isOra A → Sends Move.isOra A M →
  (game (adversaryWins false)).chance A ≤ (game (adversaryWins true)).chance A + v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512)
end MoulinMajority.Adaptive
