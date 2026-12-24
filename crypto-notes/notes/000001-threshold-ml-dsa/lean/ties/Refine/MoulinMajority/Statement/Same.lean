import Refine.MoulinMajority.Statement.Game
open MoulinMajority
/-! # The code answers as the game does -/
noncomputable section
namespace Refine.Moulin
open Classical Shared.Games Moulin.Proof Common
open Common (Sends)
/-- An attacker cannot tell the parties' code from the game on bytes behind the relay: each event P of its output, which may
hold all that it saw, has the same chance on both sides. So the code also does what the game does, and an honest run ends
on the code as it ends in the game. It reads the attacker's output alone, so it carries no chance of a signature. -/
def Matches : Prop := System.Platform.numBits = 64 → ∀ (G : Setup) (k : Kit G), k.Ok → Laid G → Sized k.K →
  ∀ (α : Type) (P : α → Prop) (r : Rest) (A : Adversary G α) M, Reach G M → Sends Call.isOra A M →
    chance k r (fun _ _ a => P a) A = (onBytes k fun a _ => pure (decide (P a))).chance ((relay k α).run A)
end Refine.Moulin
