import MoulinUnaided.Proof.Whole.Channels.LateSpec
noncomputable section
namespace Moulin.Proof.Ring
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join Moulin.Proof.Late
open MoulinUnaided.Whole.DigestLayer (View)
open Common.Hop (raise)
open Moulin.Proof.Box (X)
variable {G : Setup} {α : Type} (k : Kit G) (last : α → State G → X Bool)

variable {k last}
def Flagged (s : (Late.game k last).σ) : Prop := s.2.2.2.2.lost ∨ s.2.2.2.1.1.Lost k.A (stack k last)
end Moulin.Proof.Ring
