import MoulinUnaided.Whole.Parts.Rules
noncomputable section
namespace MoulinUnaided.Whole.Parts.Ring
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Common (Game)
open Moulin.Proof.Box (X)
variable {G : Setup} {α ι L : Type}

variable {k : Kit G} {last : α → State G → X Bool}
def inner (s : (game k last).σ) : State G := (ProtocolView.post _ _ s.2.2.2.1.2).2.2.2.w.1
end MoulinUnaided.Whole.Parts.Ring
